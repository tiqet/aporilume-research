import test from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {build,verifyReleasePdfs} from './discovery.mjs';
import {verifyAssets} from './status.mjs';

const home='https://aporilume.com/', gh='https://github.com/tiqet/aporilume-research';
const id='100000', version='v1.2.3', tag='note-'+id+'-'+version, stem='fixture-'+id+'-'+version;
const pdf=gh+'/releases/download/'+tag+'/'+stem+'.pdf', sha='a'.repeat(64), src='notes/fixture/note.md';
const hash=x=>createHash('sha256').update(x).digest('hex');
function fixture(local=false){
  const url=local?home+stem+'.pdf':pdf;
  const ld={'@type':'ScholarlyArticle',identifier:'Research Note '+id,version,datePublished:'2026-12-19',url:home+stem+'.html',headline:'Fixture',publisher:{name:'APORILUME'},creativeWorkStatus:'Unreviewed research note',sameAs:gh+'/releases/tag/'+tag,encoding:{contentUrl:url}};
  const page='<link rel="canonical" href="'+ld.url+'"><meta name="description" content="Fixture"><meta name="citation_pdf_url" content="'+url+'"><meta name="aporilume_pdf_sha256" content="'+sha+'"><script type="application/ld+json">'+JSON.stringify(ld)+'</script><p class="meta">Research Note '+id+' · Mathematics · 2026-12-19 · Selected '+version+' (current)</p><a href="'+gh+'/blob/'+'b'.repeat(40)+'/'+src+'">Source</a><a href="'+url+'">Download PDF</a><a href="'+gh+'/releases/download/'+tag+'/aporilume-'+id+'-'+version+'.zip">Download ZIP</a>';
  const index='<html><head><link rel="canonical" href="'+home+'"></head><body><tr data-id="'+id+'" data-title="Fixture" data-topic="Mathematics" data-date="2026-12-19" data-version="'+version+'"><td><a href="'+url+'">Download PDF</a></td></tr><footer></footer></body></html>';
  const inputs={'docs/index.html':index,['docs/'+stem+'.html']:page};
  const paths=[...Object.keys(inputs),src,...(local?['docs/'+stem+'.pdf']:[])];
  const digests={[src]:sha,['docs/'+stem+'.pdf']:sha};
  return {inputs,paths,digests};
}
const run=f=>build(f.inputs,f.paths,f.digests,hash);
test('release-only edition, six-digit ID, JSON digest, no local PDF',()=>{
  const f=fixture(), r=run(f);
  assert.equal(r.pdfRecords[0].releaseOnly,true);
  const e=JSON.parse(r.files['docs/api/v1/notes/'+id+'.json']).editions[0];
  assert.equal(e.pdf_url,pdf);assert.equal(e.pdf_sha256,sha);
  assert.deepEqual(run({...f,inputs:{...f.inputs,...r.files},paths:[...f.paths,...Object.keys(r.files)]}).files,r.files);
});
test('existing local PDF continues to work',()=>{
  const r=run(fixture(true));assert.equal(r.pdfRecords[0].releaseOnly,false);
  assert.equal(JSON.parse(r.files['docs/api/v1/notes/'+id+'.json']).editions[0].pdf_url,home+stem+'.pdf');
});
test('reject invalid release URL, missing hash, wrong citation and catalog link, duplicate local PDF',()=>{
  for(const [from,to] of [[pdf,'https://example.org/x.pdf'],[sha,'bad'],['name="citation_pdf_url"','name="other"']]){
    const f=fixture(), p='docs/'+stem+'.html';f.inputs[p]=f.inputs[p].replaceAll(from,to);assert.throws(()=>run(f));
  }
  const f=fixture();f.inputs['docs/index.html']=f.inputs['docs/index.html'].replace(pdf,'wrong.pdf');assert.throws(()=>run(f),/catalog PDF/);
  const g=fixture();g.paths.push('docs/'+stem+'.pdf');assert.throws(()=>run(g),/duplicated/);
  const h=fixture(true);h.paths=h.paths.filter(x=>!x.endsWith('.pdf'));assert.throws(()=>run(h),/Missing PDF/);
});
test('release inventory checks public exact asset, digest and uploaded state',async()=>{
  const records=run(fixture()).pdfRecords;
  const asset={browser_download_url:pdf,name:stem+'.pdf',state:'uploaded',size:123,digest:'sha256:'+sha};
  const reply=(a,draft=false)=>async()=>({ok:true,json:async()=>[{tag_name:tag,draft,assets:[a]}]});
  assert.equal(await verifyReleasePdfs(records,reply(asset),null),1);
  await assert.rejects(verifyReleasePdfs(records,reply({...asset,digest:'sha256:'+'b'.repeat(64)}),null),/integrity mismatch/);
  await assert.rejects(verifyReleasePdfs(records,reply(asset,true),null),/Missing public/);
  await assert.rejects(verifyReleasePdfs(records,reply({...asset,state:'new'}),null),/integrity mismatch/);
});

const zipName=`aporilume-${id}-${version}.zip`;
const editions=new Map([[id,{id,version,reader:stem+'.html',pdf:sha,pdfBytes:123,zip:'b'.repeat(64),zipBytes:456}]]);
function release(){
  return {tag_name:tag,draft:false,prerelease:false,assets:[
    {name:stem+'.pdf',browser_download_url:pdf,state:'uploaded',size:123,digest:'sha256:'+sha},
    {name:zipName,browser_download_url:`${gh}/releases/download/${tag}/${zipName}`,state:'uploaded',size:456,digest:'sha256:'+'b'.repeat(64)}
  ]};
}
const inventory=rows=>({ok:true,json:async()=>rows});

test('active inventory authenticates only the fixed API and checks every page',async()=>{
  let page=0;
  const request=async(url,options)=>{
    assert.equal(url,'https://api.github.com/repos/tiqet/aporilume-research/releases?per_page=100&page='+(++page));
    assert.equal(options.headers.Authorization,'Bearer dummy');
    assert.equal(options.headers.Accept,'application/vnd.github+json');
    assert.equal(options.redirect,'error');
    return inventory(page===1 ? Array.from({length:100},()=>({assets:[]})) : [release()]);
  };
  assert.equal(await verifyAssets(editions,request,'dummy'),2);
  assert.equal(page,2);
});

test('active inventory can run anonymously',async()=>{
  const request=async(url,{headers})=>{
    assert.deepEqual(headers,{Accept:'application/vnd.github+json'});
    return inventory([release()]);
  };
  assert.equal(await verifyAssets(editions,request,null),2);
});

test('403 fails once with only bounded numeric rate and retry diagnostics',async()=>{
  let calls=0;
  const request=async()=>{
    calls++;
    return new Response('sensitive body',{status:403,headers:{
      'X-RateLimit-Remaining':'0','X-RateLimit-Reset':'1800000000','Retry-After':'60',
      'X-RateLimit-Limit':'1'.repeat(80),'X-RateLimit-Used':'not numeric',Authorization:'sensitive'
    }});
  };
  await assert.rejects(verifyAssets(editions,request,'dummy'),{
    message:'Cannot verify release inventory: HTTP 403 x-ratelimit-remaining=0 x-ratelimit-reset=1800000000 retry-after=60'
  });
  assert.equal(calls,1);
});

test('active inventory does not expose request or JSON errors',async()=>{
  const fail=async()=>{throw Error('sensitive details');};
  await assert.rejects(verifyAssets(editions,fail,'dummy'),{message:'Release inventory request failed'});
  await assert.rejects(verifyAssets(editions,async()=>({ok:true,json:fail}),null),{message:'Invalid release inventory'});
});

test('active inventory requires exact final PDF and ZIP metadata',async()=>{
  const reject=(row,pattern)=>assert.rejects(verifyAssets(editions,async()=>inventory([row]),null),pattern);
  for(const change of [{draft:true},{prerelease:true},{tag_name:'other'}])
    await reject({...release(),...change},/invalid release asset/);
  for(const i of [0,1]){
    const missing=release();
    missing.assets.splice(i,1);
    await reject(missing,/Missing public release assets/);
    const duplicate=release();
    duplicate.assets.push(duplicate.assets[i]);
    await reject(duplicate,/Duplicate or invalid/);
    for(const change of [{digest:null},{digest:'sha256:'+'c'.repeat(64)},{size:'123'},{size:124},{name:'wrong'},{state:'new'}]){
      const row=release();
      Object.assign(row.assets[i],change);
      await reject(row,/invalid release asset/);
    }
    const wrongUrl=release();
    wrongUrl.assets[i].browser_download_url+='?wrong';
    await reject(wrongUrl,/Missing public release assets/);
  }
});
