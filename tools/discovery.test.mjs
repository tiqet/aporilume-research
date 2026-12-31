import test from 'node:test';
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {build,verifyReleasePdfs} from './discovery.mjs';
import {registry,preserve,verifyAssets} from './status.mjs';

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

const archiveRow={id:'00001',version:'v0.1.0',status:'withdrawn',alias:'amg-001.html',
  reader:'amg-001-v0.1.0.html',pdfBytes:100,zipBytes:50,html:sha,source:sha,pdf:sha,zip:sha};
function parseRegistry(rows){
  const data=Buffer.from(JSON.stringify(rows,null,2)+'\n');
  return registry(data,hash(data));
}

test('only the declared withdrawal permits zero current editions; immutable pins survive',()=>{
  const current={...archiveRow,status:'current'};
  const previous=parseRegistry([current]);
  const withdrawn=parseRegistry([archiveRow]);
  assert.equal(withdrawn.get('00001/v0.1.0').status,'withdrawn');
  preserve(previous,withdrawn);
  for(const key of ['html','pdf','source','zip']){
    assert.throws(()=>preserve(previous,parseRegistry([{...archiveRow,[key]:'b'.repeat(64)}])),/Changed immutable/);
  }
  assert.throws(()=>parseRegistry([{...current,status:'historical'}]),/Expected one current/);
  const next={...current,version:'v0.2.0',reader:'amg-00001-v0.2.0.html',zip:'c'.repeat(64)};
  assert.throws(()=>parseRegistry([current,next]),/Expected one current/);
  assert.throws(()=>parseRegistry([archiveRow,next]),/withdrawal/i);
  assert.throws(()=>parseRegistry([{...next,status:'withdrawn'}]),/withdrawal/i);
});

// Exercise the real historical reader, legacy tag, alias and release pins offline.
function historicalFixture(){
  const read=p=>readFileSync(new URL('../'+p,import.meta.url));
  const rows=p=>JSON.parse(read(p)).filter(r=>r.id==='00001');
  const status=parseRegistry(rows('editions.json')), previous=parseRegistry(rows('editions.previous.json'));
  const paths=['docs/amg-001-v0.1.0.html','docs/amg-001.html','docs/withdrawal-00001.html',
    'notes/amg-001/note.md','docs/amg-001-v0.1.0.pdf'];
  const inputs=Object.fromEntries(paths.filter(p=>p.endsWith('.html')).map(p=>[p,read(p).toString()]));
  inputs['docs/index.html']='<html><head></head><body><footer></footer></body></html>';
  const digests=Object.fromEntries(paths.map(p=>[p,hash(read(p))]));
  return {inputs,paths:[...paths,'docs/index.html'],digests,status,previous};
}
const historicalBuild=f=>build(f.inputs,f.paths,f.digests,hash,f.status,f.previous);

test('withdrawal keeps historical lookup and checks assets without active promotion',async()=>{
  const f=historicalFixture(), {files,copies}=historicalBuild(f);
  const note=JSON.parse(files['docs/api/v1/notes/00001.json']);
  assert.equal(note.status,'withdrawn');
  assert.equal(note.current_version,null);
  assert.equal(note.editions[0].edition_status,'withdrawn');
  assert.equal(note.withdrawal.original_reader_sha256,f.previous.values().next().value.html);
  assert.equal(note.withdrawal.live_reader_sha256,f.digests['docs/amg-001-v0.1.0.html']);
  assert.equal(copies['docs/markdown/00001/v0.1.0.md'],'notes/amg-001/note.md');
  assert.equal(JSON.parse(files['docs/api/v1/notes.json']).note_count,0);
  assert.deepEqual(JSON.parse(files['docs/api/v1/topics.json']).topics,[]);
  assert.doesNotMatch(files['docs/feed.xml'],/amg-001|Multigrid/);
  assert.doesNotMatch(files['docs/sitemap.xml'],/amg-001/);
  assert.match(files['docs/sitemap.xml'],/withdrawal-00001/);
  await assert.rejects(verifyAssets(f.status,async()=>inventory([]),null),/Missing public/);
});

test('withdrawal rejects missing evidence, changed wrapper, stale promotion and broken notice links',()=>{
  for(const path of ['docs/withdrawal-00001.html','docs/amg-001-v0.1.0.pdf','notes/amg-001/note.md']){
    const f=historicalFixture();
    f.paths=f.paths.filter(p=>p!==path);delete f.inputs[path];delete f.digests[path];
    assert.throws(()=>historicalBuild(f),/notice|Missing PDF|Missing public manuscript/i);
  }
  const stale=historicalFixture();
  stale.inputs['docs/index.html']+='<tr data-id="00001"><td>old</td></tr>';
  assert.throws(()=>historicalBuild(stale),/withdrawn.*catalog/i);
  for(const path of ['docs/amg-001-v0.1.0.html','docs/amg-001.html']){
    const f=historicalFixture();
    const changed=f.inputs[path].replaceAll('withdrawal-00001.html','wrong.html');
    assert.notEqual(changed,f.inputs[path]);
    f.inputs[path]=changed;f.digests[path]=hash(changed);
    assert.throws(()=>historicalBuild(f),/withdrawal|stale edition/i);
  }
});

test('active catalogues retain neutral historical routes for both legacy fragments',()=>{
  const read=p=>readFileSync(new URL('../'+p,import.meta.url),'utf8');
  for(const path of ['docs/index.html','docs/discipline-numerical-linear-algebra.html']){
    const html=read(path);
    for(const id of ['note-001','note-00001']) assert.equal(html.split(`id="${id}"`).length,2,path);
    assert.ok(html.includes('id="note-001" href="editions.html#note-00001">Historical records</a>'),path);
    assert.doesNotMatch(html,/amg-001|Algebraic Multigrid|withdrawn note|normalization issue/i,path);
  }
  const intro=read('README.md');
  assert.ok(intro.includes('[Historical records](https://aporilume.com/editions.html)'));
  assert.doesNotMatch(intro,/Algebraic Multigrid|normalization issue|## Withdrawn note|WITHDRAWN —/);
  assert.ok(read('docs/editions.html').includes('id="note-00001"'));
});

test('historical selection remains current without active rows; broken routes and stale promotion fail',()=>{
  const read=p=>readFileSync(new URL('../'+p,import.meta.url));
  const rows=p=>JSON.parse(read(p)).filter(r=>r.id==='00002');
  const status=parseRegistry(rows('editions.json')), previous=parseRegistry(rows('editions.previous.json'));
  const paths=['docs/deletions-002-v0.1.0.html','docs/deletions-002.html',
    'notes/deletions-002/note.md','docs/deletions-002-v0.1.0.pdf'];
  const inputs=Object.fromEntries(paths.filter(p=>p.endsWith('.html')).map(p=>[p,read(p).toString()]));
  const digests=Object.fromEntries(paths.map(p=>[p,hash(read(p))]));
  const page='<html><head></head><body><span id="note-002"><a id="note-00002" href="editions.html#note-00002">00002</a></span><footer></footer></body></html>';
  const run=home=>build({...inputs,'docs/index.html':home,'docs/discipline-coding-theory.html':page},
    [...paths,'docs/index.html','docs/discipline-coding-theory.html'],digests,hash,status,previous);
  const {files,pdfRecords}=run(page);
  const record=JSON.parse(files['docs/api/v1/notes/00002.json']);
  assert.equal(record.visibility,'historical');
  assert.equal(record.current_version,'v0.1.0');
  assert.equal(record.editions[0].edition_status,'current');
  assert.equal(pdfRecords.length,1);
  assert.equal(JSON.parse(files['docs/api/v1/notes.json']).note_count,0);
  assert.doesNotMatch(files['docs/feed.xml']+files['docs/sitemap.xml'],/deletions-002/);
  assert.throws(()=>run(page.replace('#note-00002','#wrong')),/historical route/i);
  assert.throws(()=>run(page.replace('note-002','missing')),/historical route/i);
  assert.throws(()=>run(page+'<tr data-id="00002"><td>old</td></tr>'),/historical.*catalog/i);
});

test('curated discovery keeps all editions but promotes only active candidates',()=>{
  const read=p=>readFileSync(new URL('../docs/'+p,import.meta.url),'utf8');
  const index=JSON.parse(read('api/v1/notes.json'));
  const promoted=['00005','00011','00013','00014'];
  assert.deepEqual(index.notes.map(n=>n.id),promoted);
  assert.deepEqual([index.note_count,index.historical_note_count,index.withdrawn_edition_count,
    index.permanent_id_count,index.archived_edition_count,index.edition_count],[4,7,1,12,16,15]);
  const active=read('feed.xml')+read('sitemap.xml')+read('api/v1/topics.json')+read('api/v1/notes.json');
  for(const id of ['00002','00003','00004','00005','00006','00007','00008','00009','00011','00013','00014']){
    const r=JSON.parse(read(`api/v1/notes/${id}.json`));
    assert.equal(r.visibility,promoted.includes(id)?'active':'historical');
    assert.equal(r.editions.filter(e=>e.edition_status==='current').length,1);
    for(const e of r.editions){
      assert.equal(active.includes(e.html_url),promoted.includes(id));
      assert.ok(read('editions.html').includes(`href="${e.html_url}"`));
      assert.equal(hash(read(`markdown/${id}/${e.version}.md`)),e.markdown_sha256);
    }
  }
});

test('published active feed and indexes contain no withdrawn promotion',()=>{
  const read=p=>readFileSync(new URL('../docs/'+p,import.meta.url),'utf8');
  for(const path of ['feed.xml','sitemap.xml','llms.txt','api/v1/notes.json','api/v1/topics.json']){
    assert.doesNotMatch(read(path),/amg-001|Algebraic Multigrid|"id": "00001"/,path);
  }
  const record=JSON.parse(read('api/v1/notes/00001.json'));
  assert.equal(record.current_version,null);
  assert.equal(record.withdrawal.notice_url,'https://aporilume.com/withdrawal-00001.html');
  assert.equal(hash(read('markdown/00001/v0.1.0.md')),record.editions[0].markdown_sha256);
});
