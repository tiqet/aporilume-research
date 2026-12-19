// Static discovery resources. Node.js 22+ standard library only.
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
// BEGIN PURE BUILD
export function build(inputs, paths, digests, hash) {
  const HOME="https://aporilume.com/", GH="https://github.com/tiqet/aporilume-research", SCHEMA="1.0.0";
  const fail=m=>{throw Error(m)}, json=x=>JSON.stringify(x,null,2)+"\n";
  const decode=s=>String(s).replace(/&(#x[0-9a-f]+|#[0-9]+|amp|lt|gt|quot|apos|nbsp);/gi,(m,k)=>k[0]==="#"?String.fromCodePoint(k[1].toLowerCase()==="x"?parseInt(k.slice(2),16):Number(k.slice(1))):({amp:"&",lt:"<",gt:">",quot:'"',apos:"'",nbsp:" "}[k.toLowerCase()]||m));
  const plain=s=>decode(String(s||"").replace(/<[^>]*>/g," ")).replace(/\s+/g," ").trim();
  const esc=s=>String(s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;").replace(/'/g,"&apos;");
  const match=(s,r,m)=>s.match(r)||fail(m);
  const files={}, copies={}, rows=new Map(), editions=[], pdfRecords=[], catalogLinks=new Map(), urls=new Set([HOME+"about.html",HOME+"api.html"]);
  const html=paths.filter(p=>/^docs\/[^/]+\.html$/.test(p)&&!["docs/about.html","docs/api.html"].includes(p)).sort();
  for(const p of html){
    const s=inputs[p];
    // Other catalog pages may be represented by their validated canonical URL in a bootstrap;
    // normal CLI builds read every HTML page and validate all catalog rows.
    if(typeof s!=="string")fail("Missing public HTML: "+p);
    const canonical=s.match(/<link rel="canonical" href="([^"]+)"/);
    const noindex=/<meta[^>]*name="robots"[^>]*content="[^"]*noindex/i.test(s);
    const expected=p==="docs/index.html"?HOME:HOME+p.slice(5);
    if(canonical&&!noindex&&decode(canonical[1])===expected)urls.add(expected);
    for(const m of s.matchAll(/<tr\b([^>]*\bdata-id="[^"]+"[^>]*)>([\s\S]*?)<\/tr>/g)){
      const a=Object.fromEntries([...m[1].matchAll(/([\w-]+)="([^"]*)"/g)].map(x=>[x[1],decode(x[2])]));
      const id=a["data-id"];if(!/^\d{5,}$/.test(id))fail("Bad catalog ID "+id);
      const row={title:a["data-title"],topic:a["data-topic"],date:a["data-date"],version:a["data-version"],summary:[...m[2].matchAll(/<p>([\s\S]*?)<\/p>/g)].map(x=>plain(x[1])).join("\n\n")||null};
      const prev=rows.get(id);if(prev&&JSON.stringify(prev)!==JSON.stringify(row))fail("Inconsistent catalog "+id);
      rows.set(id,row);
      const hrefs=[...m[2].matchAll(/href="([^"]+)"/g)].map(x=>decode(x[1]));
      if(!catalogLinks.has(id))catalogLinks.set(id,[]);
      catalogLinks.get(id).push(hrefs);
    }
    const scripts=[...s.matchAll(/<script\b[^>]*type="application\/ld\+json"[^>]*>([\s\S]*?)<\/script>/g)];
    for(const m of scripts){
      const ld=JSON.parse(m[1]);if(ld["@type"]!=="ScholarlyArticle")continue;
      const id=match(ld.identifier||"",/^Research Note (\d{5,})$/,"Bad note identifier "+p)[1];
      if(!/^v\d+\.\d+\.\d+$/.test(ld.version||"")||! /^\d{4}-\d{2}-\d{2}$/.test(ld.datePublished||"")||Number.isNaN(Date.parse(ld.datePublished)))fail("Invalid edition metadata "+p);
      if(!canonical||decode(canonical[1])!==expected||ld.url!==expected||noindex)fail("Canonical mismatch "+p);
      const parts=plain(match(s,/<p class="meta">([\s\S]*?)<\/p>/,"Missing edition metadata "+p)[1]).split(" · ");
      if(parts.length!==4||parts[0]!=="Research Note "+id||parts[2]!==ld.datePublished)fail("Edition metadata mismatch "+p);
      const state=match(parts[3],new RegExp("^Selected "+ld.version.replace(/\./g,"\\.")+" \\((current|historical|superseded|withdrawn)\\)$"),"Unknown edition status "+p)[1];
      const links=[...s.matchAll(/href="([^"]+)"/g)].map(x=>decode(x[1]));
      const source=[...new Set(links.filter(l=>l.startsWith(GH+"/blob/")&&/\/notes\/[^/]+\/note\.md$/.test(l)))];
      if(source.length!==1)fail("Missing/ambiguous pinned manuscript "+p);
      const src=match(source[0],/\/blob\/([a-f0-9]{40})\/(notes\/[^/]+\/note\.md)$/,"Unpinned manuscript "+p)[2];
      if(!paths.includes(src)||! /^[a-f0-9]{64}$/.test(digests[src]||""))fail("Missing public manuscript "+src);
      const pdf=ld.encoding?.contentUrl;
      if(typeof pdf!=="string")fail("Missing PDF "+p);
      const pdfName=p.slice(5,-5)+".pdf";
      const localPath="docs/"+pdfName;
      const isLocal=pdf===HOME+pdfName;
      const tag=typeof ld.sameAs==="string"&&ld.sameAs.startsWith(GH+"/releases/tag/")?ld.sameAs.slice((GH+"/releases/tag/").length):"";
      if(!/^[A-Za-z0-9._-]+$/.test(tag))fail("Invalid release tag "+p);
      const releasePdf=GH+"/releases/download/"+tag+"/"+pdfName;
      let pdfDigest;
      if(isLocal){
        if(!paths.includes(localPath)||!/^[a-f0-9]{64}$/.test(digests[localPath]||""))fail("Missing PDF "+p);
        pdfDigest=digests[localPath];
      }else{
        if(tag!=="note-"+id+"-"+ld.version||pdf!==releasePdf||!pdfName.endsWith("-"+id+"-"+ld.version+".pdf"))fail("PDF must point to the exact versioned release asset "+p);
        if(paths.includes(localPath))fail("Release-only PDF must not be duplicated in docs: "+p);
        const checksum=[...s.matchAll(/<meta name="aporilume_pdf_sha256" content="([^"]+)"/g)];
        if(checksum.length!==1||!/^[a-f0-9]{64}$/.test(checksum[0][1]))fail("Missing or invalid PDF SHA-256 "+p);
        pdfDigest=checksum[0][1];
        const citation=[...s.matchAll(/<meta name="citation_pdf_url" content="([^"]+)"/g)];
        if(citation.length!==1||decode(citation[0][1])!==pdf||!links.includes(pdf))fail("PDF citation or reader link mismatch "+p);
      }
      pdfRecords.push({id,version:ld.version,tag,url:releasePdf,name:pdfName,sha256:pdfDigest,releaseOnly:!isLocal,state});
      if(!ld.headline||!ld.creativeWorkStatus||!ld.publisher?.name||!ld.sameAs?.startsWith(GH+"/releases/tag/"))fail("Incomplete bibliographic metadata "+p);
      const zip=[...new Set(links.filter(l=>l.startsWith(GH+"/releases/download/")&&l.endsWith("/aporilume-"+id+"-"+ld.version+".zip")))];
      if(zip.length!==1)fail("Missing versioned ZIP "+p);
      const md=`markdown/${id}/${ld.version}.md`, output="docs/"+md;
      if(copies[output])fail("Duplicate edition "+id+" "+ld.version);
      copies[output]=src;
      const ab=s.match(/<p class="abstract">([\s\S]*?)<\/p>/);
      editions.push({id,version:ld.version,title:ld.headline,topic:parts[1],type:"Research note",date_published:ld.datePublished,edition_status:state,review_status:ld.creativeWorkStatus,verification_status:null,novelty_status:null,author:ld.author??null,publisher:ld.publisher.name,language:ld.inLanguage||null,description:decode(match(s,/<meta name="description" content="([^"]+)"/,"Missing description "+p)[1]),abstract:ab?plain(ab[1]):null,status_statements:[...s.matchAll(/<p class="status">([\s\S]*?)<\/p>/g)].map(x=>plain(x[1])),license:"CC-BY-4.0",license_url:"https://creativecommons.org/licenses/by/4.0/",doi:null,html_url:expected,pdf_url:pdf,...(!isLocal?{pdf_sha256:pdfDigest}:{}),markdown_url:HOME+md,markdown_sha256:digests[src],source_url:source[0],release_url:ld.sameAs,zip_url:zip[0],diagnostics_url:source[0].replace("/blob/","/tree/").replace(/\/note\.md$/,"")});
    }
  }
  if(!editions.length)fail("No public editions");
  const groups=new Map();for(const e of editions){if(!groups.has(e.id))groups.set(e.id,[]);groups.get(e.id).push(e);}
  const vcmp=(a,b)=>{const x=a.version.slice(1).split("."),y=b.version.slice(1).split(".");for(let i=0;i<3;i++){const u=BigInt(x[i]),v=BigInt(y[i]);if(u!==v)return u>v?-1:1;}return 0;};
  const ids=[...groups.keys()].sort((a,b)=>a.length-b.length||(a<b?-1:a>b?1:0)), notes=[], topics=new Map();
  for(const id of ids){
    const es=groups.get(id).sort(vcmp), row=rows.get(id), curr=es.filter(e=>e.edition_status==="current");
    if(curr.length!==1)fail("Expected one current edition for "+id+"; explicit withdrawal policy needed");
    const e=curr[0];if(!row||row.version!==e.version||row.title!==e.title||row.topic!==e.topic||row.date!==e.date_published)fail("Stale public catalog "+id);
    const record=pdfRecords.find(r=>r.id===id&&r.version===e.version);
    if(record.releaseOnly&&catalogLinks.get(id).some(links=>!links.includes(record.url)))fail("Current catalog PDF link mismatch "+id);
    const metadata_url=HOME+"api/v1/notes/"+id+".json";
    const note={id,title:e.title,topic:e.topic,type:e.type,current_version:e.version,date_published:e.date_published,review_status:e.review_status,author:e.author,publisher:e.publisher,edition_count:es.length,html_url:e.html_url,metadata_url};
    notes.push(note);files["docs/api/v1/notes/"+id+".json"]=json({schema_version:SCHEMA,...note,candidate_contribution_and_limits:row.summary,editions:es});
    if(!topics.has(e.topic))topics.set(e.topic,[]);topics.get(e.topic).push({id,title:e.title,metadata_url,html_url:e.html_url});
  }
  for(const id of rows.keys())if(!groups.has(id))fail("Catalog has no edition "+id);
  const updated=editions.map(e=>e.date_published).sort().at(-1);
  files["docs/api/v1/notes.json"]=json({schema_version:SCHEMA,updated,note_count:ids.length,edition_count:editions.length,notes});
  files["docs/api/v1/topics.json"]=json({schema_version:SCHEMA,topics:[...topics.keys()].sort().map(topic=>({topic,notes:topics.get(topic)}))});
  const page=(name,title,body)=>`<!doctype html>\n<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>${esc(title)} — APORILUME</title><link rel="canonical" href="${HOME}${name}"><meta name="description" content="${esc(title)}. APORILUME open research archive."><link rel="stylesheet" href="header.css"><link rel="stylesheet" href="reader.css"><style>body{max-width:65rem;margin:auto;padding:0 6%;font:1.15rem/1.65 Georgia,serif;color:#172d32;background:#fcfbf7}a{color:#006051}main{padding:1rem 0 2rem}code{overflow-wrap:anywhere}footer{border-top:1px solid;padding:1rem 0}</style></head>\n<body><header><a href="/"><strong>APORILUME</strong></a> · Open Research Intelligence</header><main><h1>${esc(title)}</h1>${body}</main><footer><a href="/">Research notes</a> · <a href="/about.html">About</a> · <a href="/api.html">Machine-readable resources</a></footer></body></html>\n`;
  files["docs/about.html"]=page("about.html","About APORILUME",`<p>APORILUME is an experimental open research initiative exploring collaboration between human and machine intelligence. The archive presents AI-led research notes, candidate mathematical results, proofs, limitations and reproducible diagnostics for independent scrutiny.</p><h2>Research integrity and authorship</h2><p>APORILUME is the issuing research project. AI involvement is disclosed; organizational attribution does not imply human authorship or independent peer review. Consult the exact edition for claims, assumptions, evidence and review status. Unreviewed results must not be treated as independently established. Corrections and historical editions remain identifiable.</p><h2>Reuse and verification</h2><p>Eligible research prose and original diagnostic results are licensed under <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>; eligible original code is MIT-licensed. See the <a href="${GH}/blob/main/LICENSE.md">scope of licenses</a>. Cite the precise version and verify the evidence. Third-party rights are not granted.</p><h2>Scientific feedback</h2><p>Independent researchers are invited to identify errors, related work and improvements. Send <a href="mailto:research@aporilume.com">private feedback</a> or use the edition-specific public feedback links. GitHub issues are public. Contributors are acknowledged only with consent.</p><p><a href="/api.html">Machine-readable resources</a> · <a href="${GH}">Public archive</a></p>`);
  files["docs/api.html"]=page("api.html","Machine-readable resources",`<p>Public read-only static resources. No account, API key or JavaScript is required. Schema version ${SCHEMA}. Cite the exact edition.</p><ul><li><a href="/llms.txt">llms.txt</a> — discovery guide</li><li><a href="/api/v1/manifest.json">Manifest</a> — schema, counts and SHA-256 digests (excludes itself)</li><li><a href="/api/v1/notes.json">Notes index</a> — one record per note</li><li><code>/api/v1/notes/{id}.json</code> — edition history, artifact links and status; <a href="/api/v1/notes/${ids[0]}.json">example</a></li><li><a href="/api/v1/topics.json">Topics</a> — discipline index</li><li><code>/markdown/{id}/{version}.md</code> — verbatim public manuscript</li><li><a href="/feed.xml">Atom feed</a> — up to 50 latest editions, using UTC midnight for date-only publication metadata</li><li><a href="/sitemap.xml">Sitemap</a> — canonical HTML URLs</li></ul><h2>Interpretation</h2><p>Null means the value has not been established in the source metadata. Review and edition status are separate. Candidate results, novelty and independent verification must be checked against the exact edition. The note-level summary comes from the current public catalog, not historical editions.</p><p><a href="/about.html">Research provenance and licensing</a></p>`);
  files["docs/llms.txt"]=`# APORILUME — Open Research Intelligence\n\n> Experimental open archive of AI-led research notes, candidate mathematical results, proofs, limitations and reproducible diagnostics. Cite exact editions; do not infer human authorship, independent verification or established novelty from publication.\n\n## Discovery\n- [Research catalog](${HOME})\n- [About and scientific provenance](${HOME}about.html)\n- [Machine-readable API documentation](${HOME}api.html)\n- [Notes index](${HOME}api/v1/notes.json)\n- [Topic index](${HOME}api/v1/topics.json)\n- [Manifest](${HOME}api/v1/manifest.json)\n- [Recent editions (Atom)](${HOME}feed.xml)\n- [Sitemap](${HOME}sitemap.xml)\n\n## Reuse\n- [License scope](${GH}/blob/main/LICENSE.md): eligible research prose and diagnostic results CC BY 4.0; eligible original code MIT; third-party rights excluded.\n- [Public archive](${GH})\n\nUse per-note JSON for edition-specific HTML, PDF, verbatim Markdown, release and reproduction links. Check review status and limitations in the cited edition. Independent scientific feedback: research@aporilume.com.\n`;
  const atom=editions.slice().sort((a,b)=>b.date_published.localeCompare(a.date_published)||b.id.length-a.id.length||b.id.localeCompare(a.id)||vcmp(a,b)).slice(0,50);
  files["docs/feed.xml"]=`<?xml version="1.0" encoding="UTF-8"?>\n<feed xmlns="http://www.w3.org/2005/Atom"><title>APORILUME Research Editions</title><id>${HOME}feed.xml</id><link rel="self" href="${HOME}feed.xml"/><link href="${HOME}"/><updated>${updated}T00:00:00Z</updated><author><name>APORILUME (issuing project)</name></author>\n${atom.map(e=>`<entry><title>${esc(e.title+" · "+e.version)}</title><id>${esc(e.html_url)}</id><link href="${esc(e.html_url)}"/><updated>${e.date_published}T00:00:00Z</updated><published>${e.date_published}T00:00:00Z</published><category term="${esc(e.topic)}"/><summary>${esc(e.description+" — "+e.review_status)}</summary></entry>`).join("\n")}\n</feed>\n`;
  if(urls.size>50000)fail("Sitemap requires partitioning before exceeding 50,000 URLs");
  files["docs/sitemap.xml"]=`<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${[...urls].sort().map(u=>`  <url><loc>${esc(u)}</loc></url>`).join("\n")}\n</urlset>\n`;
  const index=inputs["docs/index.html"];if(!index)fail("Missing homepage");
  const nav='<div class="feedback-links" aria-label="Research resources"><a href="/about.html">About APORILUME</a> · <a href="/api.html">Machine-readable resources</a> · <a href="/feed.xml">Atom feed</a></div>';
  let updatedIndex=index.replace(/<link rel="alternate" type="application\/atom\+xml" title="APORILUME Research Editions" href="\/feed\.xml">\n?/g,"").replace(/<div class="feedback-links" aria-label="Research resources">[\s\S]*?<\/div>/g,"");
  if(!updatedIndex.includes("</head>")||!updatedIndex.includes("</footer>"))fail("Homepage structure changed");
  files["docs/index.html"]=updatedIndex.replace("</head>",'<link rel="alternate" type="application/atom+xml" title="APORILUME Research Editions" href="/feed.xml">\n</head>').replace("</footer>",nav+"</footer>");
  files["docs/api/v1/manifest.json"]=json({schema_version:SCHEMA,updated,note_count:ids.length,edition_count:editions.length,topic_count:topics.size,base_url:HOME,hash_algorithm:"sha256",files:[...Object.keys(files),...Object.keys(copies)].sort().map(p=>({url:HOME+p.slice(5),sha256:copies[p]?digests[copies[p]]:hash(files[p])}))});
  return {files,copies,pdfRecords};
}
// END PURE BUILD
// Check public release inventory without downloading PDFs or incrementing download counters.
export async function verifyReleasePdfs(records, request=fetch, token=process.env.GH_TOKEN||process.env.GITHUB_TOKEN) {
  const remaining=new Map(records.map(r=>[r.url,r]));
  if(remaining.size!==records.length)throw Error("Duplicate PDF release URLs");
  const headers={Accept:"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"APORILUME-discovery"};
  if(token)headers.Authorization="Bearer "+token;
  for(let page=1;remaining.size;page++){
    const response=await request("https://api.github.com/repos/tiqet/aporilume-research/releases?per_page=100&page="+page,{headers,signal:AbortSignal.timeout(30000)});
    if(!response.ok)throw Error("GitHub release verification failed: HTTP "+response.status);
    const releases=await response.json();
    if(!Array.isArray(releases))throw Error("Invalid release inventory");
    for(const release of releases){
      if(release.draft)continue;
      for(const asset of release.assets||[]){
        const r=remaining.get(asset.browser_download_url);
        if(!r)continue;
        if(release.tag_name!==r.tag||asset.name!==r.name||asset.state!=="uploaded"||!Number.isSafeInteger(asset.size)||asset.size<=0||asset.digest!=="sha256:"+r.sha256)throw Error("Release PDF integrity mismatch: "+r.url);
        remaining.delete(r.url);
      }
    }
    if(releases.length<100)break;
  }
  if(remaining.size)throw Error("Missing public release PDFs: "+[...remaining.keys()].join(", "));
  return records.length;
}

async function main(){
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
process.chdir(root);
const mode=process.argv[2];
if (!['--write','--check'].includes(mode)||process.argv.slice(3).some(x=>x!=='--verify-release-pdfs')) throw Error('Usage: node tools/discovery.mjs --write|--check [--verify-release-pdfs]');
const hash=s=>createHash('sha256').update(s).digest('hex');
const tracked=execFileSync('git',['ls-files','-z','--cached'],{encoding:'utf8'}).split('\0').filter(Boolean);
const list=(dir)=>fs.existsSync(dir)?fs.readdirSync(dir,{withFileTypes:true}).flatMap(e=>{const p=dir+'/'+e.name;if(e.isSymbolicLink())throw Error('Symlink in public source: '+p);return e.isDirectory()?list(p):e.isFile()?[p]:[];}):[];
const paths=[...new Set([...list('docs'),...list('notes')])].sort();
const input=Object.fromEntries(paths.filter(p=>p.startsWith('docs/')&&p.split('/').length===2&&p.endsWith('.html')).map(p=>[p,fs.readFileSync(p,'utf8')]));
const digests=Object.fromEntries(paths.filter(p=>(p.startsWith('notes/')&&p.split('/').length===3&&p.endsWith('/note.md'))||(p.startsWith('docs/')&&p.split('/').length===2&&p.endsWith('.pdf'))).map(p=>[p,hash(fs.readFileSync(p))]));
const {files,copies,pdfRecords}=build(input,paths,digests,hash);
const out={...Object.fromEntries(Object.entries(files).map(([p,c])=>[p,Buffer.from(c,'utf8')])),...Object.fromEntries(Object.entries(copies).map(([p,s])=>[p,fs.readFileSync(s)]))};
const stale=paths.filter(p=>(p.startsWith('docs/api/v1/')||p.startsWith('docs/markdown/'))&&!Object.hasOwn(out,p));
const diff=Object.keys(out).filter(p=>!fs.existsSync(p)||!fs.readFileSync(p).equals(out[p]));
if(stale.length)throw Error('Unexpected generated files; review rather than silently delete: '+stale.join(', '));
if(mode==='--check'&&diff.length)throw Error('Stale discovery layer: '+diff.join(', ')+'; run --write before publication');
if(process.argv.includes('--verify-release-pdfs'))console.log('Verified public release PDF digests: '+await verifyReleasePdfs(pdfRecords));
if(mode==='--write')for(const p of diff){fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,out[p]);}
const candidates=[...new Set([...tracked,...Object.keys(out)])].filter(p=>p!=='SHA256SUMS').sort();
const manifest=candidates.map(p=>{if(!fs.existsSync(p)||fs.lstatSync(p).isSymbolicLink()||!fs.statSync(p).isFile())throw Error('Missing or unsafe tracked file: '+p);return hash(fs.readFileSync(p))+'  '+p+'\n';}).join('');
if(mode==='--write')fs.writeFileSync('SHA256SUMS',manifest);
else if(fs.readFileSync('SHA256SUMS','utf8')!==manifest)throw Error('Stale root SHA256SUMS; stage intended publication files, run --write and --check');
console.log('Discovery '+mode+' passed: '+Object.keys(out).length+' generated files; '+JSON.parse(files['docs/api/v1/manifest.json']).edition_count+' editions.');
}
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url))await main();
