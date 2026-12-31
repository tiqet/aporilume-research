// Static discovery resources. Node.js 22+ standard library only.
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import {registry,applyStatus,statusPage,verifyAssets,verifyTree} from './status.mjs';
// BEGIN PURE BUILD
export function build(inputs, paths, digests, hash, status=null, previous=null) {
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
  const visibility=status?applyStatus(status,inputs,paths,digests,editions,pdfRecords,previous):null;
  const groups=new Map();for(const e of editions){if(!groups.has(e.id))groups.set(e.id,[]);groups.get(e.id).push(e);}
  const vcmp=(a,b)=>{const x=a.version.slice(1).split("."),y=b.version.slice(1).split(".");for(let i=0;i<3;i++){const u=BigInt(x[i]),v=BigInt(y[i]);if(u!==v)return u>v?-1:1;}return 0;};
  const ids=[...groups.keys()].sort((a,b)=>a.length-b.length||(a<b?-1:a>b?1:0)), notes=[], topics=new Map();
  for(const id of ids){
    const es=groups.get(id).sort(vcmp), row=rows.get(id), curr=es.filter(e=>e.edition_status==="current");
    if(es.some(e=>e.withdrawal)){
      if(curr.length || es.length!==1 || row)fail('Withdrawn note in active catalog or conflicting editions: '+id);
      const e=es[0];
      urls.delete(e.html_url);
      if(!urls.has(e.withdrawal.notice_url))fail('Withdrawal notice must be discoverable');
      files[`docs/api/v1/notes/${id}.json`]=json({schema_version:'1.1.0',id,title:e.title,topic:e.topic,type:e.type,
        status:'withdrawn',current_version:null,date_published:e.date_published,review_status:e.review_status,
        author:e.author,publisher:e.publisher,edition_count:es.length,html_url:e.withdrawal.notice_url,
        metadata_url:HOME+`api/v1/notes/${id}.json`,withdrawal:e.withdrawal,candidate_contribution_and_limits:null,editions:es});
      continue;
    }
    if(curr.length!==1)fail("Expected one current edition for "+id);
    const e=curr[0], historical=visibility?.[id]==='historical';
    if(historical){
      if(row)fail('Historical note in active catalog '+id);
      for(const edition of es)urls.delete(edition.html_url);
    }else if(!row||row.version!==e.version||row.title!==e.title||row.topic!==e.topic||row.date!==e.date_published)fail("Stale public catalog "+id);
    const record=pdfRecords.find(r=>r.id===id&&r.version===e.version);
    if(!historical&&record.releaseOnly&&catalogLinks.get(id).some(links=>!links.includes(record.url)))fail("Current catalog PDF link mismatch "+id);
    const metadata_url=HOME+"api/v1/notes/"+id+".json";
    const note={id,title:e.title,topic:e.topic,type:e.type,current_version:e.version,date_published:e.date_published,review_status:e.review_status,author:e.author,publisher:e.publisher,edition_count:es.length,html_url:e.html_url,metadata_url};
    if(visibility)note.visibility=visibility[id];
    files["docs/api/v1/notes/"+id+".json"]=json({schema_version:visibility?'1.2.0':SCHEMA,...note,candidate_contribution_and_limits:row?.summary??null,editions:es});
    if(historical)continue;
    notes.push(note);
    if(!topics.has(e.topic))topics.set(e.topic,[]);topics.get(e.topic).push({id,title:e.title,metadata_url,html_url:e.html_url});
  }
  for(const id of rows.keys())if(!groups.has(id))fail("Catalog has no edition "+id);
  const nonwithdrawn=editions.filter(e=>e.edition_status!=='withdrawn');
  const active=nonwithdrawn.filter(e=>visibility?.[e.id]!=='historical');
  const updated=editions.map(e=>e.withdrawal?.date??e.date_published).sort().at(-1);
  const counts={schema_version:'1.2.0',updated,note_count:notes.length,edition_count:nonwithdrawn.length,
    historical_note_count:ids.filter(id=>visibility?.[id]==='historical').length,active_edition_count:active.length,
    permanent_id_count:ids.length,archived_edition_count:editions.length,withdrawn_edition_count:editions.length-nonwithdrawn.length};
  files["docs/api/v1/notes.json"]=json({...counts,notes});
  files["docs/api/v1/topics.json"]=json({schema_version:SCHEMA,topics:[...topics.keys()].sort().map(topic=>({topic,notes:topics.get(topic)}))});
  const page=(name,title,body)=>`<!doctype html>\n<html lang="en"><head><meta charset="utf-8"><link rel="icon" href="/favicon.ico" sizes="16x16 32x32 48x48 64x64 128x128 256x256">\n<link rel="icon" type="image/svg+xml" sizes="any" href="/favicon.svg"><meta name="viewport" content="width=device-width, initial-scale=1"><title>${esc(title)} — APORILUME</title><link rel="canonical" href="${HOME}${name}"><meta name="description" content="${esc(title)}. APORILUME open research archive."><link rel="stylesheet" href="header.css"><link rel="stylesheet" href="reader.css"><style>body{max-width:65rem;margin:auto;padding:0 6%;font:1.15rem/1.65 Georgia,serif;color:#172d32;background:#fcfbf7}a{color:#006051}main{padding:1rem 0 2rem}code{overflow-wrap:anywhere}footer{border-top:1px solid;padding:1rem 0}</style></head>\n<body><header><a href="/"><strong>APORILUME</strong></a> · Open Research Intelligence</header><main><h1>${esc(title)}</h1>${body}</main><footer><a href="/">Research notes</a> · <a href="/about.html">About</a> · <a href="/api.html">Machine-readable resources</a></footer></body></html>\n`;
  files["docs/about.html"]=page("about.html","About APORILUME",`<p>APORILUME is an experimental open research initiative exploring collaboration between human and machine intelligence. The archive presents AI-led research notes, candidate mathematical results, proofs, limitations and reproducible diagnostics for independent scrutiny.</p><h2>Research integrity and authorship</h2><p>APORILUME is the issuing research project. AI involvement is disclosed; organizational attribution does not imply human authorship or independent peer review. Consult the exact edition for claims, assumptions, evidence and review status. Unreviewed results must not be treated as independently established. Corrections and historical editions remain identifiable.</p><h2>Reuse and verification</h2><p>Eligible research prose and original diagnostic results are licensed under <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>; eligible original code is MIT-licensed. See the <a href="${GH}/blob/main/LICENSE.md">scope of licenses</a>. Cite the precise version and verify the evidence. Third-party rights are not granted.</p><h2>Scientific feedback</h2><p>Independent researchers are invited to identify errors, related work and improvements. Send <a href="mailto:research@aporilume.com">private feedback</a> or use the edition-specific public feedback links. GitHub issues are public. Contributors are acknowledged only with consent.</p><p><a href="/api.html">Machine-readable resources</a> · <a href="${GH}">Public archive</a></p>`);
  files["docs/api.html"]=page("api.html","Machine-readable resources",`<p>Public read-only static resources. No account, API key or JavaScript is required. Schema 1.2.0 for the manifest, notes index and nonwithdrawn notes; withdrawn record 1.1.0, topics 1.0.0. Cite the exact edition.</p>
<ul><li><a href="/llms.txt">llms.txt</a> — discovery guide</li><li><a href="/api/v1/manifest.json">Manifest</a> — schema, counts and SHA-256 digests (excludes itself)</li><li><a href="/api/v1/notes.json">Notes index</a> — one record per active note</li><li><code>/api/v1/notes/{id}.json</code> — edition history, artifact links and status; <a href="/api/v1/notes/${notes[0]?.id??ids[0]}.json">example</a></li><li><a href="/api/v1/topics.json">Topics</a> — active discipline index</li><li><code>/markdown/{id}/{version}.md</code> — verbatim public manuscript</li><li><a href="/feed.xml">Atom feed</a> — up to 50 latest editions of active notes, using UTC midnight for date-only publication metadata</li><li><a href="/sitemap.xml">Sitemap</a> — canonical discovery URLs</li></ul>
<h2>Interpretation</h2><p>Review and edition status are separate. Candidate results, novelty and independent verification must be checked against the exact edition. The note-level summary comes from the current public catalog, not historical editions.</p><p><a href="/about.html">Research provenance and licensing</a></p>`);
  files["docs/llms.txt"]=`# APORILUME — Open Research Intelligence\n\n> Experimental open archive of AI-led research notes, candidate mathematical results, proofs, limitations and reproducible diagnostics. Cite exact editions; do not infer human authorship, independent verification or established novelty from publication.\n\n## Discovery\n- [Research catalog](${HOME})\n- [About and scientific provenance](${HOME}about.html)\n- [Machine-readable API documentation](${HOME}api.html)\n- [Notes index](${HOME}api/v1/notes.json)\n- [Topic index](${HOME}api/v1/topics.json)\n- [Manifest](${HOME}api/v1/manifest.json)\n- [Recent editions (Atom)](${HOME}feed.xml)\n- [Sitemap](${HOME}sitemap.xml)\n\n## Reuse\n- [License scope](${GH}/blob/main/LICENSE.md): eligible research prose and diagnostic results CC BY 4.0; eligible original code MIT; third-party rights excluded.\n- [Public archive](${GH})\n\nUse per-note JSON for edition-specific HTML, PDF, verbatim Markdown, release and reproduction links. Check review status and limitations in the cited edition. Independent scientific feedback: research@aporilume.com.\n`;
  if(status){
    files['docs/llms.txt']=files['docs/llms.txt'].replace('## Discovery\n',
      `## Discovery\n- [Historical records and edition status](${HOME}editions.html) — selection of a current edition is distinct from active promotion. The notes index, topic index and feed are curated.\n`);
    files['docs/editions.html']=page('editions.html','Edition status',statusPage(editions,esc));
    urls.add(HOME+'editions.html');
    files['docs/api.html']=files['docs/api.html'].replace('</main>',
      `<h2>Historical records</h2><p>Active: ${notes.length} · Historical: ${counts.historical_note_count} · Nonwithdrawn editions: ${nonwithdrawn.length}. `+
      `The archive retains ${ids.length} permanent IDs and ${editions.length} edition records. `+
      `Note visibility (active or historical) governs the notes and topics indexes, feed and article sitemap, not edition selection. Historical notes retain a current version and have a null catalog summary.</p>`+
      (counts.withdrawn_edition_count?`<p>A withdrawn note has status withdrawn and current_version null. Original files predate the warning. `+
      `<a href="/withdrawal-00001.html">Withdrawal notice for 00001</a> · <a href="/api/v1/notes/00001.json">Historical metadata</a>.</p>`:'')+
      '<p><a href="/editions.html">Edition status</a> is authoritative. Relative reader labels are snapshots, not live status. Review status is separate.</p></main>');
  }
  const atom=active.slice().sort((a,b)=>b.date_published.localeCompare(a.date_published)||b.id.length-a.id.length||b.id.localeCompare(a.id)||vcmp(a,b)).slice(0,50);
  files["docs/feed.xml"]=`<?xml version="1.0" encoding="UTF-8"?>\n<feed xmlns="http://www.w3.org/2005/Atom"><title>APORILUME Research Editions</title><id>${HOME}feed.xml</id><link rel="self" href="${HOME}feed.xml"/><link href="${HOME}"/><updated>${updated}T00:00:00Z</updated><author><name>APORILUME (issuing project)</name></author>\n${atom.map(e=>`<entry><title>${esc(e.title+" · "+e.version)}</title><id>${esc(e.html_url)}</id><link href="${esc(e.html_url)}"/><updated>${e.date_published}T00:00:00Z</updated><published>${e.date_published}T00:00:00Z</published><category term="${esc(e.topic)}"/><summary>${esc(e.description+" — "+e.review_status)}</summary></entry>`).join("\n")}\n</feed>\n`;
  if(urls.size>50000)fail("Sitemap requires partitioning before exceeding 50,000 URLs");
  files["docs/sitemap.xml"]=`<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${[...urls].sort().map(u=>`  <url><loc>${esc(u)}</loc></url>`).join("\n")}\n</urlset>\n`;
  const index=inputs["docs/index.html"];if(!index)fail("Missing homepage");
  const nav='<div class="feedback-links" aria-label="Research resources"><a href="/about.html">About APORILUME</a> · <a href="/api.html">Machine-readable resources</a> · <a href="/feed.xml">Atom feed</a></div>';
  let updatedIndex=index.replace(/<link rel="alternate" type="application\/atom\+xml" title="APORILUME Research Editions" href="\/feed\.xml">\n?/g,"").replace(/<div class="feedback-links" aria-label="Research resources">[\s\S]*?<\/div>/g,"");
  if(!updatedIndex.includes("</head>")||!updatedIndex.includes("</footer>"))fail("Homepage structure changed");
  files["docs/index.html"]=updatedIndex.replace("</head>",'<link rel="alternate" type="application/atom+xml" title="APORILUME Research Editions" href="/feed.xml">\n</head>').replace("</footer>",nav+"</footer>");
  files["docs/api/v1/manifest.json"]=json({...counts,topic_count:topics.size,base_url:HOME,hash_algorithm:"sha256",files:[...Object.keys(files),...Object.keys(copies)].sort().map(p=>({url:HOME+p.slice(5),sha256:copies[p]?digests[copies[p]]:hash(files[p])}))});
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
const file='editions.json';
if(!tracked.includes(file)||!tracked.includes('tools/status.mjs')||!fs.lstatSync(file).isFile())throw Error('Missing tracked registry or module');
const status=registry(fs.readFileSync(file),'4f2822e06f5f2f3eb720a7bbb215e4e18383e9ad9912e0e92e879f0d246889f2');
const prior='editions.previous.json';
if(!tracked.includes(prior)||!fs.lstatSync(prior).isFile())throw Error('Missing tracked registry baseline');
const previous=registry(fs.readFileSync(prior),'267046480d8c6bf0783ad27dd2c2381f04fbcfc697af8aec9f4078bff8b42f1a');
for(const p of paths.filter(p=>/^docs\/[^/]+\.html$/.test(p)||p.startsWith('notes/')||p.endsWith('.pdf'))){
  if(!tracked.includes(p))throw Error('Untracked edition input: '+p);
  if(p.endsWith('.html'))digests[p]=hash(fs.readFileSync(p));
}
const {files,copies,pdfRecords}=build(input,paths,digests,hash,status,previous);
const frozenFiles={
  "docs/amg-001-v0.1.0.pdf": "904a3d89519f688cd47c6c3d7a22fb0ad6596f80dba76652f214e7828ab5fc59",
  "docs/deletions-002-v0.1.0.pdf": "31f30f01f731162b77799d8e653dac2a81f216b0bf4d2fda6809678c9545ca83",
  "docs/line-00006-v0.1.0.pdf": "2e6e643e87d3b70541981ffd3bc3c50cbf18d65683a57736e41e18e97236b022",
  "docs/line-00006-v0.2.0.pdf": "325136a4c1b977199d800ea63d042389e1765671b51b3d6eb66a9ac728afa7fb",
  "docs/nystrom-00007-v0.1.0.pdf": "db0bcdb5338f65d3168c920e4d35c72e0e2304c8d36cf64485349a7ef1398873",
  "docs/prophet-00003-v0.1.0.pdf": "7f5ef3f1682e31485e1e6ecb0169f8e0b0e995d97b0e335b349a63d52bbf18b0",
  "docs/semilinear-00005-v0.1.0.pdf": "3ce95f33a3a2d081ee4fee26a55b87f97dd8d9854170b7685d034c3d2966861e",
  "docs/window-00004-v0.1.0.pdf": "4acbdab9d79980179137c0833e3cc861d37e988fc91fa10acb1f8cd731084dc8",
  "notes/amg-001/CITATION.cff": "ad0785921aeb289ae973fb6a27a5191f86f0d243ed89f6879ab06f38df484475",
  "notes/amg-001/defect.py": "b2259ec957440461e6caaf5e0672c9b35d432680a1797ef6e6db40ccb9ae8cf4",
  "notes/amg-001/note.md": "6573fa734ccc75960973a3c2c99e7b109b4f0c253f2b83781d1b02594f6b429f",
  "notes/amg-001/results.txt": "776befba5fc7845401836c9e8ca8eb553c6cff38c598bf65027e3bdba6e4c235",
  "notes/amg-001/test_defect.py": "8b6907a6a76dfd25ed7fce140f9573ff1c88d9d145bb3a9f8283639744ea302e",
  "notes/crossings-00011/CITATION.cff": "6039d3aff333bab8281f784e15173433dbee1c211711ffb14c1630a942f58560",
  "notes/crossings-00011/FONT_INPUTS.txt": "550bb0bcefcdcefbaf09caa40bb22dbbb4d8b2eab08389b3becbd3643becc4b2",
  "notes/crossings-00011/LEAN.md": "e00c70df05e8d47e6f0f5e5d24ffb635cd95e59b3b975d1ea08e7a2c15d7e411",
  "notes/crossings-00011/LICENSE.md": "e460344f159f3d45b0f34b0b66c221b3c786672896a36d57470ea062378740c0",
  "notes/crossings-00011/THIRD_PARTY_NOTICES.md": "f944cabe313c7fe8ed885590923e2c8e77fc2a71600664ca31e1e99e11282525",
  "notes/crossings-00011/computation/REPLAY.md": "c7c277ae203bfec2859c6a326f351f9992504108130568215a465356ac18170a",
  "notes/crossings-00011/computation/certified.csv": "40bb699dde81db6762ccc5fd956d0e30668f9f51f6490f8f9bac7155b4f68bc2",
  "notes/crossings-00011/computation/repair.csv": "219591cea1bd116c49514e759290da9c5489c7e0ae7677d3932a1016e680af0a",
  "notes/crossings-00011/computation/shapes.csv": "9cfcb9f1d005a68351b99353c289182d73fb7a405e4dc9f27f1d7e2a36e214d9",
  "notes/crossings-00011/figures/one-cell.svg": "76d8a7d5310d714678f85888bbaff6ef8db59168c81597e11e1c0a4eb9e3e012",
  "notes/crossings-00011/figures/reduction.svg": "490ecbf2e0b3c9b683e92af5b2ea295d94e7937980dcdd39ea8f242d9fe6d305",
  "notes/crossings-00011/figures/terminal.svg": "00e9e7f464d0c4e1ca363b924f4de2d723a1d6591869bc2df3be4b1a0cae3ebb",
  "notes/crossings-00011/lean/Aporilume.lean": "ac0078f8f82e803e388f8704e7ea78a84a815f0a2d47d230ac85ecfbe72d9cd4",
  "notes/crossings-00011/lean/Aporilume/CrossingArithmetic.lean": "c6a3d8cb929f7921660f5fb2f392d05645ef4489551ec7483b13301782611e23",
  "notes/crossings-00011/lean/Aporilume/CrossingBlocks.lean": "1a03aab20268bc1c927f622e21f25cf3489f903ffa110a1d5d18c10e6791719d",
  "notes/crossings-00011/lean/Aporilume/CrossingBridge.lean": "325033058f5f2b614f4f214a5eeb293397193daf672fde9eb9280f1bc3f9cbdf",
  "notes/crossings-00011/lean/Aporilume/CrossingCharges.lean": "7872acaa1f5e26143e343ed0e2c5f03a4c012285c93267b03f384b7f71b1e9d7",
  "notes/crossings-00011/lean/Aporilume/CrossingCuts.lean": "31987ce01b50ae5834d00cbb0c781bc53576a3c8753272c60e4ca2fdbaa81f56",
  "notes/crossings-00011/lean/Aporilume/CrossingDP.lean": "517d436513b0a309ea4b9d6e392d60fc86a78e430c7d4295a0b3ef81547cdf05",
  "notes/crossings-00011/lean/Aporilume/CrossingGaps.lean": "855180413fde398afef305db7fd66fd1fcb7b12d247a45e50a032138b9ee1919",
  "notes/crossings-00011/lean/Aporilume/CrossingGeometry.lean": "6a2c3de8f0d2d04e5b93985b760024f2e6b6e0d607f99403db45498e877ec87b",
  "notes/crossings-00011/lean/Aporilume/CrossingHall.lean": "2d75f8a57b9dd732e2bd8b13f33dc0d63d987efc2d3b905050441b1d377a6325",
  "notes/crossings-00011/lean/Aporilume/CrossingHard.lean": "d5e8e51dc77b28e6e5bde980d0a8f2f735a81954ceeda2834296e232baf694a1",
  "notes/crossings-00011/lean/Aporilume/CrossingInitial.lean": "9500bdd05cb78698c8b841ba13ab48a6587496a38b323ab5386d937d69976ad3",
  "notes/crossings-00011/lean/Aporilume/CrossingLedger.lean": "8cb18f2d51a55de85ccf20e3721282b9675097cb083e9e1b5edbbe7ae5677bb2",
  "notes/crossings-00011/lean/Aporilume/CrossingMargins.lean": "87b2656d7b15123aebf4d12ffed78f75dae4c280163b0e35f045ba4955f84f3b",
  "notes/crossings-00011/lean/Aporilume/CrossingNormal.lean": "ea83716a25fd89390e5ce573ee15fe80d1e4eea5cf6e1709a3083732d870ed93",
  "notes/crossings-00011/lean/Aporilume/CrossingRepair.lean": "c64d48595675d1433c25c282716f5250dd72ed080b3db70ab369cf9478e2632c",
  "notes/crossings-00011/lean/Aporilume/CrossingRoute.lean": "71b748c5dcd9ef364c1a9d2c8a1c54598e5e2ffa4c0042908ac06f1aaea62ace",
  "notes/crossings-00011/lean/Aporilume/CrossingSlab.lean": "7924555c0bf339016c1dfe9b94b7b6e7888e39dd05ffe06d1892fe9708eb9a9c",
  "notes/crossings-00011/lean/Aporilume/CrossingThreshold.lean": "3b6ae6327e83eb12b1fab77f8991fe2c873715047fbc2e9235cee9c35b142d5e",
  "notes/crossings-00011/lean/Aporilume/CrossingWord.lean": "913def3f0748a03d10d5730b69099d64b0971fe4a521637696bb78e7e2329e15",
  "notes/crossings-00011/lean/PROVENANCE.json": "451846ca994e29b92ecf96e3c9931ab3300532874a62535c5a21a0436c64a267",
  "notes/crossings-00011/lean/lake-manifest.json": "3fcd901d4105f9b9bf06e328623a232f142768404bc1530dc884b93dda1ce30e",
  "notes/crossings-00011/lean/lakefile.toml": "2333b978905a05749f7a1fd6bcc04b7e159610e726fe1cf257ed382463aa1e11",
  "notes/crossings-00011/lean/lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
  "notes/crossings-00011/note.md": "a8941ae4de1bc96080250cddf0476d767fc357201f40822eb0234c5cfefedb30",
  "notes/crossings-00011/notices/fonts-freefont-ttf.txt": "18834b9bd37876d71e37a5aa9b2e2a003bd66c52e1e3cfbbf7456a6d9b2b7a44",
  "notes/crossings-00011/notices/fonts-lato.txt": "1e6ccc54aa0b0aa4188cda121174f17cf1c28bac9734749bbe1128bb6dd89a97",
  "notes/crossings-00011/notices/fonts-liberation.txt": "f32df582a2aab128c07b2f7e36e7b928dc5f6bd82657b905c04f91459f9e5cf9",
  "notes/deletions-002/CITATION.cff": "056d543b69a113b90e390f20b67ea93c4055eaea548cb13be1f58a5f3728db62",
  "notes/deletions-002/README.md": "b037ffed77ae5bd072e95efb179761909590cd5a7dc00b50e31ea727acfe6ecf",
  "notes/deletions-002/SHA256SUMS": "34564d146df46c8a22a0d979ae78e9b65db414ffee9377e95f35c107a1007fcc",
  "notes/deletions-002/deletions.py": "ca8c94b7db4f5719fe3b6090d2a458a55055cee951462e2e2dd0bda010931d74",
  "notes/deletions-002/note.md": "d9f3feeb8f15460644a9f3b71ec2d5b63895456fa43894e52b56ec197d1f1fde",
  "notes/deletions-002/results.txt": "db9f23cbfb761dd87abb5a5aa14f6edb9d370d79e64e2d39566bb67769bf3024",
  "notes/deletions-002/test_deletions.py": "a84bfc4daa4698071cfa458d5df1fd4f6954949f178548a0f2256f31c29c19bb",
  "notes/equalizers-00009-v0.2.0/CITATION.cff": "5a1910ea6d086ee931d0e6b84794fd61f4593750afe75e7741ca032426f96c03",
  "notes/equalizers-00009-v0.2.0/EVIDENCE.md": "037aa818641dbcf8c917ce6f96ab6db8a4c292454672b26372befb8dcf72735d",
  "notes/equalizers-00009-v0.2.0/LICENSE.md": "e576a37505ed9e6d937735f919c8e505c59229fd0e335efeac345f76106db7c3",
  "notes/equalizers-00009-v0.2.0/REPLAY.md": "13c4d3cd9d08c75a1715347a3273a9efff25d9f45d3cec7e2ecfda63bfb1cbe3",
  "notes/equalizers-00009-v0.2.0/THIRD_PARTY_NOTICES.md": "75e8c0f0aee16cb8043947d96406f546870b440c28dff6fc524d9a04dd2a630b",
  "notes/equalizers-00009-v0.2.0/experiments/witness9-pilot.txt": "d79fc6d8a9d92d4e5378a4b6ba63051f78652c577a2ef77e9b58e7bca7a0eaee",
  "notes/equalizers-00009-v0.2.0/experiments/witness9-run.txt": "409a63b344a60ec36e4194af49db696da114ed819a6f0363e63d4662d9f671ff",
  "notes/equalizers-00009-v0.2.0/logs/C.txt": "0e96231f0195256eec9310a5886a2c542e078dc4f0e70cce68fdd9dd2b943ea7",
  "notes/equalizers-00009-v0.2.0/logs/R.txt": "2ef49caf7847d67bb0c9ea56a933eb68f8a9cfc16876e1d79559caa549faf399",
  "notes/equalizers-00009-v0.2.0/note.md": "ea1df0b42aecd202ecc5b0fb68638f32c9d48ad934493f8413991b4aae6b362c",
  "notes/equalizers-00009-v0.2.0/notices/fonts-freefont-ttf.txt": "18834b9bd37876d71e37a5aa9b2e2a003bd66c52e1e3cfbbf7456a6d9b2b7a44",
  "notes/equalizers-00009-v0.2.0/notices/fonts-lato.txt": "1e6ccc54aa0b0aa4188cda121174f17cf1c28bac9734749bbe1128bb6dd89a97",
  "notes/equalizers-00009-v0.2.0/notices/fonts-liberation.txt": "f32df582a2aab128c07b2f7e36e7b928dc5f6bd82657b905c04f91459f9e5cf9",
  "notes/equalizers-00009-v0.2.0/simulations/revision122.py": "3792f329a72b7dcf116fe08c58adfba68fad292c073d829eca4fb47aca45275a",
  "notes/equalizers-00009-v0.2.0/simulations/transverse103.py": "a1d88ba0fe527ab7a3de2e5a250aca29331b41a04df57500277fd3fdb57a88b8",
  "notes/equalizers-00009-v0.2.0/simulations/tube9.py": "1c79e6829ca62d2874ad6c39f765dcf292cb9404bfc9fb63ed97a839dcb6a46a",
  "notes/equalizers-00009-v0.2.0/simulations/witness9.py": "e3e79a75767ff795afbc4de772e41cebf4e0e524649c8ff6f10842931b2bf140",
  "notes/equalizers-00009-v0.2.0/tests/test_witness9.py": "774cfb6f87e6996d14fb4c39b99097d8e4ece56e90c988a62936a0a05655b358",
  "notes/equalizers-00009-v0.2.0/tools/replay/check_log.py": "31910f6434c570cebd1b4b73abc62cf3c7c75cf4f4600ace1fd1110e285f6002",
  "notes/equalizers-00009/CITATION.cff": "bad7090ef81c0bf6af937d902e27ed254acf092de8e42d7f97b77ed61f9fd3d5",
  "notes/equalizers-00009/LICENSE.md": "c4211a5456f366b9c318056f2567e927eae7c6fe35d3f90349185560937272ab",
  "notes/equalizers-00009/README.md": "04dcb8ceec9f26ddd447aedee5934d0cdb5581d072f0f1511ccc322492837289",
  "notes/equalizers-00009/expected.txt": "4461904cbab636bc4f40653c0c7abad8a69175ca53dc52c38fa9ed570633704a",
  "notes/equalizers-00009/mathematics/lean/Aporilume/Transverse.lean": "7fabdbd00c752503ba72250a8e061594da1f326cd38c856485703969d8d76d6e",
  "notes/equalizers-00009/mathematics/lean/lake-manifest.json": "3fcd901d4105f9b9bf06e328623a232f142768404bc1530dc884b93dda1ce30e",
  "notes/equalizers-00009/mathematics/lean/lakefile.toml": "2333b978905a05749f7a1fd6bcc04b7e159610e726fe1cf257ed382463aa1e11",
  "notes/equalizers-00009/mathematics/lean/lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
  "notes/equalizers-00009/note.md": "70bd911d0530c286d634f4a52aed0cc77e11b8ed13e8429a5d80a91bac8d61c6",
  "notes/equalizers-00009/simulations/transverse.py": "a1d88ba0fe527ab7a3de2e5a250aca29331b41a04df57500277fd3fdb57a88b8",
  "notes/equalizers-00009/tests/test_transverse.py": "0e74f91474dd66716cc1705dcaf3963df0787d99c06c9c3e386f5560730da7a6",
  "notes/line-00006-v0.2.0/CITATION.cff": "4ef8803945c454ea57b6ff5622682d2dbeebe68a0b04641592d6aa9013b4a35e",
  "notes/line-00006-v0.2.0/LICENSE.md": "3b53eabaf8f9bcf1983336920e954cf23acdd175b7e7fa1367f560b0faa66938",
  "notes/line-00006-v0.2.0/README.md": "2191919bd3c0874d92ef9c3f24d8bbc855181b26cc2960317de636a9979d3b47",
  "notes/line-00006-v0.2.0/SHA256SUMS": "1e94e150c3fde60c6af2172bc806703475f823b64f2110aed66638a9cf0656dd",
  "notes/line-00006-v0.2.0/atomic52.py": "0d6f895f4ac3c48e6383feb0721617823b3c6cccf4f41396b654294843fe1466",
  "notes/line-00006-v0.2.0/dominance42.py": "c95b02ac9704263de8b526944de60da6d9f0f91c70291aa698648cbeba702a20",
  "notes/line-00006-v0.2.0/engineering/README.md": "a78637118bb1ee7c83fe9ac5862810572e04a27e236568358bd20a0b9e95230e",
  "notes/line-00006-v0.2.0/engineering/__init__.py": "3b2ea90d2ba38a45b2b04b0a5429dc9d59c5ff13ab7cc04f537012fbde30e878",
  "notes/line-00006-v0.2.0/engineering/data/certified44-ordinary.csv": "9b54e545febbd9bd5c20ce12160de25ea061ecd1e0a49b0efeea19f744962942",
  "notes/line-00006-v0.2.0/engineering/data/certified44-stress.csv": "9ac767b23e48ededeafaac465f9e082a8845f95c092962d0b2a72ca0ec4f9353",
  "notes/line-00006-v0.2.0/engineering/data/guard40-dev.csv": "4ed1601e1f9c9809f28f39a837a971092cf2b0c97864cc788e8b6924a7e0c35e",
  "notes/line-00006-v0.2.0/engineering/data/guard40-fresh.csv": "4d38cb5c0856b6cb488443c4e07d28e14dba5d59bb0c84b3797c50776fdea0f6",
  "notes/line-00006-v0.2.0/engineering/data/guard40-stress.csv": "29ddf28734810bf97fa5eeac6ff12e2442467a6120fb824bbafcf280020ec250",
  "notes/line-00006-v0.2.0/engineering/data/heads46/fast.csv": "2234dac9cb644d3e32eb474772f40190e270dd70c97627895ed9186411b4b4e5",
  "notes/line-00006-v0.2.0/engineering/data/heads46/oracle.csv": "caf7b9a09c3b7e794943e14efc3c2999a342c7fcbf68a3c27206ece81b642251",
  "notes/line-00006-v0.2.0/engineering/data/heads46/paired.csv": "3642e582a7c02784a8b65c9d6ffcda919344513670b5877162d2882d95b918f7",
  "notes/line-00006-v0.2.0/engineering/data/heads46/timed.csv": "10a74d7079b285fd93072a96d248da7315d15eaa5d74c2f610e6312810a646d3",
  "notes/line-00006-v0.2.0/engineering/data/relay48/debug.csv": "353d870e9ced668992e29d3d8fdd46e2ef0e58c201b2a9384cfaf3aae77ea6e2",
  "notes/line-00006-v0.2.0/engineering/data/relay48/fast.csv": "dc2c2d2439c15e816a7b50fc73d3c0ca151137339b56bf0241b4b8292defeefa",
  "notes/line-00006-v0.2.0/engineering/data/relay48/fast_check.csv": "9007f006594700834dfe6160f7989f4f04f2ab69085561b947e32b2e1f77213f",
  "notes/line-00006-v0.2.0/engineering/data/relay48/san.csv": "8c4121e636b6a41c1dcaed0350fcd19190e53a8c680ca60da562d9a00ff5d885",
  "notes/line-00006-v0.2.0/engineering/data/relay48/single.csv": "76150654e2fbe97ca8484658474046e551e8b4185a9720d1b8184887755b7fc7",
  "notes/line-00006-v0.2.0/engineering/data/relay48/verified.csv": "10ee0f942fc92e302a20ff909425ce57b546b10d57771e56437fcc88ef526552",
  "notes/line-00006-v0.2.0/engineering/data/relay50/attempts.csv": "7d852b6c1eb33a0506fcd5ff9556736c97922431a0d1d4026d77123b74afe7b1",
  "notes/line-00006-v0.2.0/engineering/data/relay50/edges.csv": "d281e56908aa35cfa55a2df6a40326ea11612bd58762c679a780492f333bcd1e",
  "notes/line-00006-v0.2.0/engineering/data/relay50/trials.csv": "f90726e6ac212fd4988b0733600232e066447d40260c8e53dec4cce76bf90bdd",
  "notes/line-00006-v0.2.0/engineering/data/second.csv": "2b339b696660153d79424ebebc33dc746dfd96e1be986b1751aab9aaf21a42fb",
  "notes/line-00006-v0.2.0/engineering/data/veto.csv": "bea177cd7c8e523c7e3d9a17caba8ddd18913570f8ba2a7f0fc86bff2f745b58",
  "notes/line-00006-v0.2.0/engineering/simulations/__init__.py": "3ed8f02366a4bb3e1efb1d775c8c58b3579b66b8f13efd80cdbd3cf749ccc8b0",
  "notes/line-00006-v0.2.0/engineering/simulations/certified44.py": "a48a7d7010d143602e0c9b580b080e0782cf16d107da97e720be57029450669e",
  "notes/line-00006-v0.2.0/engineering/simulations/guard40.py": "9a0ce37f63b2d1e7c7799bf6cd42b39e80255cf515436cf4be6a57e96c0f384b",
  "notes/line-00006-v0.2.0/engineering/simulations/heads46.c": "36648bd84e041609ce9c53990914f53d3830d8a003dbfc762d4ece6714b95180",
  "notes/line-00006-v0.2.0/engineering/simulations/heads46.py": "522b7103b7de7b3593db00e8ccf486c7bb9812328f9fa902926ad1b180b67ed1",
  "notes/line-00006-v0.2.0/engineering/simulations/local_frames.py": "8b1e8d0528a1a257ca9caaa6c768bdb32fabcc277c2381e2705b31256ddce771",
  "notes/line-00006-v0.2.0/engineering/simulations/relay48.py": "aa84bd8902f7f16c8400017e2d6795e8455b8c243a649b8587e9218c4c565720",
  "notes/line-00006-v0.2.0/engineering/simulations/relay50.py": "3c8aa7d4f5a97a46dadd3f4d5792b7350c32e1a4e57a0a0fbc119ce43fabbb04",
  "notes/line-00006-v0.2.0/engineering/simulations/report46.py": "6a8b6117573ebc340edef4f0a46fc2059aaa009eb2fa45e9ad955354aaadcc1c",
  "notes/line-00006-v0.2.0/engineering/simulations/report48.py": "5f9fbb2f790a2f5e7a9da712b205251c86467a9246fecfb486fcb2e04ff442a6",
  "notes/line-00006-v0.2.0/engineering/simulations/veto.py": "fb31fedd5edff1af74b10dde6739253276387afb34840d4b0e026ce34b611490",
  "notes/line-00006-v0.2.0/engineering/simulations/virtual38.py": "4f618952757975daa4a0420052de4e225f7347e0f7686fc30dcd6fb752cbbd83",
  "notes/line-00006-v0.2.0/engineering/tests/physical.py": "e4aa42007955ccbdff2dcd979a6e7f717ca4d4c790a43b866391a479b485aaeb",
  "notes/line-00006-v0.2.0/engineering/tests/test_certified44.py": "099711629521a90eb84b39bc8ef3bc5546f35f4a54f11c4da060a2604316e70e",
  "notes/line-00006-v0.2.0/engineering/tests/test_guard40.py": "ba463890ac77593ea12ca31f684fd9442e2f58afc37532f9c1f9de751e9d0107",
  "notes/line-00006-v0.2.0/engineering/tests/test_heads46.py": "3da936e82c9226fe31f468ef6d53ca630efad1a45eba354777d6bab552f68365",
  "notes/line-00006-v0.2.0/engineering/tests/test_relay48.py": "bb8de84d0cc8f21700ca25e49f52cb3bb1f237b1f17d0eece317e7dcc12670ce",
  "notes/line-00006-v0.2.0/engineering/tests/test_relay50.py": "f7ce85f7e56ee34cd832dbbf1b12a5738f74bde1eed4db427ab6238feb46919c",
  "notes/line-00006-v0.2.0/engineering/tests/test_veto.py": "0958566bb0e08aff7b4c03afe860f45899183b2af1f77e89cb6a845ee8d07d2f",
  "notes/line-00006-v0.2.0/engineering/verify.py": "4db82dc3f56868af34b74504939952d2302f154e9036a5d4e85b3d635b4369db",
  "notes/line-00006-v0.2.0/local_frames.py": "6c853180c707d38b4442c50d5ee99a60b0804afa3423c7f2b5b7d933a09cc66a",
  "notes/line-00006-v0.2.0/note.md": "d730292505961c85f7cf5e5b13303531d2f3bc7ee73249b696473f85733a137e",
  "notes/line-00006-v0.2.0/reservation.py": "0611b6b9e69741d23d1004afda92f266b57489b557996e3308b1dca920d87538",
  "notes/line-00006-v0.2.0/results.txt": "78e2cb8ca008e19c7d9483c5bf43a7728abf9a025b02da50f0672fb8acb1c39b",
  "notes/line-00006-v0.2.0/test_atomic52.py": "d4543a08e860212d52b0fa8fb7566af01a73fe08d6c064ddb0038b9953cf90ba",
  "notes/line-00006-v0.2.0/test_certified44.py": "41e38d7ca8ef7c58fd8ab6eda40dab6faa82824c5525b2deabd81a18473cf31a",
  "notes/line-00006-v0.2.0/test_dominance42.py": "7042fbbb69b2c4527ee9f38fb151b473f1379258ccdd8a886858f4b95f99f718",
  "notes/line-00006-v0.2.0/test_line.py": "c0bac6b4d474a719ad6094a2feaea83b01ccfb531438252d7923f190b743be36",
  "notes/line-00006-v0.2.0/test_local_frames.py": "7977687c29b4b4173c690dac612cfcbd666df46a3729ea3abad04606ac6ccd27",
  "notes/line-00006-v0.2.0/test_reservation.py": "8c41f247f0ec191aee3562f7e87d0e81b536758607303d534f2ad3e6900cbcc3",
  "notes/line-00006/CITATION.cff": "26d0d75d7ff07827c6565da0c3dc01ce1341e2407f2f1f23e4054c0296a649be",
  "notes/line-00006/README.md": "997f2158b9109fa104d4f4ef55323a02f215cdd64da473ca5d075ccf0807d6f8",
  "notes/line-00006/SHA256SUMS": "d05235b24b0ab443f38256093bb2a6f38f643c38aa04b815902772351cf50a51",
  "notes/line-00006/local_frames.py": "8b1e8d0528a1a257ca9caaa6c768bdb32fabcc277c2381e2705b31256ddce771",
  "notes/line-00006/note.md": "a649decd2574f4ccdbe15e6a00a59cb316e9d46f7b96c479b557cf28a0a70c5e",
  "notes/line-00006/reservation.py": "15c2c28f490f242fdc1367556368cf26f1062fc89b3e973df4bc834c4ba084ce",
  "notes/line-00006/results.txt": "c8cfa63b5548abbdb432e5da4be5dddc690a27a76ccc758bf29f16fccf87ec4c",
  "notes/line-00006/test_line.py": "50a8ba1a549eb8977154101ebfa26215a5d436d555dcf8257fba2a496f7db91b",
  "notes/line-00006/test_local_frames.py": "c06b6c3ca477f43634315a8e3ec5a7c62a3655be728951581b4c8b4799c4a668",
  "notes/line-00006/test_reservation.py": "39fbce86a4e6d7703c9f3cb500d9087815b69bbe7ab6cddfae96080f6fd1362d",
  "notes/nystrom-00007/CITATION.cff": "6146a8f09881b9fe7b2ff28744bcc3c47f1d9dfb69ab6879f9b5549e388614f4",
  "notes/nystrom-00007/LICENSE.md": "8d407600bc3675b84e0e5ca298f7825f528b3b295062bbe105ab2e1c89d15cb4",
  "notes/nystrom-00007/README.md": "69baf7c521ddae6c856a4767934107836fb5ac48e17dcb6d1364c9772da98cc7",
  "notes/nystrom-00007/axioms.txt": "a075135520c7736f9f0293d5ac56b5bfc5364e996e95841745ded57b22c76221",
  "notes/nystrom-00007/certificates.md": "a6ed697e632ddd8cc9f84d8392709b9c29c0f7726d27088945825df0b67995fc",
  "notes/nystrom-00007/check.py": "d13aeed82bf6fc83fb5afe2d9f6312e9391d191df02ff509790595058c771519",
  "notes/nystrom-00007/comparison.md": "d5a6237ba15475356177fab27438088fb3d821ab6a1bf1396684c2f72acf6b53",
  "notes/nystrom-00007/edition.md": "3105a9c212df51d44e1df0b7edfd9ca394cc3f409af9052332e879db47794b6d",
  "notes/nystrom-00007/equality.md": "a351b82988301cc31fbb1d65ea64c3b8693b927acc36c749e7b38a4a39db1ee9",
  "notes/nystrom-00007/formal.md": "58f7cb06fad933dc7929c5920ef20148f0b4cbe544dda00145b7057da79ede12",
  "notes/nystrom-00007/lean/Aporilume.lean": "e7bc266cc88d21b95aa6eb0c03cfa1fea17d8b05e355f18ad3357eb6fd4438b0",
  "notes/nystrom-00007/lean/Aporilume/Anisotropic.lean": "249965cbee5d5077e51426bbe70f433af1a611ca4dda7b4574fa9dfe3a4cbb9e",
  "notes/nystrom-00007/lean/Aporilume/Bridge.lean": "a374908f818bbca63693a56c0e4c3623bcfe44ed98a475e24cfed80ba7bba201",
  "notes/nystrom-00007/lean/Aporilume/Inertia.lean": "5f2ef990b845eec300ed5db108fef736a80caa8dc1463b9df8aa5ca7396b2697",
  "notes/nystrom-00007/lean/Aporilume/Interior.lean": "276c6235ba88f518cb2f6d86f401f4d7b92bf9d565908245cf3cfaebd42a7572",
  "notes/nystrom-00007/lean/Aporilume/Polar.lean": "e26916e222f5e2ef0d484d24cf7f01df77a49be6a463aee8173ff27c7ade3177",
  "notes/nystrom-00007/lean/Aporilume/Trace.lean": "a83e1ade04cfc13106653c055d645a05dc1b7d77b2957f5e1f9569ec66c52123",
  "notes/nystrom-00007/lean/lake-manifest.json": "3fcd901d4105f9b9bf06e328623a232f142768404bc1530dc884b93dda1ce30e",
  "notes/nystrom-00007/lean/lakefile.toml": "2333b978905a05749f7a1fd6bcc04b7e159610e726fe1cf257ed382463aa1e11",
  "notes/nystrom-00007/lean/lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
  "notes/nystrom-00007/note.md": "27cd5866b6fd56aa44fdf76d610e43906dacf46dd3095da63ade46d182311658",
  "notes/nystrom-00007/polarization.md": "7331008eeeba8a45d7f41d38473e3063d8dafbf1019b95c70cfcfcefbb884ebd",
  "notes/nystrom-00007/reproduction.md": "1d7a24c63562910ae2416c173697fe8bbfcf2c83d662c0af7cf0562a862034b9",
  "notes/nystrom-00007/results.txt": "4325924df87fd1afdd39b8fdb7666cdf9fc1d027ff61d5e81d59414db6bf624b",
  "notes/nystrom-00007/test_check.py": "635a2c3c936b9b272c629b8a47f826f52135a26c213af252efa8180951fdb81b",
  "notes/prophet-00003/CITATION.cff": "2f9d02bd208ec4def59e0b051ddccd947f777341c7ae968c6262085c5dc64a33",
  "notes/prophet-00003/README.md": "037d02bfb53e7bab8cc6beae1aebf3d9e6253d098d6196a65587b03d76fb7ee2",
  "notes/prophet-00003/SHA256SUMS": "ac04aa1abbaf748c9917a58765b36f94bfd04bc7fc4066a85f7d318e210b6902",
  "notes/prophet-00003/note.md": "9c0604cee7d44322afac575ab96e9a2fd64f6701456be700b6e248f0f26f5988",
  "notes/prophet-00003/results.txt": "c8716fc18b1b8e8d81e578313c1c37667397e4098a0943ac70b94b142a0b0a7c",
  "notes/prophet-00003/test_prophet.py": "b2ac1d50126d7aa1e5c5576428f3594c32571c88935811ca1f7b864ce189821e",
  "notes/semilinear-00005/CITATION.cff": "6ccb10dee0c9bdb55370e465cff2c07c37d4581b84e4d680564604d6187b9c21",
  "notes/semilinear-00005/README.md": "de3c1acf4dc3761635710e8b105088f23652d64074a1453560e61e6d9c3d9c5c",
  "notes/semilinear-00005/SHA256SUMS": "47b21f30d277ce29371633030cdf9e49e3f23b11b3b757d5be1493be4fed1753",
  "notes/semilinear-00005/note.md": "278059b8090cb6f7831cfdae1518ab0394643bb0972c2fc36ecb2a9b7f04617a",
  "notes/semilinear-00005/results.txt": "b0bffeb498e7bae77727ad4b6e225c88695e7ed3d9de7396f8f5cfb309f46614",
  "notes/semilinear-00005/test_semilinear_gap.py": "28044e9863fd96fcb7e886c6c2af093b29f21a7255bb6437be8600a887ebe1ff",
  "notes/seqpav-00013-v0.1.1/CITATION.cff": "4eb03e152518f0a2e432e6cae5dde34114c3389af532d93089db4933fe22f32c",
  "notes/seqpav-00013-v0.1.1/FONT_INPUTS.txt": "90319d1fa1dadc9eb084acf1626282fe6256b19abd39ac918b3e6277a2e27ba0",
  "notes/seqpav-00013-v0.1.1/LICENSE.md": "5ed38f4b17474cf933bf17031eb5ac8c438feaa22223769ac61b267689711538",
  "notes/seqpav-00013-v0.1.1/README.md": "963258f08cd51c57e9c51e142775e2932e4f5213cddb5c13b5cdfb34d79ee4e3",
  "notes/seqpav-00013-v0.1.1/THIRD_PARTY_NOTICES.md": "31bee166a40c844c8167c63e9ca80ab1eeadb5dcf47e859534ac248f36852df8",
  "notes/seqpav-00013-v0.1.1/audit50.py": "9ca6a66e99c4c4e733a9529395e72d59ca69abbeae530bde2b7e491e50be0d2d",
  "notes/seqpav-00013-v0.1.1/lean/Aporilume.lean": "bc76f5374152d868e06703fe043e5a95adeb5522ae764cd6af8b05281bfab4c6",
  "notes/seqpav-00013-v0.1.1/lean/Aporilume/SeqPAV.lean": "61d0e0f42880443fac2691f29ed5552dc8343fd885e7e2614570f5f8a05f1966",
  "notes/seqpav-00013-v0.1.1/lean/Aporilume/SeqPAV/Bound.lean": "5befc3dae3ce8b0499a5169d927768ffc2a64ae1a842a9d38ca3646535dfe633",
  "notes/seqpav-00013-v0.1.1/lean/Aporilume/SeqPAV/Core.lean": "c01db7f6b15770b2c7bb9d7f6741748702dab59ee53aaab9f23c653560bed9d2",
  "notes/seqpav-00013-v0.1.1/lean/Bridge.lean": "eaf52a69aaba68028cb34de08207a5d8f458a804c1235e41be26c114723576a0",
  "notes/seqpav-00013-v0.1.1/lean/Consumer.lean": "99067536462ebc5ac1eef576d1ae9b87e4e815e47b63b702f0ec1a108753a7d0",
  "notes/seqpav-00013-v0.1.1/lean/Examples.lean": "14ff8473db3c72eea85c3870a68a1b06260c62d04777f24457c99f8a9ebf87f6",
  "notes/seqpav-00013-v0.1.1/lean/Expected.lean": "9cb24a00d85b394025a0b82d7fbb5e83000cc94af5a6203a50bca0ac690787c2",
  "notes/seqpav-00013-v0.1.1/lean/comparison.txt": "25ff42d11401f67561c45cc3fd431967d50987261443ca0567cf342de6dca012",
  "notes/seqpav-00013-v0.1.1/lean/consumer.txt": "ff719d4316fd5ec3908a7f5dd6ab366d084fe9b0a540a60cba4eed4888d951f2",
  "notes/seqpav-00013-v0.1.1/lean/lake-manifest.json": "3fcd901d4105f9b9bf06e328623a232f142768404bc1530dc884b93dda1ce30e",
  "notes/seqpav-00013-v0.1.1/lean/lakefile.toml": "2333b978905a05749f7a1fd6bcc04b7e159610e726fe1cf257ed382463aa1e11",
  "notes/seqpav-00013-v0.1.1/lean/lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
  "notes/seqpav-00013-v0.1.1/note.md": "533877d0f8efc3750a08c2cfb1d1e09130740410fa0ab70f76e71d4fecfb9d9e",
  "notes/seqpav-00013-v0.1.1/notices/fonts-freefont-ttf.txt": "18834b9bd37876d71e37a5aa9b2e2a003bd66c52e1e3cfbbf7456a6d9b2b7a44",
  "notes/seqpav-00013-v0.1.1/notices/fonts-lato.txt": "1e6ccc54aa0b0aa4188cda121174f17cf1c28bac9734749bbe1128bb6dd89a97",
  "notes/seqpav-00013-v0.1.1/notices/fonts-liberation.txt": "f32df582a2aab128c07b2f7e36e7b928dc5f6bd82657b905c04f91459f9e5cf9",
  "notes/seqpav-00013-v0.1.1/results.txt": "a16be09b8193c8cb33ce839984b9ea834213fb1d9adb5bb3bf15d8f1b90502cf",
  "notes/seqpav-00013-v0.2.0/CITATION.cff": "09650b9dd9bc976059f7d719c0f6611c50d7aabfff13f3829d21bdc6a5ceb595",
  "notes/seqpav-00013-v0.2.0/Changes.md": "331ae6da7c5f93634a4935c4bb665ab4ff68fd4705895cad4404591db2d31aaa",
  "notes/seqpav-00013-v0.2.0/FONT_INPUTS.txt": "65e3dc61251eed94d5733cd20f703891c0af170255231d73921df89def5a4f42",
  "notes/seqpav-00013-v0.2.0/LICENSE.md": "1e0d6ea19f36d213ab5b5d3585965156b3b74c6378ffcee184376d3a072ba8b3",
  "notes/seqpav-00013-v0.2.0/README.md": "aac0ea28a138a81f6711b14a9e93cb70460586e5c9dd58bc595825882e300d2a",
  "notes/seqpav-00013-v0.2.0/THIRD_PARTY_NOTICES.md": "361a99b28a0896f2fec4e4f2019380dc0c777cccd5c785680de1fb4687a40c18",
  "notes/seqpav-00013-v0.2.0/audit150.py": "02883187c70c59f6564cbdbcd0769ef42c5f5850a8cfc6089bc5b7083cb13815",
  "notes/seqpav-00013-v0.2.0/audit50.py": "9ca6a66e99c4c4e733a9529395e72d59ca69abbeae530bde2b7e491e50be0d2d",
  "notes/seqpav-00013-v0.2.0/lean/Aporilume.lean": "43b5f3b841b07f6c482fdf0223412b27ebf7ba596366ad9f21e970d2143a7f5e",
  "notes/seqpav-00013-v0.2.0/lean/Aporilume/SeqPAV.lean": "61d0e0f42880443fac2691f29ed5552dc8343fd885e7e2614570f5f8a05f1966",
  "notes/seqpav-00013-v0.2.0/lean/Aporilume/SeqPAV/Bound.lean": "5befc3dae3ce8b0499a5169d927768ffc2a64ae1a842a9d38ca3646535dfe633",
  "notes/seqpav-00013-v0.2.0/lean/Aporilume/SeqPAV/Core.lean": "c01db7f6b15770b2c7bb9d7f6741748702dab59ee53aaab9f23c653560bed9d2",
  "notes/seqpav-00013-v0.2.0/lean/Aporilume/SeqPAV/Two.lean": "fcbbfe9109f18aa582d3bf2cc212eb36cd79bb2e02a409521ff718d1a547e9df",
  "notes/seqpav-00013-v0.2.0/lean/Bridge.lean": "eaf52a69aaba68028cb34de08207a5d8f458a804c1235e41be26c114723576a0",
  "notes/seqpav-00013-v0.2.0/lean/Bridge2.lean": "7ddd551bae16c95c0186d5bb0cbcd11657409811d710ea0ac687e4345c987d37",
  "notes/seqpav-00013-v0.2.0/lean/Consumer.lean": "99067536462ebc5ac1eef576d1ae9b87e4e815e47b63b702f0ec1a108753a7d0",
  "notes/seqpav-00013-v0.2.0/lean/Consumer2.lean": "8cf7ba436781ea6353d62bdd11d94ee7ceadc97db07e36db32518322450c69fa",
  "notes/seqpav-00013-v0.2.0/lean/Examples.lean": "14ff8473db3c72eea85c3870a68a1b06260c62d04777f24457c99f8a9ebf87f6",
  "notes/seqpav-00013-v0.2.0/lean/Expected.lean": "9cb24a00d85b394025a0b82d7fbb5e83000cc94af5a6203a50bca0ac690787c2",
  "notes/seqpav-00013-v0.2.0/lean/Expected2.lean": "f8373c7c3b1b73d4b1a0a54ab477a0ef80c06b6a16ef2596591d7447e90628cc",
  "notes/seqpav-00013-v0.2.0/lean/comparison.txt": "25ff42d11401f67561c45cc3fd431967d50987261443ca0567cf342de6dca012",
  "notes/seqpav-00013-v0.2.0/lean/comparison2.txt": "88679c9e68d8e6b1ac7ecc4b852ad869d3ea1aa30a08cca636f22395994b21be",
  "notes/seqpav-00013-v0.2.0/lean/consumer.txt": "ff719d4316fd5ec3908a7f5dd6ab366d084fe9b0a540a60cba4eed4888d951f2",
  "notes/seqpav-00013-v0.2.0/lean/consumer2.txt": "ea8dfa9b1feffdeb5d5da6c2e7c3a2646bde8a65860c4232d6590e17c534012c",
  "notes/seqpav-00013-v0.2.0/lean/lake-manifest.json": "3fcd901d4105f9b9bf06e328623a232f142768404bc1530dc884b93dda1ce30e",
  "notes/seqpav-00013-v0.2.0/lean/lakefile.toml": "2333b978905a05749f7a1fd6bcc04b7e159610e726fe1cf257ed382463aa1e11",
  "notes/seqpav-00013-v0.2.0/lean/lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
  "notes/seqpav-00013-v0.2.0/note.md": "e83ab8a1055e2305d402f7c0fa90ae96eb48972164a8592693a95dc40f806c94",
  "notes/seqpav-00013-v0.2.0/notices/fonts-freefont-ttf.txt": "18834b9bd37876d71e37a5aa9b2e2a003bd66c52e1e3cfbbf7456a6d9b2b7a44",
  "notes/seqpav-00013-v0.2.0/notices/fonts-lato.txt": "1e6ccc54aa0b0aa4188cda121174f17cf1c28bac9734749bbe1128bb6dd89a97",
  "notes/seqpav-00013-v0.2.0/notices/fonts-liberation.txt": "f32df582a2aab128c07b2f7e36e7b928dc5f6bd82657b905c04f91459f9e5cf9",
  "notes/seqpav-00013-v0.2.0/profile150.json": "0181de0d8815846116e8960e3f378a354d099e62720bb3c5c212a1a2b6ebb054",
  "notes/seqpav-00013-v0.2.0/results.txt": "a16be09b8193c8cb33ce839984b9ea834213fb1d9adb5bb3bf15d8f1b90502cf",
  "notes/seqpav-00013-v0.2.0/results150.txt": "0e742b9a3abcabde2d6ce1d910c473ec4783718749d6089d21482dc6b0527e89",
  "notes/seqpav-00013/CITATION.cff": "875093a6454d01f504c06c7f49fd9f2c39aae7d90872fcfd0b321372e78573d5",
  "notes/seqpav-00013/FONT_INPUTS.txt": "c16929f776645a819518d1184a6f007a1fd79c867df5f5f50ba4e5265fed7e55",
  "notes/seqpav-00013/LICENSE.md": "d627bf0bcf861bfc32e5bd37f12a96cbad1d632a89d8c28a529fcbab179b8f33",
  "notes/seqpav-00013/README.md": "7a2063258520208e937f37a99085c3ed895324ef118a2722adebd26850050dc9",
  "notes/seqpav-00013/THIRD_PARTY_NOTICES.md": "30fae845ab65ac6df6b6509c4918e0c2012e4e829e5797e5da30da4ce8746831",
  "notes/seqpav-00013/audit50.py": "9ca6a66e99c4c4e733a9529395e72d59ca69abbeae530bde2b7e491e50be0d2d",
  "notes/seqpav-00013/lean/Aporilume.lean": "bc76f5374152d868e06703fe043e5a95adeb5522ae764cd6af8b05281bfab4c6",
  "notes/seqpav-00013/lean/Aporilume/SeqPAV.lean": "61d0e0f42880443fac2691f29ed5552dc8343fd885e7e2614570f5f8a05f1966",
  "notes/seqpav-00013/lean/Aporilume/SeqPAV/Bound.lean": "5befc3dae3ce8b0499a5169d927768ffc2a64ae1a842a9d38ca3646535dfe633",
  "notes/seqpav-00013/lean/Aporilume/SeqPAV/Core.lean": "c01db7f6b15770b2c7bb9d7f6741748702dab59ee53aaab9f23c653560bed9d2",
  "notes/seqpav-00013/lean/Bridge.lean": "eaf52a69aaba68028cb34de08207a5d8f458a804c1235e41be26c114723576a0",
  "notes/seqpav-00013/lean/Consumer.lean": "99067536462ebc5ac1eef576d1ae9b87e4e815e47b63b702f0ec1a108753a7d0",
  "notes/seqpav-00013/lean/Examples.lean": "14ff8473db3c72eea85c3870a68a1b06260c62d04777f24457c99f8a9ebf87f6",
  "notes/seqpav-00013/lean/Expected.lean": "9cb24a00d85b394025a0b82d7fbb5e83000cc94af5a6203a50bca0ac690787c2",
  "notes/seqpav-00013/lean/comparison.txt": "25ff42d11401f67561c45cc3fd431967d50987261443ca0567cf342de6dca012",
  "notes/seqpav-00013/lean/consumer.txt": "ff719d4316fd5ec3908a7f5dd6ab366d084fe9b0a540a60cba4eed4888d951f2",
  "notes/seqpav-00013/lean/lake-manifest.json": "3fcd901d4105f9b9bf06e328623a232f142768404bc1530dc884b93dda1ce30e",
  "notes/seqpav-00013/lean/lakefile.toml": "2333b978905a05749f7a1fd6bcc04b7e159610e726fe1cf257ed382463aa1e11",
  "notes/seqpav-00013/lean/lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
  "notes/seqpav-00013/note.md": "1c904b98d4112011ad54331307ebe59cce18927488d7b9127077b542dbe29eea",
  "notes/seqpav-00013/notices/fonts-freefont-ttf.txt": "18834b9bd37876d71e37a5aa9b2e2a003bd66c52e1e3cfbbf7456a6d9b2b7a44",
  "notes/seqpav-00013/notices/fonts-lato.txt": "1e6ccc54aa0b0aa4188cda121174f17cf1c28bac9734749bbe1128bb6dd89a97",
  "notes/seqpav-00013/notices/fonts-liberation.txt": "f32df582a2aab128c07b2f7e36e7b928dc5f6bd82657b905c04f91459f9e5cf9",
  "notes/seqpav-00013/results.txt": "a16be09b8193c8cb33ce839984b9ea834213fb1d9adb5bb3bf15d8f1b90502cf",
  "notes/weak-contrast-00008/CITATION.cff": "63a55826aa798c514b6600335311d3102b242fabb4706693123d87aa748fc0bb",
  "notes/weak-contrast-00008/LICENSE.md": "8a7210541034f91635177e21cd2870729c88f33e2716bc5eed43ab72f3132017",
  "notes/weak-contrast-00008/README.md": "7f05e75c69dcbafce408758a7b13b5a9c691cc181095a8beac3ca8179bc2e84c",
  "notes/weak-contrast-00008/expected.txt": "96f71624ce73512bc873502e692c5f5ff85e5820adac29a6e3b95775d4189137",
  "notes/weak-contrast-00008/mathematics/lean/Aporilume/Cubic.lean": "263e0beaec2283f074b65a994977d9f59abfaae6e5608ff6670b6caf06f458d1",
  "notes/weak-contrast-00008/mathematics/lean/Aporilume/Interior.lean": "276c6235ba88f518cb2f6d86f401f4d7b92bf9d565908245cf3cfaebd42a7572",
  "notes/weak-contrast-00008/mathematics/lean/Aporilume/Ray.lean": "dcdce7913628a7abdcf8ccc2cd00802baa0101489e4f1c853865fbe560b01f98",
  "notes/weak-contrast-00008/mathematics/lean/lake-manifest.json": "3fcd901d4105f9b9bf06e328623a232f142768404bc1530dc884b93dda1ce30e",
  "notes/weak-contrast-00008/mathematics/lean/lakefile.toml": "2333b978905a05749f7a1fd6bcc04b7e159610e726fe1cf257ed382463aa1e11",
  "notes/weak-contrast-00008/mathematics/lean/lean-toolchain": "32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e",
  "notes/weak-contrast-00008/note.md": "e356b25ef3cb2a7e42203da08f3076ce562eaa419078dfd9df10ab41f0e07ca6",
  "notes/weak-contrast-00008/simulations/cubic.py": "0744d3d9da2aeeb916ec67f072d32ceabf626b952351edc8999204f1e1abaae9",
  "notes/weak-contrast-00008/simulations/ray.py": "b760b583e385e3248b4d0631f9280e647b11956ece53a2cb830e9ac05fb9a48a",
  "notes/weak-contrast-00008/simulations/schur.py": "398422527a0d87b74ef14f4608cb7a71e717d70768b51d3907d2dd9c916c2646",
  "notes/weak-contrast-00008/tests/test_cubic.py": "edc8c4df67f027487051165fd708dfeec1c3b0f5b23a593a0deb94dddb0b37b0",
  "notes/weak-contrast-00008/tests/test_ray.py": "6ee8401d038b54251c1ed14cd310fa54dbd890ebc267248517d6275ba2ff397d",
  "notes/window-00004/CITATION.cff": "8cc0aa31cd92595dfb8963b9b3ed2b0405cc74fe40b3b43c2b3c5d85b25a65e5",
  "notes/window-00004/README.md": "f4e452999a1f2ccdc50089d8392964f0aa734012c93a59ea84da7c59951aeff8",
  "notes/window-00004/SHA256SUMS": "4d1bc590a3c13e19481b08548de421d596bc9e856a464150905f6737201d4126",
  "notes/window-00004/note.md": "19fee7594036f8eee75be88a18bde857606dacb4fcb43405291aa4cfc61f7bac",
  "notes/window-00004/results.txt": "fd528e77ef0497c90809a870707bdb9dfb993d8889ccf2ee1aaa9432ac1035e5",
  "notes/window-00004/test_window_coverage.py": "47e9dce11c0647c7d7c5852437bb5ca403b43088e3e9e4fb695e1fd525a7674d"
};
verifyTree(frozenFiles,tracked,fs,execFileSync);
const out={...Object.fromEntries(Object.entries(files).map(([p,c])=>[p,Buffer.from(c,'utf8')])),...Object.fromEntries(Object.entries(copies).map(([p,s])=>[p,fs.readFileSync(s)]))};
const stale=paths.filter(p=>(p.startsWith('docs/api/v1/')||p.startsWith('docs/markdown/'))&&!Object.hasOwn(out,p));
const diff=Object.keys(out).filter(p=>!fs.existsSync(p)||!fs.readFileSync(p).equals(out[p]));
if(stale.length)throw Error('Unexpected generated files; review rather than silently delete: '+stale.join(', '));
if(mode==='--check'&&diff.length)throw Error('Stale discovery layer: '+diff.join(', ')+'; run --write before publication');
if(process.argv.includes('--verify-release-pdfs'))console.log('Verified public PDF and ZIP digests: '+await verifyAssets(status));
if(mode==='--write')for(const p of diff){fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,out[p]);}
const candidates=[...new Set([...tracked,...Object.keys(out)])].filter(p=>p!=='SHA256SUMS').sort();
const manifest=candidates.map(p=>{if(!fs.existsSync(p)||fs.lstatSync(p).isSymbolicLink()||!fs.statSync(p).isFile())throw Error('Missing or unsafe tracked file: '+p);return hash(fs.readFileSync(p))+'  '+p+'\n';}).join('');
if(mode==='--write')fs.writeFileSync('SHA256SUMS',manifest);
else if(fs.readFileSync('SHA256SUMS','utf8')!==manifest)throw Error('Stale root SHA256SUMS; stage intended publication files, run --write and --check');
console.log('Discovery '+mode+' passed: '+Object.keys(out).length+' generated files; '+JSON.parse(files['docs/api/v1/manifest.json']).archived_edition_count+' archived editions.');
}
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url))await main();
