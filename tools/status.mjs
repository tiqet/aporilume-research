// Archive status is editorial metadata, not a review, grant, or access control.
import {createHash} from 'node:crypto';

const GH = 'https://github.com/tiqet/aporilume-research/releases/';
const HOME = 'https://aporilume.com/';
const key = r => `${r.id}/${r.version}`;
const tag = r => ({'00001/v0.1.0':'v0.1.0','00002/v0.1.0':'note-002-v0.1.0'})[key(r)] ?? `note-${r.id}-${r.version}`;
const zipName = r => `aporilume-${r.id}-${r.version}.zip`;
const pdfName = r => r.reader.slice(0,-5)+'.pdf';
const asset = (r,name) => `${GH}download/${tag(r)}/${name}`;
const requireThat = (ok,reason) => {if (!ok) throw Error(reason);};
const strings = ['id','version','status','alias','reader','html','source','pdf','zip'];
const sizes = ['pdfBytes','zipBytes'];
const fields = [...strings,...sizes];

// Note-level curation only. New IDs require an explicit editorial decision.
const visibility = Object.freeze({
  '00002':'historical', '00003':'historical', '00004':'historical', '00005':'active',
  '00006':'historical', '00007':'historical', '00008':'historical', '00009':'historical',
  '00011':'active', '00013':'active', '00014':'active'
});

// An explicit exception for this single-edition archive, not a generic access switch.
const retiredKey='00001/v0.1.0';
const liveReader='98ec2fd087358d51168f1d1f1ac9c0b4995a6591ac5fead4ffff01d801506ff1';
const liveAlias='6a9b4a968c9dff275f6c0e7d003daeb2392d26117fe68469672456e8151faa8f';
const noticeHash='2531098d1191921a3dfa86fa39ee42ade6f9f4a96385746ca2265338facb5d9e';
const withdrawal={
  date:'2026-12-20',
  reason:'Unresolved normalization and proof transfer for the general terminal operator; practical effectiveness and originality not established.',
  notice_url:HOME+'withdrawal-00001.html',
  original_reader_url:'https://github.com/tiqet/aporilume-research/blob/f110c12765f8cb12e17dbaa46402e61e5c942a52/docs/amg-001-v0.1.0.html'
};

export function registry(bytes,pin) {
  requireThat(createHash('sha256').update(bytes).digest('hex')===pin,'Registry digest mismatch');
  const text=bytes.toString(), rows=JSON.parse(text);
  requireThat(Array.isArray(rows) && rows.length && JSON.stringify(rows,null,2)+'\n'===text,'Noncanonical registry');
  const map=new Map(), current=new Map(), aliases=new Map(), owners=new Map();
  const readers=new Set(), zips=new Set();
  for (const r of rows) {
    if (r.status==='restricted') throw Error('Stop: manual access decision required for '+key(r));
    requireThat(Object.keys(r).length===fields.length && strings.every(k=>typeof r[k]==='string') &&
      sizes.every(k=>Number.isSafeInteger(r[k]) && r[k]>0),'Invalid registry fields');
    requireThat(/^\d{5,}$/.test(r.id) && /^v\d+\.\d+\.\d+$/.test(r.version) &&
      ['current','historical','superseded','withdrawn'].includes(r.status),'Invalid status row');
    requireThat(['html','source','pdf','zip'].every(k=>/^[a-f0-9]{64}$/.test(r[k])),'Invalid artifact digest');
    requireThat(r.status!=='withdrawn' || key(r)===retiredKey,'Undeclared withdrawal');
    requireThat(!map.has(key(r)) && !readers.has(r.reader) && !zips.has(r.zip),'Duplicate edition or asset');
    const legacy = {'00001':'001','00002':'002'}[r.id] ?? r.id;
    const suffix = r.version==='v0.1.0' ? legacy : r.id;
    requireThat(/^[a-z0-9-]+\.html$/.test(r.alias) && r.alias.endsWith(`-${legacy}.html`) &&
      /^[a-z0-9-]+-v\d+\.\d+\.\d+\.html$/.test(r.reader) && r.reader.endsWith(`-${suffix}-${r.version}.html`),'Bad edition path');
    requireThat((aliases.get(r.id)??r.alias)===r.alias && (owners.get(r.alias)??r.id)===r.id,'Alias collision');
    aliases.set(r.id,r.alias); owners.set(r.alias,r.id);
    readers.add(r.reader); zips.add(r.zip); map.set(key(r),r);
    current.set(r.id,(current.get(r.id)??0)+Number(r.status==='current'));
  }
  for (const [id,count] of current) {
    if(id==='00001' && map.get(retiredKey)?.status==='withdrawn') {
      requireThat(rows.filter(r=>r.id===id).length===1,'Conflicting withdrawal');
    } else requireThat(count===1,'Expected one current edition for '+id);
  }
  return map;
}

export function preserve(before,after) {
  for (const [k,r] of before) {
    requireThat(after.has(k) && fields.every(f=>f==='status' || after.get(k)[f]===r[f]),'Changed immutable record '+k);
  }
  for (const [k,r] of after) {
    if (!before.has(k)) requireThat(r.status==='current','New edition must be current at introduction');
  }
}

// Match the complete index to the bytes being checked, including paths outside docs/.
export function verifyTree(frozen,tracked,fs,execFileSync) {
  const dirs=new Set(Object.keys(frozen).filter(p=>p.startsWith('notes/')).map(p=>p.split('/')[1]));
  const entries=execFileSync('git',['ls-files','--stage','-z'],{encoding:'utf8'}).split('\0').filter(Boolean);
  requireThat(entries.length===tracked.length,'Inconsistent index');
  for (const p of Object.keys(frozen)) requireThat(tracked.includes(p),'Missing historical file '+p);
  for (const [i,p] of tracked.entries()) {
    const entry=/^(100644|100755) ([0-9a-f]{40}|[0-9a-f]{64}) 0\t(.+)$/.exec(entries[i]);
    requireThat(entry && entry[3]===p && fs.lstatSync(p).isFile(),'Unsafe index entry '+p);
    const data=fs.readFileSync(p);
    if (Object.hasOwn(frozen,p)) {
      requireThat(entry[1]==='100644' && createHash('sha256').update(data).digest('hex')===frozen[p],
        'Changed historical file '+p);
    } else {
      const binary=/\.(pdf|zip)$/i.test(p) || data.subarray(0,5).toString('latin1').startsWith('%PDF-') ||
        ['504b0304','504b0506','504b0708'].includes(data.subarray(0,4).toString('hex'));
      requireThat(!binary,'New tracked binary '+p);
      requireThat(!p.startsWith('notes/') || !dirs.has(p.split('/')[1]),'Historical directory extended '+p);
    }
    const oid=createHash(entry[2].length===40?'sha1':'sha256').update(`blob ${data.length}\0`).update(data).digest('hex');
    requireThat(oid===entry[2],'Stage intended bytes first: '+p);
  }
}

export function historyLink(id) {
  return `<a href="editions.html#note-${id}">Edition status</a>`;
}

export const notice='Reader labels are snapshots. Check edition status for the current version.';
const anchors = s => [...s.matchAll(/\sid="([^"]+)"/g)].map(m=>m[1]);

export function newReader(id) {
  return `<p class="edition-snapshot">${notice} ${historyLink(id)}</p>`;
}

function actions(s,targets) {
  const links=[...s.matchAll(/<a\b[^>]*href="([^"]+)"[^>]*>(Read online|Download PDF|Download ZIP)<\/a>/g)];
  return links.length===3 && ['Read online','Download PDF','Download ZIP'].every((name,i)=>
    links.some(([,url,label])=>label===name && url===targets[i]));
}

// Called after extracting every immutable edition and before grouping or generating any bytes.
export function applyStatus(map,inputs,paths,digests,editions,pdfs,previous) {
  preserve(previous,map);
  const seen=new Set(), groups=new Map(), sources=new Set();
  const readerNames=new Set([...map.values()].map(r=>r.reader));
  for (const [i,e] of editions.entries()) {
    const r=map.get(key(e)), p=pdfs[i];
    requireThat(r && !seen.has(key(e)),'Missing or duplicate registry entry '+key(e));
    seen.add(key(e));
    const src=e.source_url?.match(/\/blob\/[a-f0-9]{40}\/(notes\/[^/]+)\/note\.md$/)?.[1];
    requireThat(src && !sources.has(src),'Missing or shared edition directory');
    sources.add(src);
    const withdrawn=r.status==='withdrawn';
    requireThat(e.html_url===HOME+r.reader && digests['docs/'+r.reader]===(withdrawn?liveReader:r.html) &&
      e.markdown_sha256===r.source && p.sha256===r.pdf && p.tag===tag(r) &&
      e.zip_url===asset(r,zipName(r)),'Stale edition or asset '+key(e));
    requireThat(!/location\.replace\(|http-equiv=["']?refresh/i.test(inputs['docs/'+r.reader]),'Version redirect');
    if(withdrawn) {
      const page='docs/withdrawal-00001.html';
      requireThat(previous.has(key(r)) && key(r)===retiredKey && e.edition_status==='withdrawn' &&
        e.review_status==='Withdrawn' && p.releaseOnly===false,'Conflicting withdrawal status');
      requireThat(paths.includes(page) && inputs[page] && digests[page]===noticeHash &&
        inputs[page].includes(`rel="canonical" href="${withdrawal.notice_url}"`),'Missing or stale withdrawal notice');
      requireThat(digests['docs/'+r.alias]===liveAlias && [r.reader,r.alias].every(name=>
        inputs['docs/'+name]?.includes('withdrawal-00001.html')),'Stale withdrawal links');
      e.review_status='Unreviewed research note';
      e.withdrawal={...withdrawal,original_reader_sha256:r.html,live_reader_sha256:liveReader};
      e.pdf_sha256=r.pdf; e.zip_sha256=r.zip;
    } else requireThat(!['withdrawn','restricted'].includes(e.edition_status) && e.review_status!=='Withdrawn','Unsafe snapshot state');
    if (!previous.has(key(e))) {
      requireThat(p.releaseOnly===true,'New PDF must be release-only '+key(e));
      requireThat(e.edition_status==='current' && inputs['docs/'+r.reader].includes(newReader(e.id)), 'Missing publication snapshot notice');
    }
    e.edition_status=r.status; p.state=r.status;
    if (!groups.has(r.id)) groups.set(r.id,[]);
    groups.get(r.id).push(r);
  }
  requireThat(seen.size===map.size,'Stale registry rows');
  for (const file of paths) {
    if (/^docs\/[^/]+-v\d+\.\d+\.\d+\.html$/.test(file))
      requireThat(readerNames.has(file.slice(5)),'Unregistered versioned reader');
  }
  for (const [id,versions] of groups) {
    if(versions.every(v=>v.status==='withdrawn')) continue; // Pinned archival pages, no latest alias.
    const r=versions.find(v=>v.status==='current');
    const alias=inputs['docs/'+r.alias], reader=inputs['docs/'+r.reader];
    const pdf=editions.find(e=>key(e)===key(r)).pdf_url.replace(HOME,'');
    const targets=[r.reader,pdf,asset(r,zipName(r))];
    requireThat(alias?.includes(`rel="canonical" href="${HOME+r.reader}"`) &&
      alias.includes(`location.replace('${r.reader}'+location.hash)`) && alias.match(/Latest edition · (v[\d.]+)/)?.[1]===r.version &&
      alias.includes(historyLink(id)) && alias.includes('noindex') && actions(alias,targets) &&
      alias.includes(`<a href="${r.reader}#scientific-feedback">Scientific feedback</a>`) &&
      alias.match(/>Scientific feedback<\/a>/g)?.length===1, 'Stale alias '+id);
    const ids=new Set(anchors(reader));
    requireThat(ids.has('scientific-feedback'),'Missing feedback target '+id);
    requireThat(ids.size===anchors(reader).length && new Set(anchors(alias)).size===anchors(alias).length,'Duplicate fragment '+id);
    for (const v of versions) {
      for (const anchor of anchors(inputs['docs/'+v.reader])) {
        requireThat(ids.has(anchor) && alias.includes(`id="${anchor}" href="${r.reader}#${anchor}"`),'Lost fragment '+id+'#'+anchor);
      }
    }
    const selected=editions.find(e=>key(e)===key(r));
    const topic=`docs/discipline-${selected.topic.toLowerCase().replaceAll(' ','-')}.html`;
    requireThat(Object.hasOwn(visibility,id),'Missing editorial decision '+id);
    if(visibility[id]==='historical') {
      const link=`<a id="note-${id}" href="editions.html#note-${id}">${id}</a>`;
      for(const file of ['docs/index.html',topic]) {
        const s=inputs[file];
        requireThat(s?.includes(link) && anchors(s).filter(a=>a==='note-'+id).length===1 &&
          (id!=='00002' || (s.includes(`<span id="note-002">${link}</span>`) &&
            anchors(s).filter(a=>a==='note-002').length===1)), 'Missing historical route '+id+' in '+file);
      }
      continue;
    }
    const catalogs=[];
    for (const [file,s] of Object.entries(inputs)) {
      if (!/^docs\/(?:index|discipline-[a-z-]+)\.html$/.test(file)) continue;
      for (const [row] of s.matchAll(new RegExp(`<tr [^>]*data-id="${id}"[^>]*>[\\s\\S]*?</tr>`,'g'))) {
        const count=versions.length;
        requireThat(row.includes(`id="note-${id}"`) && row.includes(historyLink(id)) && s.includes(notice) &&
          row.includes(`<td>${r.version}<small>${count} edition${count===1?'':'s'}</small>`) &&
          row.includes(`<th scope="row"><a href="${r.reader}">`) &&
          row.match(/<th scope="row">/g)?.length===1 && actions(row,targets), 'Stale visible catalog '+id);
        if (['00001','00002'].includes(id)) requireThat(row.includes(`id="note-${id.slice(2)}"`),'Lost legacy anchor');
        catalogs.push(file);
      }
    }
    requireThat(catalogs.length===2 && catalogs.includes(topic) && catalogs.includes('docs/index.html'),'Missing or duplicate catalog row '+id);
    requireThat(catalogs.every(file=>inputs[file].includes('Provisional candidate · Unreviewed · Under review')),'Missing provisional label '+id);
  }
  return visibility;
}

export function statusPage(editions,esc) {
  const sections=[];
  for (const id of [...new Set(editions.map(e=>e.id))].sort()) {
    const rows=editions.filter(e=>e.id===id).sort((a,b)=>a.edition_status===b.edition_status?0:a.edition_status==='current'?-1:b.edition_status==='current'?1:0);
    if(rows[0].withdrawal){
      const e=rows[0], w=e.withdrawal;
      sections.push(`<section id="note-${id}"><h2>WITHDRAWN · Research Note ${id}</h2>`+
        `<p>${esc(e.title)} · ${e.version} · originally ${e.date_published}</p>`+
        `<p>Withdrawn ${w.date}. ${esc(w.reason)} <a href="${w.notice_url}">Withdrawal notice and historical links</a></p></section>`);
      continue;
    }
    const label=visibility[id]==='active'?'Provisional candidate · Unreviewed · Under review':'Historical record';
    sections.push(`<section id="note-${id}"><h2>Research Note ${id}</h2><p>${label} · <a href="api/v1/notes/${id}.json">Metadata</a></p><ul>`+
      rows.map(e=>`<li><strong>${e.edition_status}</strong> · <a href="${esc(e.html_url)}">${esc(e.title)} · ${e.version}</a> · ${e.date_published} · <a href="${esc(e.release_url)}">Release</a></li>`).join('')+'</ul></section>');
  }
  return `<p>${notice} Current means the selected edition, not active promotion or peer review. Historical presentation is not a withdrawal or a judgment of correctness. Cite APORILUME, the title, note ID, version, date and linked edition.</p>`+sections.join('\n');
}

export async function verifyAssets(map,request=fetch,token=process.env.GH_TOKEN||process.env.GITHUB_TOKEN) {
  const headers={Accept:'application/vnd.github+json'};
  if(token) headers.Authorization='Bearer '+token;
  const expected=new Map(), found=new Set();
  for (const r of map.values()) {
    expected.set(asset(r,pdfName(r)),[tag(r),pdfName(r),r.pdf,r.pdfBytes]);
    expected.set(asset(r,zipName(r)),[tag(r),zipName(r),r.zip,r.zipBytes]);
  }
  for(let page=1; ;page++) {
    let response, releases;
    try {
      response=await request('https://api.github.com/repos/tiqet/aporilume-research/releases?per_page=100&page='+page,
        {headers,redirect:'error',signal:AbortSignal.timeout(30000)});
    } catch {
      throw Error('Release inventory request failed');
    }
    if(!response.ok) {
      const details=['Cannot verify release inventory: HTTP '+response.status];
      for(const field of ['x-ratelimit-limit','x-ratelimit-used','x-ratelimit-remaining','x-ratelimit-reset','retry-after']) {
        const value=response.headers?.get(field);
        if(/^\d{1,12}$/.test(value)) details.push(`${field}=${value}`);
      }
      throw Error(details.join(' '));
    }
    try {
      releases=await response.json();
    } catch {
      throw Error('Invalid release inventory');
    }
    requireThat(Array.isArray(releases),'Invalid release inventory');
    for(const release of releases) for(const a of release.assets??[]) {
      const url=a.browser_download_url, record=expected.get(url);
      if(!record) continue;
      const [tagName,name,digest,size]=record;
      requireThat(!found.has(url) && release.draft===false && release.prerelease===false && release.tag_name===tagName &&
        a.name===name && a.state==='uploaded' && a.size===size && a.digest==='sha256:'+digest,
        'Duplicate or invalid release asset '+url);
      found.add(url);
    }
    if(releases.length<100) break;
  }
  requireThat(found.size===expected.size,'Missing public release assets');
  return found.size;
}
