// Keep the static table and links usable if another page cannot be loaded.
async function enhance() {
  const table = document.querySelector('table[data-pages]');
  const body = table.tBodies[0];
  const pages = table.dataset.pages.split(',');
  const size = Number(table.dataset.size);
  let page = Number(table.dataset.index);
  const batches = await Promise.all(pages.map(async (url, i) => {
    if (i === page) return [...body.rows];
    const response = await fetch(url);
    if (!response.ok) throw Error('Page unavailable');
    const doc = new DOMParser().parseFromString(await response.text(), 'text/html');
    return [...doc.querySelector('table[data-pages]').tBodies[0].rows];
  }));
  const rows = batches.flat();
  const find = id => document.getElementById(id);
  const topic = find('topic'), query = find('query');
  const headers = [...table.querySelectorAll('th[data-key]')];
  const collator = new Intl.Collator('en', {numeric: true, sensitivity: 'base'});
  let key = 'date', direction = -1;
  const pager = document.querySelector('.pager');
  function button(label, fn) {
    const control = document.createElement('button');
    control.type = 'button';
    control.textContent = label;
    control.addEventListener('click', fn);
    return control;
  }
  function draw() {
    const term = query?.value.trim().toLowerCase() || '';
    const exact = /^\d{1,5}$/.test(term) ? term.padStart(5, '0') : null;
    const hits = rows.filter(({dataset: row}) => {
      if (topic?.value && topic.value !== row.topic) return false;
      if (exact) return row.id === exact;
      return term.split(/\s+/).every(word => `${row.topic} ${row.title} ${row.id}`.toLowerCase().includes(word));
    });
    hits.sort(({dataset: a}, {dataset: b}) =>
      direction * collator.compare(a[key], b[key]) || collator.compare(b.id, a.id));
    const count = Math.ceil(hits.length / size);
    const order = direction === 1 ? 'ascending' : 'descending';
    headers.forEach(h => {
      if (h.dataset.key === key) h.setAttribute('aria-sort', order);
      else h.removeAttribute('aria-sort');
    });
    find('sort').value = key;
    find('direction').textContent = direction === 1 ? 'Ascending' : 'Descending';
    body.replaceChildren(...hits.slice(page * size, (page + 1) * size));
    find('result').textContent = `${hits.length} ${hits.length === 1 ? 'note' : 'notes'}` +
      (count > 1 ? ` · Page ${page + 1} of ${count}` : '');
    find('empty').hidden = hits.length !== 0;
    pager.replaceChildren();
    for (const [label, target] of [['Previous', page - 1], ['Next', page + 1]]) {
      if (target >= 0 && target < count) pager.append(button(label, () => {
        page = target;
        draw();
        find('result').focus();
      }));
    }
  }
  function refresh() { page = 0; draw(); }
  function sort(field) {
    direction = field === key ? -direction : (field === 'date' ? -1 : 1);
    key = field;
    refresh();
  }
  for (const h of headers) {
    h.dataset.label = h.textContent;
    h.replaceChildren(button(h.textContent, () => sort(h.dataset.key)));
  }
  find('sort').onchange = e => sort(e.target.value);
  find('direction').onclick = () => sort(key);
  find('mobile-sort').hidden = false;
  find('result').tabIndex = -1;
  if (query) {
    query.oninput = topic.onchange = refresh;
    find('reset').onclick = () => {
      query.value = topic.value = '';
      key = 'date'; direction = -1;
      refresh(); query.focus();
    };
    find('filters').hidden = false;
    document.querySelector('.subjects').hidden = true;
  }
  function reveal() {
    const index = rows.findIndex(row => row.id === location.hash.slice(1) ||
      [...row.querySelectorAll('[id]')].some(item => item.id === location.hash.slice(1)));
    if (index < 0) return;
    if (query) query.value = topic.value = '';
    key = 'date'; direction = -1;
    page = Math.floor(index / size);
    draw(); rows[index].scrollIntoView();
  }
  draw();
  window.addEventListener('hashchange', reveal);
  if (location.hash) reveal();
}

enhance().catch(() => console.warn('Using static catalog navigation.'));
