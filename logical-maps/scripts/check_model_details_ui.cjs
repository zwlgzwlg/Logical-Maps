// Exercise the builder's split payload without a network. Deliver its scripts
// manually to test slow requests, navigation during a load and retries.
const fs = require('node:fs'), path = require('node:path'), assert = require('node:assert/strict');
const {execFileSync} = require('node:child_process');
const {JSDOM, VirtualConsole} = require('jsdom');
const root = path.resolve(__dirname, '..');
const template = fs.readFileSync(path.join(root, 'viewer/template.html'), 'utf8');
const text = 'Shared argument about [[b]].\n□ B and ◇¬ A. ' + 'Repeated text. '.repeat(8);
const condition = {id:'required', text:'Requires [[c]].'};
const fixture = {
  topic: {id:'split', title:'Split map', background:[], default_tab:'lattice'},
  principles: ['a','b','c'].map(id => ({id, name:id.toUpperCase(), statement:'Principle ' + id})),
  results: [], server_analysis: {conjectures:{}},
  general_arguments: [{id:'shared', text}], conditions: [condition],
  groups: [{id:'alpha', name:'Alpha', about:'The alpha family.', file:'alpha.yaml'}],
  models: ['m','n','o'].map(id => ({
    id, name:'Model ' + id, satisfies:['a'], violates:['b'], status:'proved',
    ...(id === 'o' ? {} : {group:'alpha'}),
    certificate:{date:'2026-01-01', produced_by:'Fixture', lean:'none'},
    ...(id === 'm' ? {lean:{verdicts:[{holds:'a', status:'verified',
      lean_links:[{label:'proof', url:'https://example.org/proof'}]}]}} : {}),
    definition:'The construction for ' + id + '.',
    arguments:[{holds:['a'], by:'Fixture', text, conditions:[condition]},
               {fails:['b'], by:'Fixture', text:'Individual calculation for ' + id + '.'}]
  }))
};
const [data, scripts] = JSON.parse(execFileSync('python3', ['-c', `
import json, sys, tempfile
from pathlib import Path
from scripts import pmap
data = json.load(sys.stdin)
engine = pmap.Engine([p['id'] for p in data['principles']], data['results'], data['models'])
payload = pmap.share_repeats(pmap.compact_viewer_payload(data), shortest=10)
with tempfile.TemporaryDirectory() as folder:
    page = pmap.write_page_chunks(payload, Path(folder), engine)
    print(json.dumps([page, {f: (Path(folder) / f).read_text() for f in page['chunks'].values()}]))
`], {input:JSON.stringify(fixture), cwd:root, encoding:'utf8'}));
const pages = [], errors = [];
function page(hash = '') {
  const vc = new VirtualConsole();
  vc.on('jsdomError', e => errors.push(String(e)));
  const dom = new JSDOM(template.replace('/*__PMAP_DATA__*/null', () => JSON.stringify(data)),
    {url:'https://maps.example/' + hash, runScripts:'dangerously', pretendToBeVisual:true, virtualConsole:vc});
  pages.push(dom);
  return dom.window;
}
const requests = w => [...w.document.querySelectorAll('script[src^="model-details-"]')];
function deliver(w, request = requests(w).at(-1)) {
  w.eval(scripts[request.getAttribute('src')]);
  request.onload();
}
try {
  const w = page(), d = w.document;
  assert.equal(requests(w).length, 0);
  assert.deepEqual([...w.referencedBy('b')], ['m','n','o','shared'], 'Backlinks include unloaded prose');
  assert.deepEqual([...w.referencedBy('c')], ['m','n','o'], 'Backlinks include reused condition text');
  assert.equal(w.eval("pairStatus('a','b').status"), 'independent');
  assert.equal(w.eval("pairStatus('a','c').status"), 'open');
  w.openPage({type:'model', id:'m'});
  assert.equal(requests(w).length, 1);
  d.querySelector('#page-back').click();
  deliver(w);
  assert.equal(d.querySelector('#pane-lattice').dataset.active, 'true', 'A late response cannot reopen a record');
  w.openPage({type:'group', id:'alpha'});
  assert.match(d.querySelector('#page').textContent, /The alpha family/);
  w.openPage({type:'model', id:'n'});
  assert.equal(requests(w).length, 1);
  assert.match(d.querySelector('#page').textContent, /The construction for n/);
  assert.equal(w.eval("byMid.get('o').definition"), undefined);
  w.openPage({type:'model', id:'o'});
  assert.equal(requests(w).length, 2);
  deliver(w);
  assert.deepEqual(JSON.parse(w.eval('JSON.stringify(MODELS)')), fixture.models);
  assert.deepEqual(JSON.parse(w.eval('JSON.stringify(GROUPS)')), fixture.groups);

  const popup = page();
  assert.equal(popup.eval("byMid.get('m').lean"), undefined);
  assert.match(popup.eval("certBadges(byMid.get('m'))"), /1 verdict/);
  popup.select({type:'model-verdict', id:'m', principle:'b'});
  assert.equal(requests(popup).length, 0, 'An unverified verdict needs no extra data');
  popup.select({type:'model-verdict', id:'m', principle:'a'});
  assert.equal(requests(popup).length, 1);
  deliver(popup);
  assert.ok(popup.document.querySelector('#pop a[href="https://example.org/proof"]'));
  assert.match(popup.eval("certBadges(byMid.get('m'))"), /1 verdict/);

  const deep = page('#model/m');
  assert.equal(requests(deep).length, 1);
  requests(deep)[0].onerror();
  deep.document.querySelector('#page [data-retry]').click();
  deliver(deep);
  assert.match(deep.document.querySelector('#page').textContent, /The construction for m/);

  const search = page(), doc = search.document;
  doc.querySelector('[data-tab="results"]').click();
  assert.equal(requests(search).length, 0);
  const input = doc.getElementById('search');
  input.value = 'individual calculation for n';
  input.dispatchEvent(new search.Event('input'));
  search.flushChanges();
  const pending = requests(search);
  assert.equal(pending.length, 2);
  deliver(search, pending[1]);
  assert.equal(doc.querySelectorAll('#results tr').length, 0, 'No partial matches while loading');
  pending[0].onerror();
  doc.querySelector('#results [data-retry]').click();
  assert.equal(requests(search).length, 3, 'Retry only the failed part');
  deliver(search);
  assert.deepEqual([...doc.querySelectorAll('#results tr')].map(r => r.dataset.id), ['n']);
  assert.ok(search.eval(`MODELS.every(m => changesView.text.get(m) ===
    findText(JSON.stringify(m) + ' ' + modelStmt(m, false)))`), 'Search still covers the full record');
  assert.deepEqual(errors, []);
  console.log('PASS: split model records, backlinks, verdicts, late navigation, deep links, retry and Changes search.');
} finally { pages.forEach(p => p.window.close()); }
