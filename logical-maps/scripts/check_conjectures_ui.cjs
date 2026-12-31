// Run with Node and jsdom available (e.g. NODE_PATH=/path/to/node_modules).
// Rebuild the maps first; the final checks use their current data.json.gz.
// The Conjectures tab renders the rankings pmap.py stores at build time; the fixture carries them.
const fs=require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const {JSDOM,VirtualConsole}=require('jsdom');
const siteData = require('./site_data.cjs');
const root=path.resolve(__dirname,'..');
const template=fs.readFileSync(path.join(root,'viewer/template.html'),'utf8');
const pages=[],errors=[];
function page(data,url='http://localhost/?assume=') {
  const vc=new VirtualConsole();
  vc.on('jsdomError',error=>errors.push(error));
  const dom=new JSDOM(template.replace('/*__PMAP_DATA__*/null',()=>JSON.stringify(data)),{
    url,runScripts:'dangerously',pretendToBeVisual:true,virtualConsole:vc,
  });
  pages.push(dom);
  return dom;
}
function show(dom,tab) { dom.window.document.querySelector(`[data-tab="${tab}"]`).click(); }
function openSection(dom,id) { const det=dom.window.document.getElementById(id); det.open=true; det.dispatchEvent(new dom.window.Event('toggle')); return det; }
function keys(dom) { return [...dom.window.document.querySelectorAll('#open-recorded table.lynchpin tbody tr')].map(tr=>tr.dataset.lynchpin); }
function rowOf(dom,key) { return dom.window.document.querySelector(`#open-recorded [data-lynchpin="${key}"]`); }
function setResolved(dom,value) {
  const checkbox=dom.window.document.getElementById('show-resolved');
  if(checkbox.checked!==value) checkbox.click();
}
function visible(dom,element) {
  if(!element) return false;
  for(let node=element;node?.nodeType===1;node=node.parentElement) {
    const css=dom.window.getComputedStyle(node);
    if(node.hidden||css.display==='none'||css.visibility==='hidden') return false;
  }
  return true;
}
function assumptions(dom) { return JSON.parse(dom.window.eval('JSON.stringify([...background].sort())')); }
function graphMembership(dom) {
  return JSON.parse(dom.window.eval('JSON.stringify((()=>{const g=buildGraph();return {nodes:g.nodes.map(n=>n.id).sort(),edges:g.edges.map(e=>e.id).sort()};})())'));
}
const cert=source_id=>({source_id,lean:'none',produced_by:'Fixture author',checked_by:[]});
const rule=(id,premises,conclusion,status='conjectured',source='submission',was_conjectured=false)=>({
  id,premises,conclusion,status,was_conjectured,certificate:cert(source),
  proof:status==='proved'?'Fixture proof.':'',sources:['Fixture source'],source_names:['Fixture source'],
});
const model=(id,satisfies,violates,status='conjectured',source='submission',was_conjectured=false)=>({
  id,name:id,satisfies,violates,status,was_conjectured,certificate:cert(source),
  description:status==='proved'?'Fixture construction.':'Proposed construction.',
  sources:['Fixture source'],source_names:['Fixture source'],
});
const q=(premises,conclusion,yes,no,rank,extra)=>({kind:'question',premises,conclusion,yes,no,rank,...extra});
const rec=(id,kind,notes)=>({id,kind,notes});
// What pmap.py stores for this fixture: its settled share and, under the topic background, the
// questions its recorded conjectures ask (the ranking's own top rows are not needed here).
const recorded=[q(['b'],'a',13,2,14,{auto_rank:7,claim:'not',conjectures:[rec('open-model','model','')]}),q(['a'],'b',6,2,17,{auto_rank:34,claim:'entails',conjectures:[rec('open-query','result','Open still.')]}),
  q(['b'],'false',26,0,38,{auto_rank:2,claim:'not',conjectures:[rec('open-model','model','')]}),
  q(['a'],'false',null,null,null,{status:'consistent',claim:'not',verdict:'proved',conjectures:[rec('proved-model','model','')]}),
  q(['a'],'d',null,null,null,{status:'excluded',claim:'entails',verdict:'refuted',conjectures:[rec('refuted-query','result',''),rec('proved-model','model','')]}),
  q(['a','d'],'b',null,null,null,{status:'excluded',claim:'entails',verdict:'refuted',conjectures:[rec('incompatible-query','result','')]}),
  q(['a','d'],'false',null,null,null,{status:'inconsistent',claim:'not',verdict:'refuted',conjectures:[rec('refuted-model','model','')]}),
  q(['a'],'c',null,null,null,{status:'proved',claim:'entails',verdict:'proved',conjectures:[rec('proved-query','result','')]})];
const progress={background:null,name:null,principles:[],negative:[],premises:2,questions:56,settled:8,open:48};
const fixture={
  topic:{id:'conjectures-fixture',title:'Conjectures fixture',background:[],
    principle_categories:[{id:'basic',name:'Basic principles'}],
    source_catalog:[{id:'paper',name:'A paper',kind:'published-paper'},{id:'submission',name:'A submission',kind:'online-submission'}]},
  principles:['a','b','c','d','e'].map(id=>({id,name:id.toUpperCase(),statement:`Principle ${id}`,category:'basic'})),
  results:[
    rule('history-result',['a'],'c','proved','paper',true),
    rule('conflict',['a','d'],false,'proved','paper'),
    {...rule('open-query',['a'],'b'),notes:'Open still.',stars:1},
    rule('proved-query',['a'],'c'),
    rule('refuted-query',['a'],'d'),
    rule('incompatible-query',['a','d'],'b'),
  ],
  models:[
    model('history-model',['a'],['d'],'proved','paper',true),
    model('open-model',['b'],['a']),
    model('proved-model',['a'],['d']),
    model('refuted-model',['a','d'],[]),
  ],
  server_analysis:{conjectures:{
    'proved-query':{status:'proved',via:['history-result']},
    'refuted-query':{status:'refuted',models:['history-model']},
    'incompatible-query':{status:'incompatible',via:['conflict']},
    'proved-model':{status:'proved',models:['history-model']},
    'refuted-model':{status:'refuted',via:['conflict']},
  }},
  progress:[progress],
  lynchpins:{skipped:null,reports:[{background:null,name:null,principles:[],negative:[],inconsistent_background:false,classes:[['a'],['b'],['c'],['d'],['e']],trivial:[],fitting_models:['history-model'],open:48,progress,rows:[],auto:[],recorded}]},
};

try {
  const dom=page(fixture),doc=dom.window.document;
  const sidebar=doc.getElementById('graph-sidebar'),divider=doc.getElementById('sidebar-divider');
  const sourceCheckbox=doc.querySelector('[data-source-filter="paper"]');
  const graphCheckbox=doc.querySelector('#pr-filters [data-show-positive="e"]');
  graphCheckbox.click();
  const originalGraph=graphMembership(dom);
  const graphRowLayout=dom.window.getComputedStyle(graphCheckbox.closest('.pr-row')).gridTemplateColumns;

  // A single sidebar is moved, preserving its controls, selection, source state
  // and resize handles, rather than duplicating state across the two tabs.
  show(dom,'open');
  assert.ok(doc.getElementById('pane-open').contains(sidebar));
  assert.ok(doc.getElementById('pane-open').contains(divider));
  assert.equal(doc.querySelectorAll('#graph-sidebar').length,1);
  assert.equal(doc.querySelector('[data-source-filter="paper"]'),sourceCheckbox);
  assert.equal(doc.querySelector('#pr-filters [data-show-positive="e"]'),graphCheckbox);
  assert.equal(graphCheckbox.getAttribute('aria-pressed'),'true','the conjecture lists keep their own shown principles');
  assert.equal(doc.getElementById('source-filter-heading').textContent,'Evidence sources');
  assert.ok(!visible(dom,doc.getElementById('graph-options')));
  assert.ok(visible(dom,doc.querySelector('#open-recorded .conj-scope')));
  assert.ok(visible(dom,graphCheckbox));
  assert.ok(visible(dom,doc.querySelector('#pr-filters [data-show-negative="e"]')));
  assert.ok(visible(dom,doc.querySelector('.pr-category-actions')));
  assert.ok(visible(dom,doc.querySelector('#pr-filters .pr-category-count')));
  assert.ok(visible(dom,doc.getElementById('pr-all')));
  assert.ok(visible(dom,doc.getElementById('pr-none')));
  assert.equal(dom.window.getComputedStyle(graphCheckbox.closest('.pr-row')).gridTemplateColumns,graphRowLayout,'identical principle row layout on both tabs');
  assert.ok(visible(dom,doc.querySelector('#pr-filters [data-principle="a"]')));
  assert.ok(visible(dom,doc.querySelector('#pr-filters [data-add-background="a"]')));
  assert.equal(doc.getElementById('open-warning').hidden,true);

  // Recorded conjectures are the questions the records ask, in the lynchpin format: open ones
  // at their rank with scores, settled ones with a status and hidden until Show resolved.
  assert.equal(doc.getElementById('show-resolved').checked,false);
  assert.equal(doc.querySelector('[data-tab="open"]').textContent.trim(),'Conjectures','the tab carries no count');
  assert.equal(doc.getElementById('open-recorded').open,false,'the dropdown starts collapsed');
  assert.equal(doc.querySelector('#open-recorded > summary').textContent.trim(),'Conjectures');
  assert.equal(doc.querySelector('#lynchpins > summary').textContent.trim(),'High-Value Questions');
  assert.equal(doc.querySelector('#open-auto > summary').textContent.trim(),'Automatically Generated Conjectures');
  openSection(dom,'open-recorded');
  assert.deepEqual(keys(dom),['q|b|a','q|a|b','q|b|false'],'open conjectures only, by central rank');
  assert.deepEqual([...doc.querySelectorAll('#open-recorded td.rank')].map(td=>td.textContent),['14','17','38'],'the central rank, so b ⊬ ⊥ at 26 / 0 sinks');
  assert.equal(rowOf(dom,'q|a|b').querySelector('.stars').textContent,'★☆☆','the rating comes from the record');
  assert.equal(rowOf(dom,'q|b|a').querySelector('.stars').textContent,'','unrated records show no stars');
  assert.equal(rowOf(dom,'q|a|b').querySelector('.links button[data-open-result="open-query"]').textContent,'details','a link to the record, no dropdown');
  assert.equal(rowOf(dom,'q|a|b').querySelector('details'),null);
  assert.equal(rowOf(dom,'q|b|a').dataset.claim,'not','a model conjectures against the entailment');
  assert.match(rowOf(dom,'q|b|a').textContent,/B ⊬ A/);
  assert.deepEqual([...rowOf(dom,'q|b|a').querySelectorAll('td.num:not(.rank)')].map(td=>td.textContent),['2','13'],'its scores are what confirming or refuting it would settle');
  assert.match(rowOf(dom,'q|a|b').textContent,/A ⊢ B/);
  setResolved(dom,true);
  // Show all switches from ranked questions to one entry per recorded conjecture.
  const catalogue = [...doc.querySelectorAll('#open-recorded .conj-catalogue tbody tr')];
  assert.equal(catalogue.length,8);
  for (const [id,fate,evidence] of [
    ['open-query','open'],['open-model','open'],['history-result','proved','history-result'],
    ['proved-query','since proved','history-result'],['refuted-query','refuted','history-model'],
    ['incompatible-query','incompatible premises','conflict'],['proved-model','confirmed','history-model'],
    ['refuted-model','refuted','conflict']]) {
    const row=catalogue.find(tr=>tr.querySelector(`.stmt[data-open-result="${id}"],.stmt[data-open-model="${id}"]`));
    assert.equal(row.querySelector('.fate').textContent,fate,id);
    if(evidence) assert.ok(row.querySelector(`.settled [data-open-result="${evidence}"],.settled [data-open-model="${evidence}"]`),id);
  }
  setResolved(dom,false);
  assert.deepEqual(keys(dom),['q|b|a','q|a|b','q|b|false']);

  // The share and the list come from the stored evidence, so selecting sources changes neither.
  const progressEl=()=>doc.getElementById('open-progress');
  const settled=progressEl().textContent;
  assert.equal(settled,'48 (85.7%) of 56 questions with up to two premises are open.');
  sourceCheckbox.click();
  assert.equal(progressEl().textContent,settled,'Source filters do not change the settled share');
  assert.deepEqual(keys(dom),['q|b|a','q|a|b','q|b|false'],'nor the conjectures');
  sourceCheckbox.click();
  doc.getElementById('lean-only').click();
  assert.equal(progressEl().textContent,settled);
  doc.getElementById('lean-only').click();

  const oldWidth=Number(divider.getAttribute('aria-valuenow'));
  divider.dispatchEvent(new dom.window.KeyboardEvent('keydown',{key:'ArrowRight',bubbles:true}));
  const newWidth=Number(divider.getAttribute('aria-valuenow'));
  assert.ok(newWidth>oldWidth,'The sidebar divider must work while Conjectures is active.');
  show(dom,'graph');
  assert.ok(doc.getElementById('pane-graph').contains(sidebar));
  assert.ok(doc.getElementById('pane-graph').contains(divider));
  assert.equal(Number(divider.getAttribute('aria-valuenow')),newWidth);
  assert.ok(!visible(dom,doc.getElementById('graph-options')),'the arrow options are set aside for now');
  assert.ok(!visible(dom,doc.querySelector('#open-recorded .conj-scope')));
  assert.ok(visible(dom,graphCheckbox));
  assert.equal(graphCheckbox.getAttribute('aria-pressed'),'false');
  assert.deepEqual(graphMembership(dom),originalGraph);

  // Background changes are shared between the tabs; an ad-hoc background has no stored list.
  show(dom,'open');
  doc.querySelector('#pr-filters [data-add-background="a"]').click();
  assert.deepEqual(assumptions(dom),['a']);
  assert.match(doc.querySelector('#open-recorded .note').textContent,/No list is stored for this background/);
  assert.equal(progressEl().hidden,true);
  show(dom,'graph');
  assert.deepEqual(assumptions(dom),['a']);
  assert.ok(doc.querySelector('#background-list [data-remove-background="a"]'));
  doc.querySelector('#background-list [data-remove-background="a"]').click();
  show(dom,'open');
  assert.deepEqual(assumptions(dom),[]);
  assert.deepEqual(keys(dom),['q|b|a','q|a|b','q|b|false']);

  // Actual topic: the preserved DTU conjecture keeps its history. The model conjecture, a total
  // comonotonic extension of the CDF-area preorder, was refuted on 3 October 2026 by the St
  // Petersburg result, so under DU and DTU it is settled: it waits for Show resolved and is then
  // listed, unranked, as refuted. An open recorded conjecture sits at its rank.
  const data=siteData('unbounded-utility');
  const historical=['symmetric-dtu-refutes-independent-sum-candidate','conjectured-total-independent-sum-extension','conjectured-dtu-cancellation-implies-preservation'];
  for(const id of historical) {
    const entry=[...data.results,...data.models].find(x=>x.id===id);
    assert.equal(entry.status,'proved');
    assert.equal(entry.was_conjectured,true);
  }
  const real=page(data,'http://localhost/'),rd=real.window.document;
  const du=assumptions(real);
  show(real,'open'); openSection(real,'open-recorded');
  const areaRow=()=>rd.querySelector('#open-recorded [data-open-model="conjectured-total-comonotonic-area-extension"]')?.closest('tr') ?? null;
  const refutedArea=label=>{
    assert.equal(areaRow(),null,`settled under ${label}, so it waits for Show resolved`);
    setResolved(real,true);
    assert.ok(areaRow(),`listed under ${label} with Show resolved`);
    assert.equal(areaRow().querySelector('.fate').textContent,'refuted');
    assert.match(areaRow().querySelector('.stmt').textContent,/⇏/);
    assert.ok(areaRow().querySelector('.settled [data-open-result="st-petersburg-refutes-total-comonotonic-preservation"]'));
    setResolved(real,false);
  };
  refutedArea('DU');
  assert.ok(keys(real).every(k=>!rowOf(real,k).dataset.status||rowOf(real,k).dataset.status==='outside'),'settled ones wait for Show resolved');
  const affine=rowOf(real,'q|comonotonic-sum-consistency|rational-affine-preservation');
  assert.ok(affine,'an open recorded conjecture is listed under DU');
  assert.equal(affine.dataset.status,undefined);
  assert.match(affine.querySelector('td.rank').textContent,/^\d+$/,'at its rank');
  real.window.addBackgroundPreset('dtu');
  assert.deepEqual(assumptions(real),[...du,'totality'].sort());
  refutedArea('DTU');
  assert.ok(visible(real,rd.querySelector('#background-dock [data-background-preset="du"]')));
  assert.ok(visible(real,rd.querySelector('#background-dock [data-background-preset="dtu"]')));
  const shown=keys(real).length;
  setResolved(real,true);
  assert.ok(rd.querySelectorAll('#open-recorded .conj-catalogue tbody tr').length>shown,'Show all includes settled records');
  setResolved(real,false);

  // Inconsistent backgrounds have their own warning; no explosion is used to
  // silently settle the remaining questions, and removing the cause restores the list.
  setResolved(real,true);
  rd.querySelector('#pr-filters [data-add-background="archimedean-gambles"]').click();
  assert.equal(rd.getElementById('open-warning').hidden,false);
  rd.querySelector('#background-list [data-remove-background="archimedean-gambles"]').click();
  assert.equal(rd.getElementById('open-warning').hidden,true);
  assert.ok(areaRow());
  setResolved(real,false);
  // Hidden inconsistent evidence cannot turn a question into a genuine open
  // question, nor may inconsistency manufacture a proof by explosion.
  sourceCheckbox.click();
  dom.window.changeBackground('a',true);dom.window.changeBackground('d',true);
  assert.equal(doc.getElementById('open-warning').hidden,false);
  assert.match(doc.getElementById('open-warning').textContent,/Additional evidence/);
  assert.match(doc.querySelector('#open-recorded .note').textContent,/inconsistent/);
  assert.equal(progressEl().hidden,true,'no settled share while the full evidence is inconsistent');
  dom.window.resetBackground();sourceCheckbox.click();
  assert.deepEqual(keys(dom),['q|b|a','q|a|b','q|b|false']);
  assert.equal(progressEl().textContent,settled);

  // Real Classicism: hide the principle each of Central Questions and Automatically Generated
  // Conjectures asks about first, then restore them. (Chosen from the data, since new records move
  // the rankings: this once used the two Distinctness Maximalisms.)
  const classicData=siteData('classicism');
  const classic=page(classicData);
  const cd=classic.window.document;
  show(classic,'graph');
  // Hide one category first; the lists below are compared with and without it.
  const categoryButtons=[...cd.querySelectorAll('#pr-filters [data-category="signature"] [data-show-positive]')];
  const categoryToggle=()=>cd.querySelector('#pr-filters [data-category="signature"] [data-category-select]');
  categoryToggle().click();
  assert.ok(categoryButtons.length>0 && categoryButtons.every(b=>b.getAttribute('aria-pressed')==='false'),'the category control hides its principles');
  const defaultGraph=graphMembership(classic);
  show(classic,'open');
  if(categoryToggle().textContent!=='show positive') categoryToggle().click();  // Conjectures keeps a selection of its own
  const sections=['lynchpins','open-auto'];
  const listed=id=>[...cd.querySelectorAll(`#${id} [data-lynchpin]`)].map(tr=>tr.dataset.lynchpin);
  sections.forEach(id=>openSection(classic,id));
  const defaultLists=Object.fromEntries(sections.map(id=>[id,listed(id)]));
  const defaultProgress=cd.getElementById('open-progress').textContent;
  assert.equal(categoryToggle().textContent,'show positive');
  categoryToggle().click();
  assert.ok(categoryButtons.every(b=>b.getAttribute('aria-pressed')==='true'),'the category control restores them');
  const baseline=Object.fromEntries(sections.map(id=>[id,listed(id)]));
  const baselineProgress=cd.getElementById('open-progress').textContent;
  // The report as the page holds it, after decodePayload has undone the build's size encoding.
  const report=classic.window.eval('DATA').lynchpins.reports.find(r=>r.background===null);
  // Use a live group. The old BF example has fallen out of the open rankings.
  const group=report.rows.find(r=>r.conclusions?.length>2 && r.premises.length===2);
  assert.ok(group,'the map includes questions with equivalent conclusions');
  for(const list of [report.rows,report.auto]) {
    const matches=list.filter(r=>r.kind==='question' && (r.premise_sets||[r.premises]).some(S=>JSON.stringify(S)===JSON.stringify(group.premises))
      && (r.conclusions||[r.conclusion]).some(c=>group.conclusions.includes(c)));
    assert.equal(matches.length,1,'the equivalent alternatives appear as one question');
    assert.deepEqual([...matches[0].conclusions],[...group.conclusions]);
  }
  const rowKey=r=>r.kind==='check'?`check|${r.model}|${r.principle}`:`q|${r.premises.join('+')}|${r.conclusion}`;
  const expected=id=>{
    const hidden=new Set([...cd.querySelectorAll('#pr-filters [data-show-positive][aria-pressed="false"]')].map(b=>b.dataset.showPositive));
    return Array.from(report[id==='lynchpins'?'rows':'auto']).flatMap(r=>{
      if(r.kind==='check') return hidden.has(r.principle)?[]:[rowKey(r)];
      const premises=(r.premise_sets||[r.premises]).find(S=>S.every(p=>!hidden.has(p)));
      const conclusion=(r.conclusions||[r.conclusion]).find(c=>!hidden.has(c));
      return !premises||!conclusion?[]:[rowKey({...r,premises,conclusion})];
    }).slice(0,30);
  };
  assert.ok(report.rows.length>30 && report.auto.length>30,'the export retains questions beyond the initial top 30');
  const asked=k=>k.split('|')[2];  // a check's principle, or a question's conclusion
  const hidden=[...new Set(sections.map(id=>baseline[id].map(asked).find(c=>cd.querySelector(`#pr-filters [data-show-positive="${c}"]`))))];
  assert.ok(hidden.length&&hidden.every(Boolean),'each list asks about a principle that can be hidden');
  for(const id of hidden) cd.querySelector(`#pr-filters [data-show-positive="${id}"]`).click();
  for(const id of sections) assert.deepEqual(listed(id),expected(id),`${id}: the principles are hidden and later questions fill the list`);
  for(const id of hidden) cd.querySelector(`#pr-filters [data-show-positive="${id}"]`).click();
  for(const id of sections) assert.deepEqual(listed(id),baseline[id],'showing the principles restores the real ranking');
  assert.equal(cd.getElementById('open-progress').textContent,baselineProgress,'showing the principles restores the percentage and count');
  categoryToggle().click();
  for(const id of sections) {
    assert.equal(listed(id).length,30,'hiding a category still gives 30 questions');
    assert.deepEqual(listed(id),expected(id),'the highest-ranked eligible questions replace the hidden ones');
    const categoryIds=new Set(categoryButtons.map(b=>b.dataset.showPositive));
    if(baseline[id].some(k=>k.split(/[|+]/).some(p=>categoryIds.has(p))))  // a list may have no question to replace
      assert.ok(listed(id).some(k=>!baseline[id].includes(k)),'later entries fill the gaps');
    assert.deepEqual(listed(id),defaultLists[id],'hiding the category again restores the filtered top 30');
  }
  const categoryProgress=cd.getElementById('open-progress').textContent;
  assert.equal(categoryProgress,defaultProgress,'so do the percentage and count');
  assert.notEqual(categoryProgress,baselineProgress,'the real map’s progress follows the filter');
  const questionCount=text=>Number(text.match(/of ([\d,]+) questions/)[1].replaceAll(',',''));
  assert.ok(questionCount(categoryProgress)<questionCount(baselineProgress),'hidden questions are removed from the denominator');
  show(classic,'graph');
  assert.deepEqual(graphMembership(classic),defaultGraph,'the graph shares the hidden category');
  assert.deepEqual(errors,[]);
  console.log('PASS: conjectures in the central-questions format, in their records\' direction with verdicts once settled, ratings with a details link, stable shares under source filters, shared sidebar controls, ad-hoc and incompatible backgrounds, and the model conjecture on the real map.');
} finally { pages.forEach(dom=>dom.window.close()); }
