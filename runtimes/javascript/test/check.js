/*
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

/* Runs the JavaScript runtime on the cases written by gen.ml and compares the
 * results with the ones of the operators extracted from Rocq.
 *
 *   node check.js cases.jsonl [--all]
 *
 * --all also shows examples of the known differences.
 *
 * Floats are compared with Object.is, as Rocq's float_eq_dec does: NaN equals
 * NaN and -0 differs from +0.  Lists are compared in order. */

'use strict';

const fs = require('fs');
const getRuntime = require('../lib/qcertRuntime');
const groupSumEdges = require('./group_sum_edges');

const has = (o, k) => Object.prototype.hasOwnProperty.call(o, k);
const isObject = (v) => v !== null && typeof v === 'object' && !Array.isArray(v);
const isColl = (v) => isObject(v) && has(v, '$coll') && has(v, '$length');

/* The runtime value of an encoded value.  With `slack`, each collection has an
 * element beyond its $length, as union leaves in its first argument. */
function decode(e, slack) {
  if (Array.isArray(e)) {
    const content = e.map((x) => decode(x, slack));
    if (slack) content.push('slack');
    return { $coll: content, $length: e.length };
  }
  if (!isObject(e)) return e;
  if (has(e, '$nat')) return BigInt(e.$nat);
  if (has(e, '$float')) return Number(e.$float);
  return Object.fromEntries(Object.entries(e).map(([k, x]) => [k, decode(x, slack)]));
}

/* Is the runtime value `v` the encoded value `e`?  With `anyOrder`, the
 * elements of collections may be in any order. */
function same(v, e, anyOrder) {
  if (Array.isArray(e)) {
    if (!isColl(v) || v.$length !== e.length || v.$coll.length < e.length) return false;
    const content = v.$coll.slice(0, v.$length);
    if (!anyOrder) return content.every((x, i) => same(x, e[i], anyOrder));
    return e.every((y) => {
      const i = content.findIndex((x) => same(x, y, anyOrder));
      if (i >= 0) content.splice(i, 1);
      return i >= 0;
    });
  }
  if (!isObject(e)) return v === e;
  if (has(e, '$nat')) return typeof v === 'bigint' && v === BigInt(e.$nat);
  if (has(e, '$float')) return Object.is(v, Number(e.$float));
  return isObject(v) && Object.keys(v).length === Object.keys(e).length &&
    Object.keys(e).every((k) => has(v, k) && same(v[k], e[k], anyOrder));
}

function show(v) {
  return JSON.stringify(v, (k, x) => {
    if (typeof x === 'bigint') return `${x}n`;
    if (typeof x === 'number' && (!Number.isFinite(x) || Object.is(x, -0))) {
      return `number ${Object.is(x, -0) ? '-0' : x}`;
    }
    return x === undefined ? 'undefined' : x;
  });
}

/* Some operators avoid comparing all pairs, and the runtime keeps the version
 * that does: each must do what that reference does, return the same result in
 * the same order, or throw the same error. */
const REFERENCES = {
  bagLookup: 'bagLookupFilter',
  contains: 'containsScan',
  distinct: 'distinctScan',
  groupBy: 'groupByScan',
  groupSum: 'groupSumScan',
};

/* Are two results identical: the same values (-0 is not 0), with the fields in
 * the same order?  The elements of collections and the values of the fields are
 * compared as objects down to `depth`: below, they must be the very same ones,
 * since they come from the arguments. */
function identical(x, y, depth) {
  if (Object.is(x, y)) return true;
  if (depth === 0 || x === null || y === null || typeof x !== 'object' || typeof y !== 'object') {
    return false;
  }
  const names = Object.keys(x);
  const others = Object.keys(y);
  return Array.isArray(x) === Array.isArray(y) && names.length === others.length &&
    names.every((name, i) => name === others[i] && identical(x[name], y[name], depth - 1));
}

/* How deep the runtime builds new values: the box and its array, and for
 * groupBy the records, the boxes of the groups and their arrays; for groupSum
 * the records. */
const DEPTH = { bagLookup: 2, contains: 0, distinct: 2, groupBy: 5, groupSum: 3 };

const outcome = (runtime, name, args) => {
  try {
    return { value: runtime(name)(...args) };
  } catch (err) {
    return { error: `${err.name}: ${err.message}` };
  }
};

/* Does `first`, the outcome of a call, agree with the reference, as well as
 * `again` more calls of the operator? */
function likeReference(runtime, op, args, first, again) {
  if (!has(REFERENCES, op)) return true;
  const reference = outcome(runtime, REFERENCES[op], args);
  const like = (found) => found.error !== undefined || reference.error !== undefined
    ? found.error === reference.error
    : identical(found.value, reference.value, DEPTH[op]);
  if (!like(first)) return false;
  for (let i = 0; i < again; i += 1) {
    if (!like(outcome(runtime, op, args))) return false;
  }
  return true;
}

/* Calls the operator of a case on `args`.  `agrees` says whether this is what
 * Rocq does: when Rocq returns None, the result is free.  `again` is the number
 * of further calls compared with the reference. */
function run(runtime, c, args, slack, again) {
  const first = outcome(runtime, c.op, args);
  const diff = { case: c, slack, result: first.value, error: first.error };
  /* values are immutable in Rocq */
  diff.modified = !args.every((a, i) => same(a, c.args[i]));
  diff.unlikeReference = !likeReference(runtime, c.op, args, first, again);
  diff.agrees = !diff.modified && !diff.unlikeReference &&
    (c.expected === undefined || (diff.error === undefined && same(diff.result, c.expected)));
  return diff;
}

/* Predicates on the encoded arguments of a case. */
const mentions = (d, text) => JSON.stringify(d.case.args).includes(text);
const hasNaN = (d) => mentions(d, '"NaN"');
const nonAscii = (d) => /[^\x00-\x7f]/.test(JSON.stringify(d.case.args));
const threw = (d, message) => d.error !== undefined && d.error.includes(message);
const nat = (e) => BigInt(e.$nat);

/* Do the arguments hold two values that differ only by the order of the
 * elements of collections? */
function reordered(d) {
  const canonical = (e) => {
    if (Array.isArray(e)) return `[${e.map(canonical).sort()}]`;
    if (!isObject(e)) return JSON.stringify(e);
    return `{${Object.entries(e).map(([k, x]) => `${k}:${canonical(x)}`)}}`;
  };
  const seen = new Map();
  const visit = (e) => {
    if (e === null || typeof e !== 'object') return false;
    const key = canonical(e);
    const text = JSON.stringify(e);
    if (seen.has(key) && seen.get(key) !== text) return true;
    seen.set(key, text);
    return Object.values(e).some(visit);
  };
  return d.case.args.some(visit);
}

/* Values that both printers write in the same way. */
function printedAlike(e) {
  if (typeof e === 'string' || typeof e === 'boolean') return true;
  if (!isObject(e)) return false;
  if (has(e, '$nat')) return true;
  if (!has(e, '$float')) return false;
  const x = Number(e.$float);
  return Number.isFinite(x) && !Object.is(x, -0) && Number(x.toPrecision(12)) === x &&
    (x === 0 || (Math.abs(x) >= 1e-4 && Math.abs(x) < 1e12));
}

/* Differences that are known.  Each entry applies to some operators, and only
 * to the differences accepted by `when`.  An entry that accepts nothing is
 * reported, so that the list does not outlive the differences. */
const BAGS = 'the runtime compares collections as bags, Rocq as lists';
const KNOWN = [
  { ops: ['recMerge'],
    why: 'returns a JavaScript array instead of a collection',
    when: (d) => Array.isArray(d.result) &&
                 same({ $coll: d.result, $length: d.result.length }, d.case.expected) },
  { ops: ['equal', 'contains', 'distinct', 'recMerge', 'minus', 'min', 'max', 'groupBy',
          'bagLookup', 'groupSum'],
    why: BAGS,
    when: (d) => d.error === undefined && reordered(d) },
  { ops: ['minus', 'min', 'max'],
    why: 'the runtime returns the elements sorted',
    when: (d) => d.error === undefined && same(d.result, d.case.expected, true) },
  { ops: ['minus', 'min', 'max'],
    why: 'NaN, equal to nothing, does not go through the sorted merge as through Rocq',
    when: (d) => d.error === undefined && hasNaN(d) },
  { ops: ['compare'],
    why: 'opposite signs: Rocq returns 1 when the first argument is the smaller one',
    when: (d) => d.result !== 0 && d.result === -Number(d.case.expected.$float) },
  { ops: ['compare'],
    why: 'NaN: Rocq returns 0',
    when: (d) => d.result === 1 && hasNaN(d) },
  { ops: ['toString', 'toText'],
    why: 'other printer (null, collections, records, sums, brands, dates, some floats)',
    when: (d) => d.error === undefined && !printedAlike(d.case.args[0]) },
  { ops: ['recProject'],
    why: 'calls indexOf on the collection of names',
    when: (d) => threw(d, 'p2.indexOf is not a function') },
  { ops: ['arrayPush'],
    why: 'assigns to a constant when the array has been extended before',
    when: (d) => d.slack && threw(d, 'Assignment to constant variable') },
  { ops: ['cast'],
    why: 'the brand "Any" is built in as the top of the hierarchy',
    when: (d) => mentions(d, '["Any"]') && has(d.case.expected, '$right') && has(d.result, '$left') },
  { ops: ['sort'],
    why: 'descending criteria read the attribute under "asc" (Rocq sorts them ascending)',
    when: (d) => mentions(d, '"desc"') && threw(d, 'recDot called on non-record') },
  { ops: ['length', 'substring', 'substringEnd', 'like'],
    why: 'UTF-16 code units in the runtime, bytes in Rocq',
    when: (d) => d.error === undefined && nonAscii(d) },
  { ops: ['substring'],
    why: 'takes the length for an end position',
    when: (d) => d.error === undefined && nat(d.case.args[1]) !== 0n },
  { ops: ['substringEnd'],
    why: 'a negative start counts from the end in Rocq',
    when: (d) => d.error === undefined && nat(d.case.args[1]) < 0n },
  { ops: ['like'],
    why: 'the regular expression is not anchored',
    when: (d) => d.result === true && d.case.expected === false },
  { ops: ['like'],
    why: '"_" and "%" do not match a newline',
    when: (d) => d.result === false && d.case.expected === true && mentions(d, '\\n') },
  { ops: ['natDiv', 'natRem'],
    why: 'throws on a division by zero',
    when: (d) => nat(d.case.args[1]) === 0n && threw(d, 'Division by zero') },
  { ops: ['natLog2', 'natSqrt'],
    why: 'throws on arguments that are not positive',
    when: (d) => nat(d.case.args[0]) <= 0n && threw(d, 'cannot be converted to a BigInt') },
  { ops: ['floatSum', 'floatArithMean'],
    why: 'sums from the left, Rocq from the right',
    when: (d) => Math.abs(d.result - Number(d.case.expected.$float)) <=
                 4 * Number.EPSILON * d.case.args[0].reduce((s, x) => s + Math.abs(Number(x.$float)), 0) },
  { ops: ['floatMin', 'floatMax'],
    why: 'NaN and -0: Math.min/max and OCaml min/max differ',
    when: (d) => hasNaN(d) || mentions(d, '"-0"') },
  { ops: ['natOfFloat'],
    why: 'boxNat is not defined',
    when: (d) => threw(d, 'boxNat is not defined') },
  { ops: ['dateFromString'],
    why: 'OCaml gives 0001-01-01 for a month or a day without a leading zero',
    when: (d) => /-\d(-|$)/.test(d.case.args[0]) && d.result !== undefined },
  { ops: ['dateFromString'],
    why: 'a malformed date is 0001-01-01 in OCaml, an error in the runtime',
    when: (d) => !/^\d+-\d+-\d+$/.test(d.case.args[0]) && threw(d, 'Malformed string date') },
  { ops: ['dateGetYear', 'dateGetMonth', 'dateGetDay'],
    why: 'returns {$nat: number} instead of a bigint',
    when: (d) => d.result && d.result.$nat === Number(d.case.expected.$nat) },
  { ops: ['dateSetYear'],
    why: 'stores a bigint in the date (and the OCaml set_year sets the day)',
    when: (d) => d.result && d.result.$foreign.$date.year === nat(d.case.args[1]) },
  { ops: ['dateSetMonth', 'dateSetDay'],
    why: 'throws on its bigint argument',
    when: (d) => threw(d, 'BigInt') },
  { ops: ['uriEncode'],
    why: "encodeURIComponent keeps ! ' ( ) *",
    when: (d) => d.error === undefined && /[!'()*]/.test(d.case.args[0]) },
  { ops: ['uriDecode'],
    why: 'throws on a malformed escape',
    when: (d) => threw(d, 'URI malformed') },
];

const known = (diff) => KNOWN.find((k) => k.ops.includes(diff.case.op) && k.when(diff));

function main(file, showKnown) {
  const [header, ...cases] = fs.readFileSync(file, 'utf8').trimEnd().split('\n').map((l) => JSON.parse(l));
  /* The runtime, loaded as the runner loads it for a compiled query. */
  const runtime = new Function('inheritance',
    `${getRuntime()}\nreturn (name) => eval(name);`)(header.inheritance);

  const operators = new Map();
  const notCovered = [];
  /* Counts a case under `name`; `runs` gives the differences of its calls. */
  const count = (name, c, runs) => {
    if (!operators.has(name)) {
      operators.set(name, { cases: 0, compared: 0, unknown: [], known: new Map() });
    }
    const op = operators.get(name);
    op.cases += 1;
    if (c.expected !== undefined) op.compared += 1;
    /* The runtime is free when Rocq returns None, but is still compared with its
     * reference. */
    else if (!has(REFERENCES, c.op)) return;
    const diffs = runs().filter((d) => !d.agrees);
    if (diffs.length === 0) return;
    const unknown = diffs.find((d) => d.modified || d.unlikeReference || known(d) === undefined);
    if (unknown !== undefined) {
      op.unknown.push(unknown);
    } else {
      const k = known(diffs[0]);
      if (!op.known.has(k)) op.known.set(k, []);
      op.known.get(k).push(diffs[0]);
    }
  };
  for (const c of cases) {
    if (c.notCovered !== undefined) {
      notCovered.push(`${c.op}: ${c.notCovered}`);
    } else if (c.sequence !== undefined) {
      /* The collections live on from one step to the next. */
      const colls = [decode(c.sequence, false)];
      for (const step of c.steps) {
        const args = step.args.map(
          (a, i) => i === (step.at || 0) ? colls[step.on] : decode(a, false));
        /* once: the sequence itself repeats the calls, in its own order */
        const diff = run(runtime, step, args, false, 0);
        count(`${step.op} (${c.label || 'sequences'})`, step, () => [diff]);
        if (step.op === 'union') colls.push(diff.result);
      }
    } else {
      count(c.label === undefined ? c.op : `${c.op} (${c.label})`, c, () => [false, true].map(
        /* contains indexes an array on its second call: call enough times to
         * use what an operator keeps */
        (slack) => run(runtime, c, c.args.map((a) => decode(a, slack)), slack, 2)));
    }
  }

  const total = { cases: 0, compared: 0, unknown: 0, known: 0 };
  const seen = new Set();
  /* dune keeps only the beginning of a long output, the summary included */
  const cut = (s) => s === undefined || s.length <= 1000 ? s :
    `${s.slice(0, 1000)}... (${s.length} characters)`;
  const examples = (diffs) => {
    const size = (d) => JSON.stringify(d.case).length;
    for (const d of diffs.sort((a, b) => size(a) - size(b)).slice(0, 3)) {
      console.log(`      args     ${cut(JSON.stringify(d.case.args))}${d.slack ? ' (with slack)' : ''}`);
      console.log(`      expected ${cut(JSON.stringify(d.case.expected))}`);
      console.log(`      ${d.error === undefined ? `result   ${cut(show(d.result))}` : `threw    ${d.error}`}` +
                  `${d.modified ? ' and modified an argument' : ''}` +
                  `${d.unlikeReference ? ` and differs from ${REFERENCES[d.case.op]}` : ''}`);
    }
  };
  console.log('operator: cases, compared, differences (known)');
  for (const [name, op] of operators) {
    const nKnown = [...op.known.values()].reduce((n, d) => n + d.length, 0);
    total.cases += op.cases;
    total.compared += op.compared;
    total.unknown += op.unknown.length;
    total.known += nKnown;
    console.log(`${name}: ${op.cases}, ${op.compared}, ${op.unknown.length + nKnown} (${nKnown})`);
    for (const [k, diffs] of op.known) {
      seen.add(k);
      console.log(`    known, ${diffs.length}: ${k.why}`);
      if (showKnown) examples(diffs);
    }
    if (op.unknown.length > 0) {
      console.log('    UNKNOWN:');
      examples(op.unknown);
    }
  }
  /* groupSum against its reference only, on the inputs of group_sum_edges.js */
  const differ = [];
  for (const args of groupSumEdges) {
    const found = outcome(runtime, 'groupSum', args);
    if (!likeReference(runtime, 'groupSum', args, found, 0)) differ.push({ args, found });
  }
  total.unknown += differ.length;
  console.log(`groupSum (edge inputs): ${groupSumEdges.length} compared, ${differ.length} differ`);
  for (const { args, found } of differ.slice(0, 3)) {
    const reference = outcome(runtime, REFERENCES.groupSum, args);
    console.log(`      args      ${cut(show(args))}`);
    for (const [label, o] of [['reference', reference], ['groupSum ', found]]) {
      console.log(`      ${label} ${cut(o.error === undefined ? show(o.value) : `threw ${o.error}`)}`);
    }
  }
  for (const n of notCovered) console.log(`not covered, ${n}`);
  const stale = KNOWN.filter((k) => !seen.has(k));
  for (const k of stale) console.log(`known difference not observed: ${k.ops}: ${k.why}`);
  console.log(`${operators.size} operators, ${total.cases} cases, ${total.compared} compared, ` +
              `${total.known} known differences, ${total.unknown} unknown differences`);
  process.exitCode = total.unknown > 0 || stale.length > 0 ? 1 : 0;
}

main(process.argv[2], process.argv.includes('--all'));
