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

/* Hand-written arguments [cn, kl, sl, l] of groupSum, as runtime values, mostly
 * outside its domain or the reach of gen.ml.  check.js compares groupSum with
 * groupSumScan on them, not with Rocq: on some of them the reference itself
 * differs from Rocq, as groupByScan does. */

'use strict';

const coll = (content, length = content.length) => ({ $coll: content, $length: length });
/* JSON.parse, unlike a literal, makes __proto__ a field */
const proto = (n) => Object.assign(JSON.parse(`{"__proto__":${n}}`), { c: 1n });

const cases = [];
const add = (kl, sl, l) => cases.push(['n', coll(kl), coll(sl), l]);

/* One row of each kind between two ordinary ones */
const row = { a: 1n, c: 2n };
const rows = [
  null, 5, 'x', true, undefined, [1n], coll([]), /* not records */
  {}, { c: 1n },                                 /* a missing key field */
  { a: undefined, c: 1n }, { a: NaN, c: 1n }, { a: coll([]), c: 1n }, /* no key */
  { a: 1n }, { a: 1n, c: 1 }, { a: 1n, c: '1' }, /* the summed field */
];
for (const x of rows) {
  for (const kl of [[], ['a'], ['a', 'a'], ['length']]) {
    for (const sl of [[], ['c']]) add(kl, sl, coll([row, x, row]));
  }
}

/* Arguments that are not collections */
for (const x of [null, {}, 5, 'ab', coll('ab', 2)]) {
  cases.push(['n', coll(['a']), coll(['c']), x]);
  cases.push(['n', x, coll(['c']), coll([row])]);
  cases.push(['n', coll(['a']), x, coll([row])]);
  cases.push(['n', coll(['a']), x, coll([])]);
  cases.push(['n', null, coll(['c']), x]);
}

/* The empty collection, and arrays longer or shorter than $length */
for (const kl of [[], ['a']]) add(kl, ['c'], coll([]));
add(['a'], ['c'], coll([row, row, null], 2));
add(['a'], ['c'], coll([row], 3));

/* Arrays as rows, all with the key field */
add(['length'], [], coll([[1n], [1n, 2n]]));
add(['0'], [], coll([[1n], [2n], [1n]]));

/* Names that do not project as they read */
add(['__proto__'], ['c'], coll([proto(1), proto(2)]));
add(['$coll', '$length'], [], coll([{ $coll: 'abc', $length: 1 }, { $coll: 'abd', $length: 1 }]));
add(['$coll'], [], coll([{ $coll: 'abc' }, { $coll: 'abd' }]));
add([1], [], coll([{ 1: 1n }, { 1: 2n }]));

/* Interleaved groups: ordered by their last rows */
add(['a'], ['c'], coll([1n, 2n, 1n, 3n, 2n, 1n, 3n].map((a, i) => ({ a, c: BigInt(i) }))));
add(['a'], ['c'], coll([{ a: 1n, c: 1n }, { a: 2n, c: 2n }, { a: 1n, c: 3n }]));
/* Equal keys written differently: the group keeps the last writing */
add(['a', 'b'], ['c'], coll([{ a: 1n, b: 2n, c: 1n }, { b: 2n, a: 1n, c: 1n }]));
add(['a'], ['c'], coll([{ a: { x: 1n, y: 2n }, c: 1n }, { a: { y: 2n, x: 1n }, c: 1n }]));
add(['a'], ['c'], coll([{ a: -0, c: 1n }, { a: 0, c: 1n }]));

module.exports = cases;
