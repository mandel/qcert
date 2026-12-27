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

/* JavaScript runtime for core operators */

/* Utilities */
function boxColl(v, len) {
  len = (typeof len !== 'undefined') ?  len : v.length;
  return { '$coll': v, '$length': len };
}
function unboxColl(v) {
  return v['$coll'];
}
function isBoxColl(obj) {
  return (Object.prototype.hasOwnProperty.call(obj,'$coll') &&
          Object.prototype.hasOwnProperty.call(obj,'$length'));
}
function collLength(v) {
  return v['$length'];
}
function boxLeft(v) {
  return { '$left' : v };
}
function unboxLeft(v) {
  return v['$left'];
}
function isLeft(v) {
  return Object.prototype.hasOwnProperty.call(v,'$left');
}
function boxRight(v) {
  return { '$right' : v };
}
function unboxRight(v) {
  return v['$right'];
}
function isRight(v) {
  return Object.prototype.hasOwnProperty.call(v,'$right');
}
function sub_brand(b1,b2) {
  let bsub = null;
  let bsup = null;
  const inheritanceUnbox = isBoxColl(inheritance) ? unboxColl(inheritance) : inheritance;
  const length = inheritanceUnbox.length;
  for (let i = 0; i < length; i=i+1) {
    bsub = inheritanceUnbox[i].sub;
    bsup = inheritanceUnbox[i].sup;
    if ((b1 === bsub) && (b2 === bsup)) { return true; }
  }
  return false;
}
// from: https://developer.mozilla.org/en-US/docs/Web/JavaScript/Guide/Regular_Expressions?redirectlocale=en-US&redirectslug=JavaScript%2FGuide%2FRegular_Expressions
function escapeRegExp(string){
  return string.replace(/([.*+?^=!:${}()|\[\]\/\\])/g, '\\$1');
}

/* Generic */
function equal(v1, v2) {
  return compare(v1, v2) === 0;
}
function compare(v1, v2) {
  const t1 = typeof v1;
  const t2 = typeof v2;
  /* Short path for two primitive values of one type, as at the end below */
  if (t1 === t2 && t1 !== 'object') {
    return v1 === v2 ? 0 : v1 < v2 ? -1 : +1;
  }
  if (t1 === 'object' && v1 !== null) {
    if (isBoxColl(v1)) {
	    v1 = unboxColl(v1).slice(0, collLength(v1));
	  }
  };
  if (t2 === 'object' && v2 !== null) {
    if (isBoxColl(v2)) {
	    v2 = unboxColl(v2).slice(0, collLength(v2));
	  }
  }
  if (t1 != t2) {
    return t1 < t2 ? -1 : +1;
  }
  const a1 = {}.toString.apply(v1);
  const a2 = {}.toString.apply(v2);
  if (a1 != a2) {
    return a1 < a2 ? -1 : +1;
  }
  if (a1 === '[object Array]') {
    v1 = v1.slice(); /* Sorting in place leads to inconsistencies, notably as it re-orders the input WM in the middle of processing */
    v2 = v2.slice(); /* So we do the sort/compare on a clone of the original array */
    v1.sort(compare);
    v2.sort(compare);
  }
  if (t1 === 'object') {
    const fields1 = [];
    const fields2 = [];
    for (const f1 in v1) { fields1.push(f1); }
    for (const f2 in v2) { fields2.push(f2); }
    fields1.sort(compare);
    fields2.sort(compare);
    /* Lexicographic on the sorted (field, value) pairs, then on the number
       of fields: a total order, so that sorting and the merges of bminus
       and bmin are consistent when the field sets differ (e.g. {$left: x}
       and {$right: y}). */
    const n = Math.min(fields1.length, fields2.length);
    for (let i = 0; i < n; i=i+1) {
      const kc = compare(fields1[i], fields2[i]);
      if (kc != 0) {
        return kc;
      }
      const fc = compare(v1[fields1[i]], v2[fields2[i]]);
      if (fc != 0) {
        return fc;
      }
    }
    return compare(fields1.length, fields2.length);
  }
  if (v1 != v2) {
    return v1 < v2 ? -1 : +1;
  }
  return 0;
}

/* Record */
function recConcat(r1, r2) {
  const result = { };
  for (const key2 in r2) {
    result[key2] = r2[key2];
  }
  for (const key1 in r1) {
    if (!(Object.prototype.hasOwnProperty.call(r2,key1))) {
      result[key1] = r1[key1];
    }
  }
  return result;
}
function recMerge(r1, r2) {
  const result = { };
  for (const key1 in r1) {
    result[key1] = r1[key1];
  }
  for (const key2 in r2) {
    if (Object.prototype.hasOwnProperty.call(r1,key2)) {
      if (!equal(r1[key2], r2[key2])) {
        return [ ];
      }
    } else {
      result[key2] = r2[key2];
    }
  }
  return [ result ];
}
function recRemove(r, f) {
  const result = { };
  for (let key in r) {
    if (key != f) {
      result[key] = r[key];
    }
  }
  return result;
}
function recProject(r1, p2) {
  const result = { };
  for (let key1 in r1) {
    if (!(p2.indexOf(key1) === -1)) {
      result[key1] = r1[key1];
    }
  }
  return result;
}
function recDot(receiver, member) {
  if (typeof receiver === 'object' && Object.prototype.hasOwnProperty.call(receiver,member)) {
    return receiver[member];
  }
  throw new Error('TypeError: recDot called on non-record');
}

/* Array */
function array(...args) {
  return boxColl(Array.of(...args));
}
function arrayLength(v) {
  return BigInt(v.$length);
}
function arrayPush(v1,v2) {
  const content1 = unboxColl(v1);
  if (content1.length !== collLength(v1)) {
	  content1 = content1.slice(0, collLength(length));
  }
  content1.push(v2);
  return boxColl(content1);
}
function arrayAccess(v1,v2) {
  const content1 = unboxColl(v1);
  return content1[v2];
}

/* Sum */
function either(v) {
  if (typeof v === 'object') {
    if (isLeft(v)) {
      return true;
    } else if (isRight(v)) {
      return false;
    } else {
      throw new Error('TypeError: either called on non-sum');
    }
  }
  throw new Error('TypeError: either called on non-sum');
}
function getLeft(v) {
  if (typeof v === 'object' && isLeft(v)) {
    return unboxLeft(v);
  }
  throw new Error('TypeError: getLeft called on non-sum');
}
function getRight(v) {
  if (typeof v === 'object' && isRight(v)) {
    return unboxRight(v);
  }
  throw new Error('TypeError: getRight called on non-sum');
}

/* Brand */
function unbrand(v) {
  if (typeof v === 'object' && Object.prototype.hasOwnProperty.call(v,'$class') && Object.prototype.hasOwnProperty.call(v,'$data')) {
    return v.$data;
  }
  throw new Error('TypeError: unbrand called on non-object');
}
function cast(brands,v) {
  const brandsUnbox = isBoxColl(brands) ? unboxColl(brands) : brands;
  const type = isBoxColl(v.$class) ? unboxColl(v.$class) : v.$class;
  if (brandsUnbox.length === 1 && brandsUnbox[0] === 'Any') { /* cast to top of inheritance is built-in */
    return boxLeft(v);
  }
  brands:
  for (const i in brandsUnbox) {
    const b = brandsUnbox[i];
    for (const j in type) {
      const t = type[j];
      if (equal(t,b) || sub_brand(t,b)) {
        continue brands;
      }
    }
    /* the brand b does not appear in the type, so the cast fails */
    return boxRight(null);
  }
  /* All brands appear in the type, so the cast succeeds */
  return boxLeft(v);
}

/* Collection */
function iterColl(b, f) {
  const content = unboxColl(b);
  for (let i = 0; i < collLength(b); i=i+1) {
	  f(content[i]);
  }
}
/* distinct comparing all pairs, for values without a key.  It keeps the last
 * occurrence of each value. */
function distinctScan(b) {
  const result = [ ];
  const content = unboxColl(b);
  for (let i = 0; i < collLength(b); i=i+1) {
    const v = content[i];
    let dup = false;
    for (let j = i+1; j < collLength(b); j=j+1) {
      if (equal(v,content[j])) { dup = true; break; }
    }
    if (!(dup)) { result.push(v); } else { dup = false; }
  }
  return boxColl(result);
}
/* distinctScan with a table from keys to positions */
function distinct(b) {
  const content = unboxColl(b);
  const length = collLength(b);
  const keys = valueKeys(content, length);
  if (keys === null) {
    return distinctScan(b);
  }
  const last = new Map();
  for (let i = 0; i < length; i=i+1) {
    last.set(keys[i], i);
  }
  const result = [ ];
  for (let i = 0; i < length; i=i+1) {
    if (last.get(keys[i]) === i) { result.push(content[i]); }
  }
  return boxColl(result);
}
function singleton(v) {
  const content = unboxColl(v);
  if (collLength(v) === 1) {
    return boxLeft(content[0]);
  } else {
    return boxRight(null); /* Not a singleton */
  }
}
function flatten(aOuter) {
  const result = [ ];
  const aOuterContent = unboxColl(aOuter);
  const nOuter = collLength(aOuter);
  for (let iOuter = 0; iOuter < nOuter; iOuter = iOuter+1) {
    const aInner = aOuterContent[iOuter];
    const aInnerContent = unboxColl(aInner);
    const nInner = collLength(aInner);
    for (let iInner = 0; iInner < nInner; iInner = iInner+1) {
      result.push(aInnerContent[iInner]);
    }
  }
  return boxColl(result);
}
function union(b1, b2) {
  let content1 = unboxColl(b1);
  let content2 = unboxColl(b2);
  if (content1.length !== collLength(b1)) {
	  content1 = content1.slice(0, collLength(b1));
  }
  const length2 = collLength(b2);
  for (let i = 0; i < length2; i=i+1) {
    content1.push(content2[i]);
  }
  return boxColl(content1);
}
function minus(b1, b2) {
  const result = [ ];
  const v1 = unboxColl(b1).slice(0, collLength(b1));
  const v2 = unboxColl(b2).slice(0, collLength(b2));
  v1.sort(compare);
  v2.sort(compare);
  let i2 = 0;
  const length2 = v2.length;
  for (let i1 = 0; i1 < v1.length; i1=i1+1) {
    while ((i2 < length2) && (compare(v1[i1],v2[i2]) === 1)) {
      i2 = i2+1;
    }
    if (i2 < length2) {
      if (compare(v1[i1],v2[i2]) === (-1)) { result.push(v1[i1]); } else { i2=i2+1; }
    } else {
      result.push(v1[i1]);
    }
  }
  return boxColl(result);
}
function min(b1, b2) {
  const result = [ ];
  const v1 = unboxColl(b1).slice(0, collLength(b1));
  const v2 = unboxColl(b2).slice(0, collLength(b2));
  v1.sort(compare);
  v2.sort(compare);
  let i2 = 0;
  const length2=v2.length;
  for (let i1 = 0; i1 < v1.length; i1=i1+1) {
    while ((i2 < length2) && (compare(v1[i1],v2[i2]) === 1)) {
      i2=i2+1;
    }
    if (i2 < length2) {
      if (compare(v1[i1],v2[i2]) === 0) { result.push(v1[i1]); i2=i2+1; }
    }
  }
  return boxColl(result);
}
function max(b1, b2) {
  const result = [ ];
  const v1 = unboxColl(b1).slice(0, collLength(b1));
  const v2 = unboxColl(b2).slice(0, collLength(b2));
  v1.sort(compare);
  v2.sort(compare);
  let i2 = 0;
  const length2 = v2.length;
  for (let i1 = 0; i1 < v1.length; i1=i1+1) {
    while ((i2 < length2) && (compare(v1[i1],v2[i2]) === 1)) {
      result.push(v2[i2]); i2=i2+1;
    }
    if (i2 < length2) {
      if (compare(v1[i1],v2[i2]) === 0) i2=i2+1;
    }
    result.push(v1[i1]);
  }
  while (i2 < length2) { result.push(v2[i2]); i2 = i2+1; }
  return boxColl(result);
}
function nth(b1, n) {
  const index = n;
  const content = unboxColl(b1);
  if (0 <= index && index < collLength(b1)) {
    return boxLeft(content[index]);
  } else {
    return boxRight(null);
  }
}
function count(v) {
  return arrayLength(v);
}
function containsScan(v, b) {
  const content = unboxColl(b);
  for (let i = 0; i < collLength(b); i=i+1) {
    if (equal(v, content[i])) {
      return true;
    }
  }
  return false;
}
/* The elements of the bag b whose field s is equal to v */
function bagLookupFilter(b, s, v) {
  const result = [ ];
  const content = unboxColl(b);
  for (let i = 0; i < collLength(b); i=i+1) {
    if (equal(recDot(content[i], s), v)) {
      result.push(content[i]);
    }
  }
  return boxColl(result);
}
/* bagLookup is bagLookupFilter with an index, for repeated lookups, and
 * contains is containsScan with one, for repeated tests.  Neither indexes an
 * array that it searches only once, such as a bag computed in an outer loop,
 * and both only scan a short bag, without recording anything.
 *
 * An index relies on this: the array of a collection only grows (union and
 * arrayPush append to it), and its elements do not change.  So a position below
 * the $length of a collection holds the same value for ever, and what has been
 * indexed stays true.  A caller of compiled code must therefore not modify an
 * input (the array, or the records in it) between two executions.
 */
/* array -> field or bagElements -> index, or null when that field has been looked
 * up once (by bagLookup), or the elements tested once (by contains).  An array
 * that contains has tested once, and nothing else has searched, maps to null.
 * Only the searches of bags that are not short are recorded: an array that grows
 * starts being recorded then. */
const bagIndexes = new WeakMap();
const bagElements = Symbol('elements'); /* the index of contains, not a field */
const containsIndexLength = 8; /* contains only scans a shorter bag: cheaper than an index */
const bagLookupIndexLength = 8; /* bagLookup only scans a shorter bag: cheaper than an index */
function bagFields(content) {
  let fields = bagIndexes.get(content);
  if (!fields) {
    const tested = fields === null;
    fields = new Map();
    if (tested) { fields.set(bagElements, null); }
    bagIndexes.set(content, fields);
  }
  return fields;
}

/* The values that are indexed are the simple ones: a bigint, a string, a
 * boolean, a number other than NaN, and $left or $right of one of those.  If v
 * is simple and equal(x, v), then x is simple too, with the same kind and value
 * (Map does not distinguish -0 from 0, as equal).  So an element whose field is
 * not simple is not in the index, and is not equal to any simple v.
 * Returns null when v is not simple. */
function simpleKey(v) {
  let kind = 'plain';
  if (typeof v === 'object' && v !== null) {
    const fields = Object.keys(v);
    if (fields.length !== 1 || (fields[0] !== '$left' && fields[0] !== '$right')) {
      return null;
    }
    kind = fields[0];
    v = v[kind];
  }
  const t = typeof v;
  if (t === 'bigint' || t === 'string' || t === 'boolean' || (t === 'number' && !Number.isNaN(v))) {
    return { kind: kind, value: v };
  }
  return null;
}
/* The key of a value: a string such that two values have the same key exactly
 * when they are equal.  The values with a key are null, the simple ones above,
 * and the records (such as $left, $right and dates) of values with a key.
 * Returns null for any other value: NaN, a collection or an array, undefined.
 * A value equal to one with a key has a key.
 *
 * As equal, a record does not depend on the order of its fields.  Each part of
 * the key says where it ends (a number by ";", a string or a field name by its
 * length, a record by "}"), so that two different values have different keys. */
function valueKey(v) {
  if (v === null) {
    return 'n';
  }
  if (typeof v === 'object') {
    if ({}.toString.apply(v) !== '[object Object]' || isBoxColl(v)) {
      return null;
    }
    const names = [ ];
    for (const name in v) { names.push(name); } /* the fields that compare sees */
    names.sort();
    let key = '{';
    for (const name of names) {
      const k = valueKey(v[name]);
      if (k === null) {
        return null;
      }
      key += name.length + ':' + name + k;
    }
    return key + '}';
  }
  const simple = simpleKey(v);
  if (simple === null) {
    return null;
  }
  switch (typeof v) {
  case 'bigint': return 'i' + v + ';';
  case 'number': return 'f' + v + ';'; /* -0 is written as 0 */
  case 'string': return 's' + v.length + ':' + v;
  default: return v ? 'T' : 'F';
  }
}
/* The keys of the first `length` elements of an array, or null when one of them
 * has no key. */
function valueKeys(content, length) {
  const keys = [ ];
  for (let i = 0; i < length; i=i+1) {
    const k = valueKey(content[i]);
    if (k === null) {
      return null;
    }
    keys.push(k);
  }
  return keys;
}
/* The index of the field s of an array: for each kind, a map from a value to the
 * positions, in ascending order, among the first `indexed` ones.  Returns null
 * the first time, which it only records. */
function bagIndex(content, s) {
  const fields = bagFields(content);
  let index = fields.get(s);
  if (index === undefined) {
    fields.set(s, null);
    return null;
  }
  if (index === null) {
    index = { indexed: 0, plain: new Map(), $left: new Map(), $right: new Map() };
    fields.set(s, index);
  }
  return index;
}
/* A bag shorter than bagLookupIndexLength is only scanned. */
function bagLookup(b, s, v) {
  const content = unboxColl(b);
  const length = collLength(b);
  if (!Array.isArray(content) || length < bagLookupIndexLength) {
    return bagLookupFilter(b, s, v);
  }
  const key = simpleKey(v);
  if (key === null) {
    return bagLookupFilter(b, s, v);
  }
  const index = bagIndex(content, s);
  if (index === null) {
    return bagLookupFilter(b, s, v);
  }
  /* Index the positions of b that are not yet.  As the filter, recDot throws on
     an element that is not a record with the field. */
  while (index.indexed < length) {
    const k = simpleKey(recDot(content[index.indexed], s));
    if (k !== null) {
      const positions = index[k.kind].get(k.value);
      if (positions === undefined) {
        index[k.kind].set(k.value, [ index.indexed ]);
      } else {
        positions.push(index.indexed);
      }
    }
    index.indexed = index.indexed + 1;
  }
  const result = [ ];
  for (const i of index[key.kind].get(key.value) || [ ]) {
    if (i >= length) { break; } /* added to the array after b */
    result.push(content[i]);
  }
  return boxColl(result);
}
/* A bag shorter than containsIndexLength is only scanned.  The first test of an
 * array by a longer bag scans it, and only records that it was tested: an array
 * tested once is not indexed.  The index of the following tests maps the
 * key of an element to its first position, among the first `indexed` ones. */
function contains(v, b) {
  const content = unboxColl(b);
  if (!Array.isArray(content) || collLength(b) < containsIndexLength) {
    return containsScan(v, b);
  }
  if (!bagIndexes.has(content)) {
    bagIndexes.set(content, null); /* no Map for an array tested once */
    return containsScan(v, b);
  }
  const fields = bagFields(content);
  let index = fields.get(bagElements);
  if (index === undefined) {
    fields.set(bagElements, null);
    return containsScan(v, b);
  }
  const key = valueKey(v);
  if (key === null) {
    return containsScan(v, b);
  }
  if (index === null) {
    index = { indexed: 0, positions: new Map() };
    fields.set(bagElements, index);
  }
  const length = collLength(b);
  while (index.indexed < length) {
    const k = valueKey(content[index.indexed]);
    if (k === null) {
      return containsScan(v, b); /* the index stops before this element */
    }
    if (!index.positions.has(k)) {
      index.positions.set(k, index.indexed);
    }
    index.indexed = index.indexed + 1;
  }
  const position = index.positions.get(key);
  return position !== undefined && position < length; /* not added after b */
}
function compareOfMultipleCriterias(scl) {
  const criterias = unboxColl(scl);
  return function(a,b) {
    let current_compare = 0;
    for (let i = 0; i < criterias.length; i=i+1) {
      const sc = criterias[i];
      if (Object.prototype.hasOwnProperty.call(sc,'asc')) {
          current_compare = compare(recDot(a,sc['asc']), recDot(b,sc['asc']));
      }
      else if (Object.prototype.hasOwnProperty.call(sc,'desc')) {
        current_compare = -(compare(recDot(a,sc['asc']), recDot(b,sc['asc'])));
      }

      if (current_compare === -1) { return -1; }
      else if (current_compare === 1) { return 1; }
    }
    return current_compare;
  }
}
function sort(scl,b) {
  if (scl.length === 0) { return b; } // Check for no sorting criteria
  const compareFun = compareOfMultipleCriterias(scl);
  /* Sorting in place leads to inconsistencies, notably as it re-orders the input WM in the middle of processing */
  const result = unboxColl(b).slice(0, collLength(b));
  result.sort(compareFun);
  return boxColl(result);
}
function groupByOfKey(l,k,keysf) {
  const result = [ ];
  l.forEach((x) => {
    if (equal(keysf(x),k)) {
      result.push(x);
    }
  });
  return boxColl(result);
}
/* groupByNested comparing all keys, for keys without a key in the sense of
 * valueKey */
function groupByNestedScan(l,keysf) {
  const keys = unboxColl(distinct(boxColl(l.map(keysf))));
  const result = [ ];
  keys.forEach((k) => {
    result.push({ 'keys': k, 'group' : groupByOfKey(l,k,keysf) });
  });
  return result;
}
/* groupByNestedScan in one pass: the groups in the order of the last occurrence
 * of their keys, each with the keys of that occurrence, as distinct does. */
function groupByNested(l,keysf) {
  const keys = l.map(keysf);
  const texts = valueKeys(keys, keys.length);
  if (texts === null) {
    return groupByNestedScan(l,keysf);
  }
  const groups = new Map();
  for (let i = 0; i < l.length; i=i+1) {
    const group = groups.get(texts[i]);
    if (group === undefined) {
      groups.set(texts[i], { last: i, elements: [ l[i] ] });
    } else {
      group.last = i;
      group.elements.push(l[i]);
    }
  }
  const result = [ ];
  for (let i = 0; i < l.length; i=i+1) {
    const group = groups.get(texts[i]);
    if (group.last === i) {
      result.push({ 'keys': keys[i], 'group' : boxColl(group.elements) });
    }
  }
  return result;
}
function groupByWith(nested,g,kl,l) {
  l = unboxColl(l).slice(0, collLength(l));
  kl = unboxColl(kl).slice(0, collLength(kl));
  // g is partition name
  // kl is key list
  // l is input collection of records
  const keysf = function (j) {
    return recProject(j,kl);
  };
  const grouped = nested(l,keysf);
  const result = [ ];
  grouped.forEach((x) => {
    const gRec = {};
    gRec[g] = x.group;
    result.push(recConcat(x.keys, gRec));
  });
  return boxColl(result);
}
function groupBy(g,kl,l) {
  return groupByWith(groupByNested,g,kl,l);
}
function groupByScan(g,kl,l) {
  return groupByWith(groupByNestedScan,g,kl,l);
}
/* The record of a group of groupSum: the key fields, the sums of the fields sl,
 * and the number of rows under the name cn.  On a name used twice, the count
 * wins over a sum, and a sum over a key, as in Rocq. */
function groupSumRecord(cn,keys,sl,sums,n) {
  const sumRec = {};
  for (let j = 0; j < sl.length; j=j+1) {
    sumRec[sl[j]] = sums[j];
  }
  const countRec = {};
  countRec[cn] = BigInt(n);
  return recConcat(recConcat(keys, sumRec), countRec);
}
/* The reference for groupSum: groups by scanning, then sums each field of each
 * group.  cn is the name of the count, kl the key fields, sl the summed fields,
 * l a collection of records. */
function groupSumScan(cn,kl,sl,l) {
  l = unboxColl(l).slice(0, collLength(l));
  kl = unboxColl(kl).slice(0, collLength(kl));
  sl = unboxColl(sl).slice(0, collLength(sl));
  const keysf = (j) => recProject(j,kl);
  const result = groupByNestedScan(l,keysf).map((x) => {
    const rows = unboxColl(x.group);
    const sums = sl.map((s) => rows.reduce((total, row) => total + recDot(row, s), 0n));
    return groupSumRecord(cn, x.keys, sl, sums, rows.length);
  });
  return boxColl(result);
}
/* groupSumScan in one pass, without building the groups: the same groups in the
 * same order as groupByNested.  The key of a row is the concatenation of the keys
 * (valueKey) of its key fields, in the order of kl; each of them says where it
 * ends, so two rows have the same text exactly when their key fields are equal.
 * It leaves to groupSumScan the rows that are not records or lack a key field,
 * the key fields without a key in the sense of valueKey, and the rows without a
 * bigint in a summed field.  It also leaves to it the arguments on which reading
 * a field is not projecting on it: l, kl or sl without an array, a key name that
 * is not a string or is __proto__, and the names $coll and $length together,
 * which make the projection a collection. */
function groupSum(cn,kl,sl,l) {
  const content = unboxColl(l);
  if (!Array.isArray(content)) {
    return groupSumScan(cn,kl,sl,l); /* before reading kl: the same error */
  }
  const length = collLength(l);
  const names = unboxColl(kl).slice(0, collLength(kl));
  const fields = unboxColl(sl).slice(0, collLength(sl));
  if (!Array.isArray(names) || !Array.isArray(fields) ||
      !names.every((name) => typeof name === 'string' && name !== '__proto__') ||
      (names.includes('$coll') && names.includes('$length'))) {
    return groupSumScan(cn,kl,sl,l);
  }
  const groups = new Map();
  for (let i = 0; i < length; i=i+1) {
    const row = content[i];
    if (typeof row !== 'object' || row === null || Array.isArray(row)) {
      return groupSumScan(cn,kl,sl,l);
    }
    let text = '';
    for (let j = 0; j < names.length; j=j+1) {
      if (!Object.prototype.hasOwnProperty.call(row,names[j])) {
        return groupSumScan(cn,kl,sl,l);
      }
      const k = valueKey(row[names[j]]);
      if (k === null) {
        return groupSumScan(cn,kl,sl,l);
      }
      text += k;
    }
    let group = groups.get(text);
    if (group === undefined) {
      group = { last: i, count: 0, sums: fields.map(() => 0n) };
      groups.set(text, group);
    }
    group.last = i;
    group.count = group.count + 1;
    for (let j = 0; j < fields.length; j=j+1) {
      const v = Object.prototype.hasOwnProperty.call(row,fields[j]) ? row[fields[j]] : undefined;
      if (typeof v !== 'bigint') {
        return groupSumScan(cn,kl,sl,l);
      }
      group.sums[j] += v;
    }
  }
  const order = Array.from(groups.values()).sort((a, b) => a.last - b.last);
  return boxColl(order.map((group) =>
    groupSumRecord(cn, recProject(content[group.last], names), fields, group.sums, group.count)));
}

/* String */
function length(v) {
  return BigInt(v.length);
}
function substring(v, start, len) {
  return v.substring(Number(start),Number(len));
}
function substringEnd(v, start) {
  return v.substring(Number(start));
}
function stringJoin(sep, v) {
  const content = unboxColl(v).slice(0, collLength(v));
  return content.join(sep);
}
function like(pat, s) {
  const reg1 = escapeRegExp(pat);
  const reg2 = reg1.replace(/_/g, '.').replace(/%/g, '.*');
  const reg3 = new RegExp(reg2);
  return reg3.test(s);
}

/* Integer */
function natLt(v1, v2) {
  return v1 < v2;
}
function natLe(v1, v2) {
  return v1 <= v2;
}
function natPlus(v1, v2) {
  return v1 + v2;
}
function natMinus(v1, v2) {
  return v1 - v2;
}
function natMult(v1, v2) {
  return v1 * v2;
}
function natDiv(v1, v2) {
  return v1 / v2;
}
function natRem(v1, v2) {
  return v1 % v2;
}
function natAbs(v) {
  return v >= 0n ? v : -v;
}
function natLog2(v) {
  // XXX We likely could do something better
  return BigInt(Math.floor(Math.log2(Number(v)))); // Default Z.log2 is log_inf, biggest integer lower than log2
}
function natSqrt(v) {
  return BigInt(Math.floor(Math.sqrt(Number(v)))); // See Z.sqrt biggest integer lower than sqrt
}
function natMinPair(v1, v2) {
  return v1 < v2 ? v1 : v2;
}
function natMaxPair(v1, v2) {
  return v2 < v1 ? v1 : v2;
}
function natSum(b) {
  const content = unboxColl(b);
  let result = 0n;
  for (let i = 0; i < collLength(b); i=i+1) {
    result += content[i];
  }
  return result;
}
function natMin(b) {
  const content = unboxColl(b);
  let result = collLength(b) > 0 ? content[0] : 0n;
  for (let i = 0; i < collLength(b); i=i+1) {
    if (content[i] < result) {
      result = content[i];
    }
  }
  return result;
}
function natMax(b) {
  const content = unboxColl(b);
  let result = collLength(b) > 0 ? content[0] : 0n;
  for (let i = 0; i < collLength(b); i=i+1) {
    if (content[i] > result) {
      result = content[i];
    }
  }
  return result;
}
function natArithMean(b) {
  const len = collLength(b);
  if (len === 0) {
    return 0n;
  } else {
    return natSum(b)/BigInt(len);
  }
}
function floatOfNat(v) {
  return Number(v);
}

/* Float */
function floatSum(b) {
  const content = unboxColl(b);
  let result = 0;
  for (let i = 0; i < collLength(b); i=i+1) {
    result += content[i];
  }
  return result;
}
function floatArithMean(b) {
  const len = collLength(b);
  if (len === 0) {
    return 0;
  } else {
    return floatSum(b)/len;
  }
}
function floatMin(b) {
  const content = unboxColl(b).slice(0, collLength(b));
  return Math.min.apply(Math,content);
}
function floatMax(b) {
  const content = unboxColl(b).slice(0, collLength(b));
  return Math.max.apply(Math,content);
}
function natOfFloat(v) {
  return boxNat(Math.trunc(v));
}
