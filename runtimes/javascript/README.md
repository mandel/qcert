# JavaScript Runtime for Q*cert

This is a Node.js package for runtime support of the Q*cert JavaScript backend.

- ./runtime contains the JavaScript runtime
- ./lib contains a simple execution API for compiled queries

## Differential test

`test/` compares the runtime operators with the ones defined in Rocq
(`EJsonRuntimeOperators.v`): `gen.ml`, linked with the extracted OCaml code,
draws arguments from a fixed seed and computes the expected results, and
`check.js` runs the runtime on them.  Once Q\*cert is built, from the root:

```
dune test runtimes/javascript/test
```

It is part of `make test`.  It fails on a difference that is not in the list
`KNOWN` of `check.js`, and on an entry of that list that no case shows any
more (remove the entry when the difference is fixed).  Examples of the known
differences:

```
node _build/default/runtimes/javascript/test/check.js \
  _build/default/runtimes/javascript/test/cases.jsonl --all
```

`bagLookup` and `contains` keep an index of the arrays they search more than once,
for bags of 8 elements or more (shorter ones are only scanned): the first lookup
of a field, or the first test, only records that it happened.  One call on a
fresh array does not exercise the index.  Some cases are therefore sequences of
calls (`sequence`, `contains_sequence`, `mixed_sequence` and `short_sequence` in
`gen.ml`): lookups, tests of membership, or both, in collections that share an
array, which `union` extends in place between calls, so that the older
collections become prefixes of an array that is partly indexed.  In
`short_sequence` the array grows one element at a time across the length from
which it is indexed.  Every expected result comes from the Rocq operator.

`distinct` and `groupBy` use a table of keys instead of comparing all pairs; the
cases labelled `large` give them bags of a few hundred elements with many
duplicates.  The runtime keeps the version without table or index of these four
operators (`bagLookupFilter`, `containsScan`, `distinctScan`, `groupByScan`).  It
also keeps `groupSumScan`, which builds the groups before summing them, next to
`groupSum`, which sums in one pass.
`check.js` also requires the same result from both, in the same order.  On the
hand-written inputs of `group_sum_edges.js`, mostly outside the domain,
`groupSum` is compared with `groupSumScan` only.

The operators on periods are not covered.
