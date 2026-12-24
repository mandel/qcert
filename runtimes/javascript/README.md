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

The operators on periods are not covered.
