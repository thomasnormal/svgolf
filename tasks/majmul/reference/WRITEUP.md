# Passing references from the all-input probability-bound checker

These are comparison points whose checker-owned all-input upper bounds pass both requirements.
The checker reports a sound interval for every input.

- **par** uses 435 uniform `MAJ9` gates and no flag logic. Its omitted flag is the fixed clear pair
  `(0,1)`. It costs 3,915 and has depth 19. This is the plain noise-reduction baseline.
- **simple_flagged** uses a regular dual-rail array and a monotone collector. It costs 3,966 and
  demonstrates the intended “correct or flagged” construction.
- **dadda_maj5_hybrid** is a no-flag Dadda/MAJ5 hybrid costing 3,621. Its product bundles vote the
  compressed partial products; the omitted flag is the fixed clear pair.
- **balanced_maj5_array** is the lowest-cost passing reference, a balanced MAJ5 construction costing
  2,622. Its product bundles vote redundant partial products and its dual-rail collector flags disagreement.
- **positive_n_32** is an independently checked MAJ3/MAJ9 Dadda-style array costing 2,580 at depth 24.
  It uses 359 MAJ3 gates and 167 MAJ9 gates; its all-input bounds are below both task limits.

The probability-bound table in `VERDICTS.md` records all ten reviewed designs. The six lower-cost
examples that fail are named under `tests/failing/`, with the missed requirement recorded there.

`gen.py` emits the exact checked files. The checker in this task does not import the trial scorer;
it recomputes gate margins and probabilities itself using `erfc`, and its residual is always added
as an upper bound. In particular, a Monte-Carlo estimate can never turn one of these rows into a
pass.
