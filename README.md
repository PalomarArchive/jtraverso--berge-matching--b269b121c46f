# Berge's theorem and the Tutte–Berge formula in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

This repository formalizes, for finite simple graphs:

1. **Berge's theorem (1957).** A matching `M` is maximum if and only if there is no `M`-augmenting
   path (`BergeTheorem.isMaximum_iff_not_exists_augmenting`).
2. **Weak Tutte–Berge inequality.** For every matching `M` and vertex set `U`,
   `2 |M| + odd(G − U) ≤ |V| + |U|` (`BergeTheorem.two_mul_card_add_le`). Here `odd(G − U)` is
   the number of odd-order connected components of `G − U`, counted as in Mathlib's
   `IsTutteViolator`.
3. **Tutte–Berge formula (Berge 1958).** Some matching `M` and vertex set `U` give equality
   (`BergeTheorem.exists_tutte_berge`). So the maximum size of a matching is
   `min_U (|V| + |U| − odd(G − U)) / 2`.

An `M`-augmenting path is a path between two distinct vertices not covered by `M` whose `i`-th
edge lies in `M` exactly when `i` is odd. Matchings are Mathlib's `Subgraph.IsMatching`.

## Files

- [`Challenge.lean`](Challenge.lean): the audited statements. It imports only Mathlib.
- [`Solution.lean`](Solution.lean) and [`BergeLib/Berge.lean`](BergeLib/Berge.lean): the
  proofs.
- [`comparator.json`](comparator.json): the theorems that are compared.
- [`MATHLIB_DEFINITIONS.md`](MATHLIB_DEFINITIONS.md): verbatim copies of the Mathlib definitions
  used.
- [`formalization.yaml`](formalization.yaml): provenance, sources and process.

## How the proofs go

* **Weak inequality.**
  1. Add one new vertex for each vertex left uncovered by `M`, and make the new vertices adjacent
     to everything.
  2. `M`, together with a matching of each uncovered vertex to its own new vertex, is a perfect
     matching of the enlarged graph.
  3. Mathlib's `not_isTutteViolator_of_isPerfectMatching`, applied to `U` together with all the
     new vertices, gives the bound.
* **Formula.**
  1. Take `U₀` maximising `odd(G − U) − |U|`, and let `d` be that maximum.
  2. Add `d` universal vertices. A parity argument together with the choice of `d` shows that
     the enlarged graph has no Tutte violator.
  3. Mathlib's Tutte theorem then gives a perfect matching. Restricting it to `G` gives a
     matching with `2|M| ≥ |V| − d`, and the weak inequality gives equality.
* **Berge.**
  - If there is an augmenting path, switch the matched and unmatched edges along it. This is an
    induction along the path, and it gives a larger matching.
  - If `M` is not maximum, take a larger matching and induct on its size, removing matched pairs,
    to build an augmenting path.

## Sources

* C. Berge, *Two theorems in graph theory*, Proc. Nat. Acad. Sci. USA 43 (1957) 842–844,
  doi:10.1073/pnas.43.9.842.
* C. Berge, *Sur le couplage maximum d'un graphe*, C. R. Acad. Sci. Paris 247 (1958) 258–259.
* W. T. Tutte, *The factorization of linear graphs*, J. London Math. Soc. 22 (1947) 107–111,
  doi:10.1112/jlms/s1-22.2.107. This is the source of the theorem used, which is already in
  Mathlib.

## Authorship and use of AI

The author chose the results. The statements and proof plans were written with Claude in Claude
Code. Harmonic's Aristotle produced the proofs, which were audited and rebuilt locally. Lean
checks everything mechanically. See `formalization.yaml`.

## Building

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```bash
lake exe cache get
lake build
```
