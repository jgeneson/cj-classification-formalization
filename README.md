# Lean formalization: classification of finite Carmo–Jones contrary-to-duty models under conditional aggregation

This repository contains a Lean 4 / Mathlib formalization of the main results of the paper

> *A classification of the finite contrary-to-duty models of Carmo and Jones under conditional aggregation* (J. Geneson).

An obligation operator is a map `ob : Finset W → Finset (Finset W)` on a finite set of worlds `W`.
The formalization proves that the operators satisfying the Carmo–Jones conditions 5(a), 5(b),
the weak (conditional) 5(c), 5(d), 5(e) are exactly the zero operator and the operators `obC C`
indexed by subsets `C ⊆ W`.

## Main results

All in namespace `CJClass`.

- `CJClass/Classification.lean`
  - `A5, B5, C5, D5, E5` — the conditions 5(a)–5(e); `C5` is the weak/conditional aggregation axiom.
  - `obC`, `mem_obC` — the operator `obC C`.
  - `theorem classification_iff (ob) : CJ ob ↔ (ob = zeroOp ∨ ∃ C, ob = obC C)` — the classification.
- `CJClass/Count.lean`
  - `theorem card_CJ [Nontrivial W] : Set.ncard {ob | CJ ob} = 2 ^ (Fintype.card W) + 1`
  - `card_CJ_one`, `card_CJ_zero` — the |W| = 1 and |W| = 0 cases.
- `CJClass/Strong.lean`
  - `mem_obC_cases` — bridges `obC` to the paper's two-case definition.
  - `C5strong` — the strong (unrestricted) aggregation axiom 5(c⁺).
  - `obC_C5strong_iff : C5strong (obC C) ↔ (univ \ C).card ≤ 1`
  - `theorem strong_classification` — the strong-aggregation corollary.

## Build

Requires the Lean toolchain pinned in `lean-toolchain` (Lean 4.30.0); `elan` installs it automatically.

```
lake exe cache get   # download the prebuilt Mathlib cache
lake build           # build and check all of CJClass
```

A successful `lake build` means every theorem above is verified by Lean's kernel.

## How to check it is honest

The kernel guarantees each proof is valid *for its stated proposition*, so the only things to
check by hand are the statements and that no proof was faked:

```
grep -rn "sorry\|admit" CJClass/     # should print nothing
grep -rn "axiom" CJClass/            # no custom axioms
lake env lean CJClass/Check.lean     # prints axiom dependencies of the main theorems
```

`CJClass/Check.lean` prints, for each main theorem, the axioms it depends on. The output should be
only `[propext, Classical.choice, Quot.sound]` (Lean/Mathlib's standard axioms) and never
`sorryAx`.

## Versions

- Lean: see `lean-toolchain` (4.30.0)
- Mathlib: pinned in `lake-manifest.json` (v4.30.0)
