# Lean 4 Formalization: Algebraic Core of *For Top-Length and Volume-Form Criteria, Carlsson's (1986) Rank Conjecture Holds*

Theorem numbers follow **version 2** of the paper (*For Top-Length and Volume-Form Criteria, Carlsson's (1986) Rank Conjecture Holds*, Zenodo `25846505`).

## Verification Status

- **Lean 4 kernel (`v4.37.1`):** `lake build` succeeds across all 13 modules (`4339` jobs, `0` errors, `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe`).
- **Axiom audit (`#print axioms`):** Every top-level theorem in `CarlssonTopLength/Paper/Statements.lean` depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Independent checker (`nanoda_bin`):** Every top-level theorem exported via `leanexport` passes `nanoda_bin` with permitted axioms `["propext", "Classical.choice", "Quot.sound"]` and `unpermitted_axiom_hard_error: true`.
- **Concrete non-vacuous witnesses:** `CarlssonTopLength/Proofs/ExtAlg/Witnesses.lean` and `remark_8_1_sharpness` compile explicit non-degenerate examples (`stdVol2`, `stdSymp4`, `sharpNinePoints`).

## Scope of This Partial Formalization

Version 2 of the paper spans 34 sections across three parts (315 numbered environments). This partial formalization proves the **purely algebraic cornerstone theorems** of Parts I and II directly on standard Mathlib objects (finite-dimensional vector spaces, multivariate polynomials over `𝔽₃`, alternating multilinear forms, exterior algebras, and algebraically closed fields of characteristic different from two), with **zero external axioms** and **zero unproved steps of the paper assumed as hypotheses**:

1. **Lemma 8.1 (`cub:count:connected`)** — `CarlssonTopLength.Paper.lemma_8_1_cubic_count_connected` (**PROVED**): For any field `K` and any nonempty finite set `S` of nonzero vectors in `K^d` forming a single quadratic tensor component, `2 * r₁(S) - 1 ≤ r₂(S)`.
2. **Theorem 8.2 (`cub:count:main`)** — `CarlssonTopLength.Paper.theorem_8_2_cubic_separation` (**PROVED**): Sharp cubic separation over `𝔽₃`: any spanning set `S` of distinct lines in `𝔽₃^d` with no isolating homogeneous cubic over `𝔽₃` has `|S| ≥ 3d`.
3. **Section 8.1 Sharpness Remark** — `CarlssonTopLength.Paper.remark_8_1_sharpness` (**PROVED**): The nine points `(1, x, y)` in `𝔽₃³` form a spanning set of distinct lines with no isolating homogeneous cubic and cardinality `9 = 3·3`.
4. **Lemma 5.1 (`five:quad:small`, dimension bound)** — `CarlssonTopLength.Paper.lemma_5_1_five_quad_small` (**PROVED**): Over a field of characteristic different from two, an effective alternating `l`-form `α` with an isotropic subspace `K` of dimension `k₀ ≥ 5` and `dim (V / K) = l` satisfies `2^(l + 1) ≤ dim M(α) + 2^(l + 1 - k₀)`.
5. **Lemma 5.2 (`five:quad:lift`)** — `CarlssonTopLength.Paper.lemma_5_2_five_quad_lift` (**PROVED**): Over a field of characteristic different from two, an effective alternating `(l + 1)`-form `τ` with `dim M(τ) < 2^(l + 2)` whose contraction `ι_z τ` admits an isotropic subspace `K ≥ ker(ι α)` with `dim (K / ker(ι α)) ≥ 5` and `dim (V / K) = l` admits an isotropic 3-space for `τ`.
6. **Theorem 6.1 (`volf:classify:main`)** — `CarlssonTopLength.Paper.theorem_6_1_classify_two_volumes` (**PROVED**): Over an algebraically closed field of characteristic different from two, any nonzero effective alternating `s`-form `τ` on `D` with `dim M(τ) < 2^(s + 1)`, `dim D = s + b` (`b ≥ 6`), and no isotropic 3-space decomposes uniquely (up to interchange) as the sum of two volume forms on quotients with trivially intersecting contraction kernels.
7. **Theorem 9.1 (`pen:pencil:volume`)** — `CarlssonTopLength.Paper.theorem_9_1_pencil_contains_volume` (**PROVED**): Over an algebraically closed field of characteristic different from two, any two-dimensional space `T` of alternating `s`-forms (`s ≥ 1`) whose exterior quotient algebra has total dimension `< 2^(s + 1)` contains a decomposable volume form on a quotient.

### Explicitly Not Formalized

All topological, equivariant cochain-filtration, subgroup-transfer, sign-homology, operad-correction, and Part III character-projection theorems of version 2 (Sections 3–4, Subsections 5.2–5.5, Subsections 6.2–6.4, Section 7, Subsections 8.2–8.3, Subsections 9.2–9.3, and Sections 10–34, including the topological Carlsson rank bounds `lift:final:main`, `ratm:final:main`, `five:result:main`, `volf:small:final`, `cub:large:main`, `pen:two:main`, `ram:final:sum`, and the rank-26 / support-surplus-20 bounds of Part III) are **not formalized** in this repository. In Lemma 5.1 (`five:quad:small`), the top-level exported statement is the dimension lower bound `2^(l + 1) ≤ dim M(α) + 2^(l + 1 - k₀)` (the quotient-relation surjections onto degree `l - 1` are proved and used internally inside Lemma 5.2 and not separately exported).

## Assumptions and Rights

- **Zero external axioms:** Only Lean 4's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Zero assumed paper steps:** No intermediate lemma or deduction from the paper is assumed as a hypothesis in any formalized statement.
- **Copyright:** All rights reserved. See `LICENSE` in the repository root.
