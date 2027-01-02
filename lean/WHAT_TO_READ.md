# What to Read — CarlssonTopLength

This guide explains the Lean 4 (`v4.37.1`) partial formalization of the purely algebraic cornerstone theorems from version 2 of *For Top-Length and Volume-Form Criteria, Carlsson's (1986) Rank Conjecture Holds* (Zenodo `25846505`).

## Key Files

- `CarlssonTopLength/Defs.lean`: All definitions used in the top-level formal statements (`vecTensor2`, `vecTensor3`, `r1`, `r2`, `IsMinDepQuad`, `QuadRel`, `IsQuadConnected`, `IsSpanningLineSet`, `HasNoCubicSeparator`, `sharpNinePoints`, `formEval`, `formIdealSubmodule`, `FormAlgebra`, `SingleFormAlgebra`, `contractionKer`, `commonContractionKer`, `IsEffective`, `IsIsotropic`, `wedgeLinearForms`, `IsVolumeForm`).
- `CarlssonTopLength/Paper/Statements.lean`: Top-level statements matching version 2 of the paper verbatim:
  - `lemma_8_1_cubic_count_connected` (Lemma 8.1, `cub:count:connected`)
  - `theorem_8_2_cubic_separation` (Theorem 8.2, `cub:count:main`)
  - `remark_8_1_sharpness` (Section 8.1 sharpness remark, 9 points in `𝔽₃³`)
  - `lemma_5_1_five_quad_small` (Lemma 5.1, `five:quad:small`, dimension lower bound)
  - `lemma_5_2_five_quad_lift` (Lemma 5.2, `five:quad:lift`)
  - `theorem_6_1_classify_two_volumes` (Theorem 6.1, `volf:classify:main`)
  - `theorem_9_1_pencil_contains_volume` (Theorem 9.1, `pen:pencil:volume`)
- `CarlssonTopLength/Proofs/`: Complete zero-`sorry` proofs:
  - `CubicSep/{Connected,Relation,Main}.lean`: Lemma 8.1, Theorem 8.2, and Remark 8.1.
  - `ExtAlg/{Core,ThreeForms,Basic,Witnesses}.lean`: Exterior quotient algebra theory, effective-dimension bound (`dim D ≤ 2s`), and compiled non-vacuous witnesses (`stdVol2`, `stdSymp4`).
  - `IsotropicLift/Main.lean`: Lemmas 5.1 and 5.2.
  - `PencilVolume/Main.lean`: Theorem 9.1 (including generic contraction, Plücker criterion, coordinate derivations on quadratic extensions, and descent).
  - `TwoVolumes/Main.lean`: Theorem 6.1 (including maximal-rank contraction, quotient isotropic-3-space exclusion, eigenvalue splitting, lifting, and uniqueness).

## Scope, Assumptions, and Checks

- All seven exported statements are proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero unproved paper steps assumed as hypotheses.
- All topological, equivariant cochain-filtration, subgroup-transfer, sign-homology, operad-correction, and Part III character-projection results of version 2 are explicitly marked `NOT_FORMALIZED` in `CLAIM_MAP.tsv`.
- Verified with `lake build` on Lean `v4.37.1`, `#print axioms`, and `nanoda_bin` on all seven exported statements.
