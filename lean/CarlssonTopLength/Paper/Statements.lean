-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.CubicSep.Connected
public import CarlssonTopLength.Proofs.CubicSep.Main
public import CarlssonTopLength.Proofs.ExtAlg.Basic
public import CarlssonTopLength.Proofs.ExtAlg.Witnesses
public import CarlssonTopLength.Proofs.IsotropicLift.Main
public import CarlssonTopLength.Proofs.PencilVolume.Main
public import CarlssonTopLength.Proofs.TwoVolumes.Main

@[expose] public section

/-!
# Formalized Statements for *For Top-Length and Volume-Form Criteria, Carlsson's (1986) Rank Conjecture Holds* (v2)

Every statement below matches the numbered theorem, lemma, or remark in version 2 of the paper
verbatim, using only standard Mathlib definitions (no external axioms and no unproved
intermediate steps of the paper assumed as hypotheses).
-/

namespace CarlssonTopLength.Paper

/-- **Lemma 8.1 (`cub:count:connected`).** For any field `K` and any nonempty finite set `S`
of nonzero vectors in `K^d` forming a single quadratic component, `2 * r₁(S) - 1 ≤ r₂(S)`. -/
theorem lemma_8_1_cubic_count_connected {K : Type*} [Field K] {d : ℕ} [DecidableEq (Fin d → K)]
    (S : Finset (Fin d → K))
    (hne0 : ∀ v ∈ S, v ≠ 0)
    (hconn : IsQuadConnected K S) :
    2 * r1 K S - 1 ≤ r2 K S :=
  CarlssonTopLength.cubic_count_connected S hne0 hconn

/-- **Theorem 8.2 (`cub:count:main`).** Let `S` consist of one representative per line of a
nonempty set of distinct lines spanning `𝔽₃^d`. If no homogeneous cubic over `𝔽₃` is nonzero
on exactly one member of `S`, then `|S| ≥ 3d`. -/
theorem theorem_8_2_cubic_separation {d : ℕ} (S : Finset (Fin d → ZMod 3))
    (hS : IsSpanningLineSet (ZMod 3) S)
    (hnosep : HasNoCubicSeparator (ZMod 3) S) :
    3 * d ≤ S.card :=
  CarlssonTopLength.cubic_separation_bound S hS hnosep

/-- **Section 8.1 Sharpness Remark.** The nine points `(1, x, y)` (`x, y ∈ 𝔽₃`) in `𝔽₃³`
form a spanning set of distinct lines with no isolating homogeneous cubic and cardinality `9 = 3·3`. -/
theorem remark_8_1_sharpness :
    IsSpanningLineSet (ZMod 3) sharpNinePoints ∧
    HasNoCubicSeparator (ZMod 3) sharpNinePoints ∧
    sharpNinePoints.card = 3 * 3 :=
  CarlssonTopLength.sharpNinePoints_witness

/-- **Lemma 5.1 (`five:quad:small`, dimension lower bound).** Over a field of char ≠ 2, an
effective alternating `l`-form `α` with an isotropic subspace `K` of dimension `k₀ ≥ 5` and
`dim (V / K) = l` satisfies `dim M(α) ≥ 2^(l + 1) - 2^(l + 1 - k₀)`. -/
theorem lemma_5_1_five_quad_small {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {l k₀ : ℕ} (α : V [⋀^Fin l]→ₗ[k] k) (hα : α ≠ 0) (heff : IsEffective α)
    (K : Submodule k V) (hiso : IsIsotropic α K)
    (hk₀ : Module.finrank k K = k₀) (hk5 : 5 ≤ k₀)
    (hA : Module.finrank k (V ⧸ K) = l) :
    2 ^ (l + 1) ≤ Module.finrank k (SingleFormAlgebra α) + 2 ^ (l + 1 - k₀) :=
  CarlssonTopLength.five_quad_small_dim h2 α hα heff K hiso hk₀ hk5 hA

/-- **Lemma 5.2 (`five:quad:lift`).** Over a field of char ≠ 2, an effective alternating
`(l + 1)`-form `τ` with `dim M(τ) < 2^(l + 2)` whose contraction `α = ι_z τ` has an isotropic
subspace `K ≥ ker(ι α)` of quotient dimension `≥ 5` and codimension `l` admits an isotropic
3-space in `V`. -/
theorem lemma_5_2_five_quad_lift {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {l : ℕ} (τ : V [⋀^Fin (l + 1)]→ₗ[k] k) (hτ : τ ≠ 0) (heff : IsEffective τ)
    (hsmall : Module.finrank k (SingleFormAlgebra τ) < 2 ^ (l + 2))
    (z : V) (K : Submodule k V)
    (hker : contractionKer (AlternatingMap.curryLeft τ z) ≤ K)
    (hiso : IsIsotropic (AlternatingMap.curryLeft τ z) K)
    (hk5 : 5 + Module.finrank k (contractionKer (AlternatingMap.curryLeft τ z)) ≤ Module.finrank k K)
    (hA : Module.finrank k (V ⧸ K) = l) :
    ∃ Y : Submodule k V, IsIsotropic τ Y ∧ Module.finrank k Y = 3 :=
  CarlssonTopLength.five_quad_lift h2 τ hτ heff hsmall z K hker hiso hk5 hA

/-- **Theorem 6.1 (`volf:classify:main`).** Over an algebraically closed field of char ≠ 2, a
nonzero effective alternating `s`-form `τ` on `D` with `dim M(τ) < 2^(s + 1)`, `dim D = s + b`
(`b ≥ 6`), and no isotropic 3-space decomposes uniquely (up to interchange) as the sum of two
volume forms on quotients with trivially intersecting kernels. -/
theorem theorem_6_1_classify_two_volumes {k : Type*} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D]
    {s b : ℕ} (hb : 6 ≤ b) (hdim : Module.finrank k D = s + b)
    (τ : D [⋀^Fin s]→ₗ[k] k) (hτ : τ ≠ 0) (heff : IsEffective τ)
    (hsmall : Module.finrank k (SingleFormAlgebra τ) < 2 ^ (s + 1))
    (hnoiso : ¬ ∃ Y : Submodule k D, IsIsotropic τ Y ∧ Module.finrank k Y = 3) :
    ∃ ω₁ ω₂ : D [⋀^Fin s]→ₗ[k] k,
      IsVolumeForm ω₁ ∧ IsVolumeForm ω₂ ∧
      τ = ω₁ + ω₂ ∧
      contractionKer ω₁ ⊓ contractionKer ω₂ = ⊥ ∧
      ∀ η₁ η₂ : D [⋀^Fin s]→ₗ[k] k,
        IsVolumeForm η₁ → IsVolumeForm η₂ → τ = η₁ + η₂ →
        (η₁ = ω₁ ∧ η₂ = ω₂) ∨ (η₁ = ω₂ ∧ η₂ = ω₁) :=
  CarlssonTopLength.classify_two_volumes h2 hb hdim τ hτ heff hsmall hnoiso

/-- **Theorem 9.1 (`pen:pencil:volume`).** Over an algebraically closed field of char ≠ 2, any
two-dimensional space `T` of alternating `s`-forms (`s ≥ 1`) whose exterior quotient algebra has
total dimension `< 2^(s + 1)` contains a decomposable volume form on a quotient. -/
theorem theorem_9_1_pencil_contains_volume {k : Type*} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {s : ℕ} (hs : 1 ≤ s)
    (T : Submodule k (V [⋀^Fin s]→ₗ[k] k))
    (hT : Module.finrank k T = 2)
    (hsmall : Module.finrank k (FormAlgebra T) < 2 ^ (s + 1)) :
    ∃ τ ∈ T, IsVolumeForm τ :=
  CarlssonTopLength.pencil_contains_volume h2 hs T hT hsmall

end CarlssonTopLength.Paper
