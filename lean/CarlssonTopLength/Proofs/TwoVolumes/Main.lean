-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.ExtAlg.Basic
public import CarlssonTopLength.Proofs.IsotropicLift.Main
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace CarlssonTopLength

/-!
# Theorem 6.1 (`volf:classify:main`): Classification of Small-Algebra Alternating `s`-Forms

Let `τ` be a nonzero alternating `s`-form on its effective space `D` over an algebraically
closed field of characteristic different from two. Suppose `dim M(τ) < 2^(s + 1)` and
`dim D = s + b` with `b ≥ 6`. If `τ` has no isotropic three-space, then `τ` is the sum of
two volume forms on quotients of `D`, their contraction kernels intersect trivially, and the
two summands are unique up to interchange.
-/

section Helpers

variable {k : Type*} [Field k]

/-! ### Alternating map permutations, contractions, and quotient descent -/

private instance instModuleFiniteAlternating {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {s : ℕ} : Module.Finite k (V [⋀^Fin s]→ₗ[k] k) := by
  have : Module.Finite k (ExteriorAlgebra k V) :=
    Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
  let emb : (V [⋀^Fin s]→ₗ[k] k) →ₗ[k] (ExteriorAlgebra k V →ₗ[k] k) :=
    { toFun := fun τ => formEval τ
      map_add' := fun τ₁ τ₂ => by
        have h : (fun i : ℕ => if hi : i = s then hi ▸ (τ₁ + τ₂) else 0) =
            (fun i : ℕ => if hi : i = s then hi ▸ τ₁ else 0) +
            (fun i : ℕ => if hi : i = s then hi ▸ τ₂ else 0) := by
          ext i v
          by_cases hi : i = s
          · subst hi; simp
          · simp [hi]
        dsimp only [formEval]
        rw [h, map_add]
      map_smul' := fun c τ => by
        ext x
        simp [formEval_smul] }
  have hinj : Function.Injective emb := by
    intro τ₁ τ₂ h
    ext v
    have hv := LinearMap.congr_fun h (ExteriorAlgebra.ιMulti k s v)
    simpa [emb, formEval_ιMulti] using hv
  exact Module.Finite.of_injective emb hinj

private theorem vec_comp_cycleRange_symm {α : Type*} {n : ℕ} (v : Fin (n + 1) → α)
    (r : Fin (n + 1)) :
    v ∘ (Fin.cycleRange r).symm = Fin.cons (v r) (v ∘ r.succAbove) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [Fin.cycleRange_symm_zero]
  · simp [Fin.cycleRange_symm_succ]

private theorem alternating_cons_succAbove {V : Type*} [AddCommGroup V] [Module k V]
    {n : ℕ} (τ : V [⋀^Fin (n + 1)]→ₗ[k] k) (v : Fin (n + 1) → V) (r : Fin (n + 1)) :
    τ (Fin.cons (v r) (v ∘ r.succAbove)) = (-1 : k) ^ (r : ℕ) * τ v := by
  have hinv : (Fin.cycleRange r).symm = (Fin.cycleRange r)⁻¹ := rfl
  rw [← vec_comp_cycleRange_symm, τ.map_perm, hinv, Equiv.Perm.sign_inv, Fin.sign_cycleRange]
  rcases Nat.even_or_odd (r : ℕ) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm]
    have h1 : ((-1 : ℤˣ) ^ (m + m) : ℤˣ) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have h2 : (-1 : k) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    simp [h1, h2]
  · rw [hm]
    have h1 : ((-1 : ℤˣ) ^ (2 * m + 1) : ℤˣ) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have h2 : (-1 : k) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    simp [h1, h2]

private theorem alternating_apply_eq_cons_succAbove {V : Type*} [AddCommGroup V] [Module k V]
    {n : ℕ} (τ : V [⋀^Fin (n + 1)]→ₗ[k] k) (v : Fin (n + 1) → V) (r : Fin (n + 1)) :
    τ v = (-1 : k) ^ (r : ℕ) * τ (Fin.cons (v r) (v ∘ r.succAbove)) := by
  rw [alternating_cons_succAbove, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem curryLeft_swap {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} (τ : V [⋀^Fin (m + 2)]→ₗ[k] k) (u v : V) :
    AlternatingMap.curryLeft (AlternatingMap.curryLeft τ u) v =
      - AlternatingMap.curryLeft (AlternatingMap.curryLeft τ v) u := by
  ext w
  let x : Fin (m + 2) → V := Fin.cons u (Fin.cons v w)
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hswap : x ∘ Equiv.swap (0 : Fin (m + 2)) 1 = Fin.cons v (Fin.cons u w) := by
    ext j
    refine Fin.cases rfl (fun j₁ => Fin.cases rfl (fun j₂ => ?_) j₁) j
    have hne0 : j₂.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have hne1 : j₂.succ.succ ≠ (1 : Fin (m + 2)) := by
      intro h
      exact Fin.succ_ne_zero j₂ (Fin.succ_inj.mp h)
    simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1, x]
  have hperm := τ.map_perm x (Equiv.swap (0 : Fin (m + 2)) 1)
  rw [hswap, Equiv.Perm.sign_swap h01] at hperm
  change τ x = - τ (Fin.cons v (Fin.cons u w))
  have hperm' : τ (Fin.cons v (Fin.cons u w)) = - τ x := by simpa using hperm
  rw [hperm', neg_neg]

private theorem curryLeft_self {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} (τ : V [⋀^Fin (m + 2)]→ₗ[k] k) (u : V) :
    AlternatingMap.curryLeft (AlternatingMap.curryLeft τ u) u = 0 := by
  ext w
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  exact τ.map_eq_zero_of_eq (Fin.cons u (Fin.cons u w)) (i := 0) (j := 1) rfl h01

private theorem isIsotropic_iff_curryLeft₂ {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} (τ : V [⋀^Fin (m + 2)]→ₗ[k] k) (K : Submodule k V) :
    IsIsotropic τ K ↔
      ∀ u ∈ K, ∀ v ∈ K, AlternatingMap.curryLeft (AlternatingMap.curryLeft τ u) v = 0 := by
  constructor
  · intro hiso u hu v hv
    ext w
    have h := hiso u hu v hv (ExteriorAlgebra.ιMulti k m w)
    rw [mul_assoc, formEval_ι_mul, formEval_ι_mul, formEval_ιMulti] at h
    exact h
  · intro h u hu v hv y
    rw [mul_assoc, formEval_ι_mul, formEval_ι_mul, h u hu v hv, formEval_zero]
    rfl

private theorem isIsotropic_mono {V : Type*} [AddCommGroup V] [Module k V]
    {s : ℕ} {τ : V [⋀^Fin s]→ₗ[k] k} {K₁ K₂ : Submodule k V}
    (hle : K₁ ≤ K₂) (hiso : IsIsotropic τ K₂) : IsIsotropic τ K₁ :=
  fun u hu v hv y => hiso u (hle hu) v (hle hv) y

/-- Contracting a fixed alternating `(s + 1)`-form with vectors in `V`. -/
private noncomputable def contractForm {V : Type*} [AddCommGroup V] [Module k V]
    {s : ℕ} (τ : V [⋀^Fin (s + 1)]→ₗ[k] k) :
    V →ₗ[k] (V [⋀^Fin s]→ₗ[k] k) where
  toFun v := AlternatingMap.curryLeft τ v
  map_add' u v := by ext w; simp
  map_smul' c v := by ext w; simp

private theorem ker_contractForm {V : Type*} [AddCommGroup V] [Module k V]
    {s : ℕ} (τ : V [⋀^Fin (s + 1)]→ₗ[k] k) :
    LinearMap.ker (contractForm τ) = contractionKer τ := by
  ext v
  exact (mem_contractionKer_iff_curryLeft τ v).symm

/-- Any alternating `s`-form on a space of finrank `< s` is zero. -/
private theorem alternating_eq_zero_of_finrank_lt {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {s : ℕ} (hlt : Module.finrank k V < s) (τ : V [⋀^Fin s]→ₗ[k] k) :
    τ = 0 := by
  ext v
  by_cases hli : LinearIndependent k v
  · have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  · rw [not_linearIndependent_iff] at hli
    obtain ⟨t, g, hsum, i, hi, hgi⟩ := hli
    have hvi : v i = ∑ j ∈ t.erase i, (- (g i)⁻¹ * g j) • v j := by
      have h1 : g i • v i + ∑ j ∈ t.erase i, g j • v j = 0 := by
        rw [Finset.add_sum_erase t (fun j => g j • v j) hi, hsum]
      have h2 : g i • v i = - ∑ j ∈ t.erase i, g j • v j := eq_neg_of_add_eq_zero_left h1
      have h3 := congrArg ((g i)⁻¹ • ·) h2
      rw [inv_smul_smul₀ hgi, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h3
      refine h3.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [← neg_smul, smul_smul, neg_mul]
    have hupd : v = Function.update v i (∑ j ∈ t.erase i, (- (g i)⁻¹ * g j) • v j) := by
      ext j
      by_cases hj : j = i
      · subst hj; simpa using hvi
      · simp [Function.update_of_ne hj]
    rw [hupd, τ.map_update_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [τ.map_update_smul]
    have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h0 : τ (Function.update v i (v j)) = 0 :=
      τ.map_eq_zero_of_eq _ (by simp [Function.update_of_ne hji.symm]) hji
    rw [h0, smul_zero]

/-- Pullback of an alternating form along a linear map, as a `k`-linear map on forms. -/
private noncomputable def pullFormLinear {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (s : ℕ) (f : V →ₗ[k] W) :
    (W [⋀^Fin s]→ₗ[k] k) →ₗ[k] (V [⋀^Fin s]→ₗ[k] k) where
  toFun η := η.compLinearMap f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem desc_pull_eq_of_le_contractionKer {V : Type*} [AddCommGroup V] [Module k V]
    {s : ℕ} {K : Submodule k V} (σ : (V ⧸ K) →ₗ[k] V) (hσ : K.mkQ.comp σ = LinearMap.id)
    {τ : V [⋀^Fin s]→ₗ[k] k} (hK : K ≤ contractionKer τ) :
    (τ.compLinearMap σ).compLinearMap K.mkQ = τ := by
  ext v
  symm
  apply apply_eq_of_sub_mem_contractionKer τ v (σ ∘ K.mkQ ∘ v)
  intro i
  apply hK
  rw [← Submodule.Quotient.mk_eq_zero]
  change K.mkQ (v i - σ (K.mkQ (v i))) = 0
  have h1 := LinearMap.congr_fun hσ (K.mkQ (v i))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
  rw [map_sub, h1, sub_self]

private theorem alternating_eq_zero_of_finrank_quotient_lt {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] {s : ℕ} {K : Submodule k V}
    {τ : V [⋀^Fin s]→ₗ[k] k} (hK : K ≤ contractionKer τ)
    (hlt : Module.finrank k (V ⧸ K) < s) : τ = 0 := by
  obtain ⟨σ, hσ⟩ := K.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ K)
  rw [← desc_pull_eq_of_le_contractionKer σ hσ hK,
      alternating_eq_zero_of_finrank_lt hlt (τ.compLinearMap σ)]
  ext v; rfl

private theorem formEval_compLinearMap {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {s : ℕ} (f : V →ₗ[k] W) (η : W [⋀^Fin s]→ₗ[k] k)
    (z : ExteriorAlgebra k V) :
    formEval (η.compLinearMap f) z = formEval η (ExteriorAlgebra.map f z) := by
  have hz : z ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
  rw [← ExteriorAlgebra.ιMulti_span k] at hz
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by simp [ha, hb])
    (fun c a _ ha => by simp [ha]) hz
  rintro _ ⟨⟨n, w⟩, rfl⟩
  rw [ExteriorAlgebra.map_apply_ιMulti]
  by_cases hn : n = s
  · subst hn; rw [formEval_ιMulti, formEval_ιMulti]; rfl
  · rw [formEval_ιMulti_of_ne _ hn, formEval_ιMulti_of_ne _ hn]

private theorem exteriorAlgebra_map_surjective {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : V →ₗ[k] W} (hf : Function.Surjective f) :
    Function.Surjective (ExteriorAlgebra.map f) := by
  intro y
  have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k W)) := trivial
  rw [← ExteriorAlgebra.ιMulti_span k] at hy
  refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
    (fun a b _ _ ⟨x, hx⟩ ⟨z, hz⟩ => ⟨x + z, by rw [map_add, hx, hz]⟩)
    (fun c a _ ⟨x, hx⟩ => ⟨c • x, by rw [map_smul, hx]⟩) hy
  rintro _ ⟨⟨n, w⟩, rfl⟩
  choose u hu using fun i => hf (w i)
  refine ⟨ExteriorAlgebra.ιMulti k n u, ?_⟩
  rw [ExteriorAlgebra.map_apply_ιMulti]
  congr 1; funext i; exact hu i

private theorem contractionKer_compLinearMap_of_surjective {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {s : ℕ} {f : V →ₗ[k] W}
    (hf : Function.Surjective f) (η : W [⋀^Fin s]→ₗ[k] k) :
    contractionKer (η.compLinearMap f) = (contractionKer η).comap f := by
  ext v
  simp only [Submodule.mem_comap]
  constructor
  · intro hv y'
    obtain ⟨y, rfl⟩ := exteriorAlgebra_map_surjective hf y'
    have h := hv y
    rw [formEval_compLinearMap, map_mul (ExteriorAlgebra.map f),
        ExteriorAlgebra.map_apply_ι] at h
    exact h
  · intro hv y
    rw [formEval_compLinearMap, map_mul (ExteriorAlgebra.map f),
        ExteriorAlgebra.map_apply_ι]
    exact hv _

private theorem isIsotropic_compLinearMap_comap_of_surjective {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {s : ℕ} {f : V →ₗ[k] W}
    (hf : Function.Surjective f) (η : W [⋀^Fin s]→ₗ[k] k) (U : Submodule k W) :
    IsIsotropic (η.compLinearMap f) (U.comap f) ↔ IsIsotropic η U := by
  constructor
  · intro hiso u' hu' v' hv' y'
    obtain ⟨u, rfl⟩ := hf u'
    obtain ⟨v, rfl⟩ := hf v'
    obtain ⟨y, rfl⟩ := exteriorAlgebra_map_surjective hf y'
    have h := hiso u hu' v hv' y
    simpa [formEval_compLinearMap] using h
  · intro hiso u hu v hv y
    rw [formEval_compLinearMap, map_mul (ExteriorAlgebra.map f),
        map_mul (ExteriorAlgebra.map f),
        ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
    exact hiso (f u) hu (f v) hv _

private theorem isVolumeForm_compLinearMap_of_surjective {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {s : ℕ} {f : V →ₗ[k] W}
    (hf : Function.Surjective f) {η : W [⋀^Fin s]→ₗ[k] k} (hvol : IsVolumeForm η) :
    IsVolumeForm (η.compLinearMap f) := by
  rcases hvol with ⟨hη, φ, rfl⟩
  refine ⟨?_, fun i => (φ i).comp f, ?_⟩
  · intro h0
    apply hη
    ext w
    choose v hv using fun i => hf (w i)
    have h1 := congrFun (congrArg DFunLike.coe h0) v
    have hfv : f ∘ v = w := funext hv
    change (wedgeLinearForms φ) (f ∘ v) = 0 at h1
    rwa [hfv] at h1
  · ext v
    rfl

private theorem le_commonContractionKer_iff {V : Type*} [AddCommGroup V] [Module k V]
    {s : ℕ} {K : Submodule k V} {T : Submodule k (V [⋀^Fin s]→ₗ[k] k)} :
    K ≤ commonContractionKer T ↔ ∀ τ ∈ T, K ≤ contractionKer τ := by
  simp only [commonContractionKer, le_iInf_iff, Subtype.forall]

private theorem descend_finrank_and_formAlgebra {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {s : ℕ} {K : Submodule k V}
    (σ : (V ⧸ K) →ₗ[k] V) (hσ : K.mkQ.comp σ = LinearMap.id)
    (T : Submodule k (V [⋀^Fin s]→ₗ[k] k)) (hK : K ≤ commonContractionKer T) :
    Module.finrank k (T.map (pullFormLinear s σ)) = Module.finrank k T ∧
      Module.finrank k (FormAlgebra (T.map (pullFormLinear s σ))) =
        Module.finrank k (FormAlgebra T) ∧
      commonContractionKer (T.map (pullFormLinear s σ)) =
        (commonContractionKer T).map K.mkQ := by
  have hKτ : ∀ τ ∈ T, K ≤ contractionKer τ := le_commonContractionKer_iff.mp hK
  set T' := T.map (pullFormLinear s σ)
  have hinj_on : Function.Injective ((pullFormLinear s σ).domRestrict T) := by
    rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ h
    apply Subtype.ext
    change τ₁ = τ₂
    have h' : τ₁.compLinearMap σ = τ₂.compLinearMap σ := h
    rw [← desc_pull_eq_of_le_contractionKer σ hσ (hKτ τ₁ hτ₁),
        ← desc_pull_eq_of_le_contractionKer σ hσ (hKτ τ₂ hτ₂), h']
  have hrange_eq : LinearMap.range ((pullFormLinear s σ).domRestrict T) = T' := by
    ext η
    constructor
    · rintro ⟨⟨τ, hτ⟩, rfl⟩
      exact ⟨τ, hτ, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨⟨τ, hτ⟩, rfl⟩
  have hdimT : Module.finrank k T' = Module.finrank k T := by
    rw [← hrange_eq]
    exact (LinearEquiv.ofInjective _ hinj_on).finrank_eq.symm
  let F : ExteriorAlgebra k V →ₐ[k] ExteriorAlgebra k (V ⧸ K) := ExteriorAlgebra.map K.mkQ
  have hFsurj : Function.Surjective F :=
    exteriorAlgebra_map_surjective (Submodule.mkQ_surjective K)
  let G : ExteriorAlgebra k V →ₗ[k] FormAlgebra T' :=
    (formIdealSubmodule T').mkQ.comp F.toLinearMap
  have hGsurj : Function.Surjective G :=
    (Submodule.mkQ_surjective _).comp hFsurj
  have hGker : LinearMap.ker G = formIdealSubmodule T := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, G]
    constructor
    · intro hz y τ hτ
      have hpull := desc_pull_eq_of_le_contractionKer σ hσ (hKτ τ hτ)
      rw [← hpull, formEval_compLinearMap, map_mul]
      exact hz (F y) (τ.compLinearMap σ) ⟨τ, hτ, rfl⟩
    · intro hz y' η hη
      rcases hη with ⟨τ, hτ, rfl⟩
      obtain ⟨y, rfl⟩ := hFsurj y'
      have hpull := desc_pull_eq_of_le_contractionKer σ hσ (hKτ τ hτ)
      change formEval (τ.compLinearMap σ) (F z * F y) = 0
      rw [← map_mul, ← formEval_compLinearMap, hpull]
      exact hz y τ hτ
  have hdimAlg : Module.finrank k (FormAlgebra T') = Module.finrank k (FormAlgebra T) := by
    have hrangeG : LinearMap.range G = ⊤ := LinearMap.range_eq_top.mpr hGsurj
    calc Module.finrank k (FormAlgebra T')
        = Module.finrank k (⊤ : Submodule k (FormAlgebra T')) := (finrank_top k _).symm
      _ = Module.finrank k (LinearMap.range G) := by rw [hrangeG]
      _ = Module.finrank k (ExteriorAlgebra k V ⧸ LinearMap.ker G) :=
          G.quotKerEquivRange.finrank_eq.symm
      _ = Module.finrank k (FormAlgebra T) :=
          (Submodule.quotEquivOfEq _ _ hGker).finrank_eq
  have hcomm : commonContractionKer T' = (commonContractionKer T).map K.mkQ := by
    ext u'
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective K u'
    simp only [commonContractionKer, Submodule.mem_iInf, Subtype.forall, T', Submodule.mem_map]
    constructor
    · intro hu
      refine ⟨u, fun τ hτ => ?_, rfl⟩
      have hpull := desc_pull_eq_of_le_contractionKer σ hσ (hKτ τ hτ)
      rw [← hpull, contractionKer_compLinearMap_of_surjective (Submodule.mkQ_surjective K),
          Submodule.mem_comap]
      exact hu (τ.compLinearMap σ) ⟨τ, hτ, rfl⟩
    · rintro ⟨w, hw, hwu⟩
      intro η hη
      rcases hη with ⟨τ, hτ, rfl⟩
      have hsub : u - w ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change K.mkQ (u - w) = 0
        rw [map_sub, hwu, sub_self]
      have hu_mem : u ∈ contractionKer τ := by
        have := (contractionKer τ).add_mem (hKτ τ hτ hsub) (hw τ hτ)
        simpa using this
      have hpull := desc_pull_eq_of_le_contractionKer σ hσ (hKτ τ hτ)
      rw [← hpull, contractionKer_compLinearMap_of_surjective (Submodule.mkQ_surjective K),
          Submodule.mem_comap] at hu_mem
      exact hu_mem
  exact ⟨hdimT, hdimAlg, hcomm⟩

private theorem descend_singleForm {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k)
    (σ : (V ⧸ contractionKer τ) →ₗ[k] V)
    (hσ : (contractionKer τ).mkQ.comp σ = LinearMap.id) :
    IsEffective (τ.compLinearMap σ) ∧
      Module.finrank k (SingleFormAlgebra (τ.compLinearMap σ)) =
        Module.finrank k (SingleFormAlgebra τ) := by
  let K := contractionKer τ
  let T := Submodule.span k ({τ} : Set (V [⋀^Fin s]→ₗ[k] k))
  have hKT : K ≤ commonContractionKer T := by
    rw [le_commonContractionKer_iff]
    intro η hη
    rw [Submodule.mem_span_singleton] at hη
    rcases hη with ⟨c, rfl⟩
    intro v hv y
    rw [formEval_smul, hv y, mul_zero]
  obtain ⟨_, hdimAlg, _⟩ := descend_finrank_and_formAlgebra σ hσ T hKT
  have hmap : T.map (pullFormLinear s σ) = Submodule.span k ({τ.compLinearMap σ} : Set _) := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  rw [hmap] at hdimAlg
  have heff : IsEffective (τ.compLinearMap σ) := by
    rw [IsEffective, eq_bot_iff]
    intro u' hu'
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective K u'
    have hpull := desc_pull_eq_of_le_contractionKer σ hσ (le_refl K)
    have hu : u ∈ contractionKer τ := by
      rw [← hpull, contractionKer_compLinearMap_of_surjective (Submodule.mkQ_surjective K),
          Submodule.mem_comap]
      exact hu'
    exact (Submodule.Quotient.mk_eq_zero K).mpr hu
  exact ⟨heff, hdimAlg⟩

/-! ### Dimension bounds on `FormAlgebra` and `SingleFormAlgebra` -/

private theorem formAlgebra_finrank_mono {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {s : ℕ} {T₁ T₂ : Submodule k (V [⋀^Fin s]→ₗ[k] k)}
    (hle : T₁ ≤ T₂) :
    Module.finrank k (FormAlgebra T₁) ≤ Module.finrank k (FormAlgebra T₂) := by
  have : Module.Finite k (ExteriorAlgebra k V) :=
    Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T₂) := Module.Finite.quotient _ _
  have hI : formIdealSubmodule T₂ ≤ formIdealSubmodule T₁ :=
    fun x hx y τ hτ => hx y τ (hle hτ)
  let π : FormAlgebra T₂ →ₗ[k] FormAlgebra T₁ :=
    Submodule.mapQ (formIdealSubmodule T₂) (formIdealSubmodule T₁) LinearMap.id
      (by simpa [Submodule.comap_id] using hI)
  have hsurj : Function.Surjective π := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ u => exact ⟨Submodule.Quotient.mk u, rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

private theorem finrank_singleFormAlgebra_ge_two_pow {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {s : ℕ} (hs : 1 ≤ s) {τ : V [⋀^Fin s]→ₗ[k] k} (hτ : τ ≠ 0) :
    2 ^ s ≤ Module.finrank k (SingleFormAlgebra τ) := by
  by_cases hvol : IsVolumeForm τ
  · rw [finrank_singleFormAlgebra_of_volume τ hvol]
  · exact le_trans (Nat.le_add_right _ _)
      (finrank_singleFormAlgebra_nonvolume_ge hs τ hτ hvol)

/-- Split inequality for `FormAlgebra T` at a vector `v : V`: contracting `T` at `v` and
intersecting `T` with `ker (contractAt v)` contribute additively to `finrank (FormAlgebra T)`. -/
private theorem formAlgebra_split_le {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {s : ℕ} (T : Submodule k (V [⋀^Fin (s + 1)]→ₗ[k] k)) (v : V) :
    Module.finrank k (T.map (contractAt v)) +
        Module.finrank k (T ⊓ LinearMap.ker (contractAt v) : Submodule k (V [⋀^Fin (s + 1)]→ₗ[k] k)) =
      Module.finrank k T ∧
    Module.finrank k (FormAlgebra (T.map (contractAt v))) +
        Module.finrank k (FormAlgebra (T ⊓ LinearMap.ker (contractAt v))) ≤
      Module.finrank k (FormAlgebra T) := by
  have : Module.Finite k (ExteriorAlgebra k V) :=
    Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  let Tv : Submodule k (V [⋀^Fin s]→ₗ[k] k) := T.map (contractAt v)
  let Tker : Submodule k (V [⋀^Fin (s + 1)]→ₗ[k] k) := T ⊓ LinearMap.ker (contractAt v)
  let cT := (contractAt (k := k) (V := V) (s := s) v).domRestrict T
  have hrange_cT : LinearMap.range cT = Tv := by
    ext η
    constructor
    · rintro ⟨⟨τ, hτ⟩, rfl⟩
      exact ⟨τ, hτ, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨⟨τ, hτ⟩, rfl⟩
  have hker_cT : Module.finrank k (LinearMap.ker cT) = Module.finrank k Tker := by
    let i1 : LinearMap.ker cT →ₗ[k] Tker :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let i2 : Tker →ₗ[k] LinearMap.ker cT :=
      { toFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eK : LinearMap.ker cT ≃ₗ[k] Tker :=
      LinearEquiv.ofLinearMap i1 i2 (by ext y; rfl) (by ext x; rfl)
    exact LinearEquiv.finrank_eq eK
  have hdimT : Module.finrank k Tv + Module.finrank k Tker = Module.finrank k T := by
    have : Module.Free k T := Module.Free.of_divisionRing k T
    have : Module.Free k (V [⋀^Fin s]→ₗ[k] k) := Module.Free.of_divisionRing k _
    let eT : T ≃ₗ[k] (Fin (Module.finrank k T) → k) := (Module.finBasis k T).equivFun
    let eA : (V [⋀^Fin s]→ₗ[k] k) ≃ₗ[k] (Fin (Module.finrank k (V [⋀^Fin s]→ₗ[k] k)) → k) :=
      (Module.finBasis k _).equivFun
    let cT_pi : (Fin (Module.finrank k T) → k) →ₗ[k] (Fin (Module.finrank k (V [⋀^Fin s]→ₗ[k] k)) → k) :=
      eA.toLinearMap.comp (cT.comp eT.symm.toLinearMap)
    have hrange_pi : Module.finrank k (LinearMap.range cT_pi) = Module.finrank k (LinearMap.range cT) := by
      have h1 : LinearMap.range cT_pi = (LinearMap.range cT).map eA.toLinearMap := by
        ext y; constructor
        · rintro ⟨x, rfl⟩; exact ⟨cT (eT.symm x), ⟨eT.symm x, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eT x, by simp [cT_pi]⟩
      rw [h1]
      exact (LinearEquiv.finrank_eq (eA.submoduleMap (LinearMap.range cT))).symm
    have hker_pi : Module.finrank k (LinearMap.ker cT_pi) = Module.finrank k (LinearMap.ker cT) := by
      have h1 : LinearMap.ker cT_pi = (LinearMap.ker cT).map eT.toLinearMap := by
        ext x
        simp only [LinearMap.mem_ker, cT_pi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          EmbeddingLike.map_eq_zero_iff, Submodule.mem_map]
        constructor
        · intro hx; exact ⟨eT.symm x, hx, eT.apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy
      rw [h1]
      exact (LinearEquiv.finrank_eq (eT.submoduleMap (LinearMap.ker cT))).symm
    have hrn := LinearMap.finrank_range_add_finrank_ker cT_pi
    rw [hrange_pi, hker_pi, hrange_cT, hker_cT, Module.finrank_fin_fun] at hrn
    exact hrn
  let f : ExteriorAlgebra k V →ₗ[k] FormAlgebra T :=
    (formAlgMulLeft T v).comp (formIdealSubmodule T).mkQ
  have hker_f : LinearMap.ker f = formIdealSubmodule Tv := by
    ext u
    have happly : f u = Submodule.Quotient.mk (ExteriorAlgebra.ι k v * u) := rfl
    rw [LinearMap.mem_ker, happly, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hu y η hη
      rcases hη with ⟨τ, hτ, rfl⟩
      have h := hu y τ hτ
      rwa [mul_assoc, formEval_ι_mul] at h
    · intro hu y τ hτ
      rw [mul_assoc, formEval_ι_mul]
      exact hu y (contractAt v τ) ⟨τ, hτ, rfl⟩
  have hdim_Tv : Module.finrank k (FormAlgebra Tv) =
      Module.finrank k (LinearMap.range (formAlgMulLeft T v)) := by
    have hrange_f : LinearMap.range f = LinearMap.range (formAlgMulLeft T v) := by
      rw [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top]
    rw [← hrange_f]
    calc Module.finrank k (FormAlgebra Tv)
        = Module.finrank k (ExteriorAlgebra k V ⧸ LinearMap.ker f) :=
            (Submodule.quotEquivOfEq _ _ hker_f.symm).finrank_eq
      _ = Module.finrank k (LinearMap.range f) := f.quotKerEquivRange.finrank_eq
  have hI : formIdealSubmodule T ≤ formIdealSubmodule Tker :=
    fun x hx y τ hτ => hx y τ hτ.1
  let π : FormAlgebra T →ₗ[k] FormAlgebra Tker :=
    Submodule.mapQ (formIdealSubmodule T) (formIdealSubmodule Tker) LinearMap.id
      (by simpa [Submodule.comap_id] using hI)
  have hsurj_π : LinearMap.range π = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ u => exact ⟨Submodule.Quotient.mk u, rfl⟩
  have hrange_le_ker : LinearMap.range (formAlgMulLeft T v) ≤ LinearMap.ker π := by
    rintro _ ⟨q, rfl⟩
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      rw [LinearMap.mem_ker]
      change (Submodule.Quotient.mk (ExteriorAlgebra.ι k v * u) : FormAlgebra Tker) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      intro y τ hτ
      have hcur : AlternatingMap.curryLeft τ v = 0 := hτ.2
      rw [mul_assoc, formEval_ι_mul, hcur, formEval_zero]
      rfl
  have hle1 : Module.finrank k (LinearMap.range (formAlgMulLeft T v)) ≤
      Module.finrank k (LinearMap.ker π) := Submodule.finrank_mono hrange_le_ker
  have hsum_π := LinearMap.finrank_range_add_finrank_ker π
  rw [hsurj_π, finrank_top] at hsum_π
  dsimp only [Tker] at hsum_π
  rw [hdim_Tv]
  exact ⟨hdimT, by omega⟩

private theorem ι_mem_exteriorPower_one {V : Type*} [AddCommGroup V] [Module k V] (y : V) :
    ExteriorAlgebra.ι k y ∈ ⋀[k]^1 V := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k 1]
  have h1 : ExteriorAlgebra.ιMulti k 1 ![y] = ExteriorAlgebra.ι k y := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    have h0 : Matrix.vecTail ![y] = ![] := by ext i; exact i.elim0
    rw [h0, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    rfl
  rw [← h1]
  exact Submodule.subset_span ⟨![y], rfl⟩

/-- Isotropic subspace contraction bound: if `Y` is isotropic for `α`, then the joint algebra
of `{ curryLeft α y | y ∈ Y }` has at most half the dimension of `SingleFormAlgebra α`. -/
private theorem two_mul_finrank_isotropic_contraction_le {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] {m : ℕ}
    (α : V [⋀^Fin (m + 1)]→ₗ[k] k) (Y : Submodule k V) (hiso : IsIsotropic α Y) :
    2 * Module.finrank k (FormAlgebra (Y.map (contractForm α))) ≤
      Module.finrank k (SingleFormAlgebra α) := by
  have : Module.Finite k (ExteriorAlgebra k V) :=
    Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
  let Tα := Submodule.span k ({α} : Set (V [⋀^Fin (m + 1)]→ₗ[k] k))
  let TY := Y.map (contractForm α)
  have : Module.Finite k (FormAlgebra Tα) := Module.Finite.quotient _ _
  have : Module.Finite k (FormAlgebra TY) := Module.Finite.quotient _ _
  have hI : formIdealSubmodule Tα ≤ formIdealSubmodule TY := by
    intro u hu w η hη
    rcases hη with ⟨y, hy, rfl⟩
    change formEval (AlternatingMap.curryLeft α y) (u * w) = 0
    rw [← formEval_ι_mul, ← mul_assoc]
    exact (formIdealSubmodule_mul_left Tα hu (ExteriorAlgebra.ι k y)) w α
      (Submodule.subset_span rfl)
  let π : FormAlgebra Tα →ₗ[k] FormAlgebra TY :=
    Submodule.mapQ (formIdealSubmodule Tα) (formIdealSubmodule TY) LinearMap.id
      (by simpa [Submodule.comap_id] using hI)
  have hsurj_π : LinearMap.range π = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ u => exact ⟨Submodule.Quotient.mk u, rfl⟩
  let J₀ : Submodule k (ExteriorAlgebra k V) :=
    Submodule.span k { z | ∃ y ∈ Y, ∃ w : ExteriorAlgebra k V, z = ExteriorAlgebra.ι k y * w }
  let J : Submodule k (FormAlgebra Tα) := J₀.map (formIdealSubmodule Tα).mkQ
  have hJ_le_ker : J ≤ LinearMap.ker π := by
    rintro _ ⟨z, hz, rfl⟩
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk z : FormAlgebra TY) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine Submodule.span_induction ?_ (zero_mem _)
      (fun a b _ _ ha hb => add_mem ha hb)
      (fun c a _ ha => Submodule.smul_mem _ c ha) hz
    rintro _ ⟨y, hy, w, rfl⟩
    intro v η hη
    rcases hη with ⟨y', hy', rfl⟩
    change formEval (AlternatingMap.curryLeft α y') ((ExteriorAlgebra.ι k y * w) * v) = 0
    rw [← formEval_ι_mul, mul_assoc, ← mul_assoc (ExteriorAlgebra.ι k y')]
    exact hiso y' hy' y hy (w * v)
  have hpair_vanish : ∀ u ∈ formIdealSubmodule TY, ∀ z ∈ J₀, formEval α (u * z) = 0 := by
    intro u hu z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hz
    rintro _ ⟨y, hy, w, rfl⟩
    classical
    have hu_sum := DirectSum.sum_support_decompose (fun i : ℕ => ⋀[k]^i V) u
    rw [← hu_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro n _
    have hun_I : ((DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u n : ⋀[k]^n V) :
        ExteriorAlgebra k V) ∈ formIdealSubmodule TY :=
      formIdealSubmodule_homogeneous TY hu n
    have hun_mem : ((DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u n : ⋀[k]^n V) :
        ExteriorAlgebra k V) ∈ ⋀[k]^n V :=
      (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u n).2
    set un : ExteriorAlgebra k V := (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u n).1
    have hanticomm := ι_mul_mem_exteriorPower_anticomm y hun_mem
    have hswap : un * ExteriorAlgebra.ι k y = ((-1 : ℤ) ^ n) • (ExteriorAlgebra.ι k y * un) := by
      rw [hanticomm, smul_smul, ← mul_pow]; simp
    rw [← mul_assoc un, hswap, smul_mul_assoc, mul_assoc, map_zsmul, formEval_ι_mul]
    have h0 : formEval (contractForm α y) (un * w) = 0 := hun_I w _ ⟨y, hy, rfl⟩
    change ((-1 : ℤ) ^ n) • formEval (contractForm α y) (un * w) = 0
    rw [h0, smul_zero]
  let evalRight (u : ExteriorAlgebra k V) : J →ₗ[k] k :=
    { toFun := fun q =>
        Quotient.liftOn' q.1 (fun z => formEval α (u * z)) (fun z₁ z₂ hrel => by
          have hmk : (Submodule.Quotient.mk z₁ : FormAlgebra Tα) = Submodule.Quotient.mk z₂ :=
            Quotient.sound' hrel
          have hsub : z₁ - z₂ ∈ formIdealSubmodule Tα :=
            (Submodule.Quotient.eq (formIdealSubmodule Tα)).mp hmk
          have hu_sub : u * (z₁ - z₂) ∈ formIdealSubmodule Tα :=
            formIdealSubmodule_mul_left Tα hsub u
          have h0 : formEval α ((u * (z₁ - z₂)) * 1) = 0 :=
            hu_sub 1 α (Submodule.subset_span rfl)
          rw [mul_one, mul_sub, map_sub] at h0
          exact sub_eq_zero.mp h0)
      map_add' := fun ⟨q₁, _⟩ ⟨q₂, _⟩ => by
        induction q₁ using Submodule.Quotient.induction_on with
        | _ z₁ =>
          induction q₂ using Submodule.Quotient.induction_on with
          | _ z₂ =>
            change formEval α (u * (z₁ + z₂)) = formEval α (u * z₁) + formEval α (u * z₂)
            rw [mul_add, map_add]
      map_smul' := fun c ⟨q₁, _⟩ => by
        induction q₁ using Submodule.Quotient.induction_on with
        | _ z₁ =>
          change formEval α (u * (c • z₁)) = c • formEval α (u * z₁)
          rw [mul_smul_comm, map_smul] }
  let P₀ : ExteriorAlgebra k V →ₗ[k] (J →ₗ[k] k) :=
    { toFun := evalRight
      map_add' := fun u₁ u₂ => by
        ext ⟨q, hq⟩
        induction q using Submodule.Quotient.induction_on with
        | _ z =>
          change formEval α ((u₁ + u₂) * z) = formEval α (u₁ * z) + formEval α (u₂ * z)
          rw [add_mul, map_add]
      map_smul' := fun c u => by
        ext ⟨q, hq⟩
        induction q using Submodule.Quotient.induction_on with
        | _ z =>
          change formEval α ((c • u) * z) = c • formEval α (u * z)
          rw [smul_mul_assoc, map_smul] }
  have hIT_le_ker : formIdealSubmodule TY ≤ LinearMap.ker P₀ := by
    intro u hu
    rw [LinearMap.mem_ker]
    ext ⟨q, hq⟩
    rcases hq with ⟨z, hz, rfl⟩
    exact hpair_vanish u hu z hz
  let P : FormAlgebra TY →ₗ[k] (J →ₗ[k] k) := (formIdealSubmodule TY).liftQ P₀ hIT_le_ker
  have hP_inj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      classical
      have hu_sum := DirectSum.sum_support_decompose (fun i : ℕ => ⋀[k]^i V) u
      rw [← hu_sum]
      apply Submodule.sum_mem
      intro n hn_supp
      set un : ExteriorAlgebra k V := (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u n).1
      have hun_mem : un ∈ ⋀[k]^n V := (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u n).2
      intro w η hη
      rcases hη with ⟨y, hy, rfl⟩
      have hw_sum := DirectSum.sum_support_decompose (fun i : ℕ => ⋀[k]^i V) w
      rw [← hw_sum, Finset.mul_sum, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      set wj : ExteriorAlgebra k V := (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) w j).1
      have hwj_mem : wj ∈ ⋀[k]^j V := (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) w j).2
      by_cases hnj : n + j = m
      · have hz_J₀ : ExteriorAlgebra.ι k y * wj ∈ J₀ :=
          Submodule.subset_span ⟨y, hy, wj, rfl⟩
        have hPz : P (Submodule.Quotient.mk u) ⟨Submodule.Quotient.mk (ExteriorAlgebra.ι k y * wj),
            ⟨_, hz_J₀, rfl⟩⟩ = 0 := by
          rw [LinearMap.mem_ker.mp hq]; rfl
        change formEval α (u * (ExteriorAlgebra.ι k y * wj)) = 0 at hPz
        rw [← hu_sum, Finset.sum_mul, map_sum] at hPz
        have hiyw_deg : ExteriorAlgebra.ι k y * wj ∈ ⋀[k]^(1 + j) V :=
          SetLike.GradedMul.mul_mem (ι_mem_exteriorPower_one y) hwj_mem
        have hother : ∀ i ∈ (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u).support, i ≠ n →
            formEval α ((DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u i).1 *
              (ExteriorAlgebra.ι k y * wj)) = 0 := by
          intro i _ hin
          apply formEval_eq_zero_of_mem_exteriorPower_ne α (i := i + (1 + j)) (by omega)
          exact SetLike.GradedMul.mul_mem
            (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) u i).2 hiyw_deg
        rw [Finset.sum_eq_single n (fun i hi hin => hother i hi hin)
          (fun h => absurd hn_supp h)] at hPz
        have hanticomm := ι_mul_mem_exteriorPower_anticomm y hun_mem
        have hswap : un * ExteriorAlgebra.ι k y =
            ((-1 : ℤ) ^ n) • (ExteriorAlgebra.ι k y * un) := by
          rw [hanticomm, smul_smul, ← mul_pow]; simp
        rw [← mul_assoc un, hswap, smul_mul_assoc, mul_assoc, map_zsmul, formEval_ι_mul] at hPz
        rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr] at hPz
          have h1 : (-1 : ℤ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
          rw [h1, one_smul] at hPz
          exact hPz
        · rw [hr] at hPz
          have h1 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [h1, neg_one_smul, neg_eq_zero] at hPz
          exact hPz
      · apply formEval_eq_zero_of_mem_exteriorPower_ne (contractForm α y) (i := n + j) hnj
        exact SetLike.GradedMul.mul_mem hun_mem hwj_mem
  have : Module.Finite k J := inferInstance
  have hdual_dim : Module.finrank k (Module.Dual k J) = Module.finrank k J := by
    rw [Module.finrank_eq_card_basis (Module.finBasis k J).dualBasis, Fintype.card_fin]
  have hle_J : Module.finrank k (FormAlgebra TY) ≤ Module.finrank k J := by
    have h1 : Module.finrank k (FormAlgebra TY) ≤ Module.finrank k (Module.Dual k J) :=
      LinearMap.finrank_le_finrank_of_injective hP_inj
    rwa [hdual_dim] at h1
  have hle_ker : Module.finrank k J ≤ Module.finrank k (LinearMap.ker π) :=
    Submodule.finrank_mono hJ_le_ker
  have hsum_π := LinearMap.finrank_range_add_finrank_ker π
  rw [hsurj_π, finrank_top] at hsum_π
  change 2 * Module.finrank k (FormAlgebra TY) ≤ Module.finrank k (FormAlgebra Tα)
  omega

/-! ### First variation over an infinite field -/

/-- Dual functionals separating a linearly independent `Fin n`-family in any `k`-vector space. -/
private theorem exists_dual_functionals {E : Type*} [AddCommGroup E] [Module k E]
    {n : ℕ} {w : Fin n → E} (hli : LinearIndependent k w) :
    ∃ φ : Fin n → (E →ₗ[k] k), ∀ i j : Fin n, φ i (w j) = if i = j then 1 else 0 := by
  let S := Submodule.span k (Set.range w)
  let bS : Module.Basis (Fin n) k S := Module.Basis.span hli
  obtain ⟨ret, hret⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  refine ⟨fun i => (bS.coord i).comp ret, fun i j => ?_⟩
  have hmem : w j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have hret_w : ret (w j) = ⟨w j, hmem⟩ :=
    LinearMap.congr_fun hret ⟨w j, hmem⟩
  have hbS : (⟨w j, hmem⟩ : S) = bS j := by
    apply Subtype.ext
    change w j = (Module.Basis.span hli j).1
    rw [Module.Basis.span_apply]
  simp only [LinearMap.comp_apply, hret_w, hbS, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem linearIndependent_of_det_ne_zero {E : Type*} [AddCommGroup E] [Module k E]
    {n : ℕ} (φ : Fin n → (E →ₗ[k] k)) (w : Fin n → E)
    (hdet : (Matrix.of fun i j : Fin n => φ i (w j)).det ≠ 0) :
    LinearIndependent k w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => φ i (w j)
  have hmul : M.mulVec c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    have hφ := congrArg (φ i) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hφ
    simpa [mul_comm] using hφ
  have h0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  exact congrFun h0

/-- **First-variation lemma.** Over an infinite field `k`, if `x : V` maximizes
`finrank (range (B x))` among all `y : V`, then `B u z ∈ range (B x)` for every `u : V` and
every `z ∈ ker (B x)`. -/
private theorem first_variation_range [Infinite k]
    {V E : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup E] [Module k E]
    (B : V →ₗ[k] (V →ₗ[k] E)) (x : V)
    (hmax : ∀ y : V, Module.finrank k (LinearMap.range (B y)) ≤
      Module.finrank k (LinearMap.range (B x)))
    (u : V) {z : V} (hz : z ∈ LinearMap.ker (B x)) :
    B u z ∈ LinearMap.range (B x) := by
  by_contra hnot
  set R := LinearMap.range (B x)
  have : Module.Finite k R := LinearMap.finiteDimensional_range (B x)
  set r := Module.finrank k R
  let bR : Module.Basis (Fin r) k R := Module.finBasis k R
  choose v hv using fun j : Fin r => (bR j).2
  let w : Fin (r + 1) → E := Fin.snoc (fun j => (bR j).1) (B u z)
  have hw_li : LinearIndependent k w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hsumR : ∑ i : Fin r, c (Fin.castSucc i) • (bR i).1 ∈ R :=
      Submodule.sum_mem R fun i _ => Submodule.smul_mem R _ (bR i).2
    by_cases hclast : c (Fin.last r) = 0
    · rw [hclast, zero_smul, add_zero] at hc
      have hsub : ∑ i : Fin r, c (Fin.castSucc i) • bR i = 0 := by
        apply Subtype.ext
        simpa using hc
      have hi := Fintype.linearIndependent_iff.mp bR.linearIndependent _ hsub
      intro j
      refine Fin.lastCases hclast hi j
    · exfalso
      apply hnot
      have h1 : c (Fin.last r) • B u z = - ∑ i : Fin r, c (Fin.castSucc i) • (bR i).1 :=
        eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg ((c (Fin.last r))⁻¹ • ·) h1
      rw [inv_smul_smul₀ hclast] at h2
      rw [h2]
      exact Submodule.smul_mem R _ (Submodule.neg_mem R hsumR)
  obtain ⟨φ, hφ⟩ := exists_dual_functionals hw_li
  let v' : Fin (r + 1) → V := Fin.snoc v z
  let M' : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k) :=
    Matrix.of fun a b =>
      if b = Fin.last r then
        if a = Fin.last r then (1 : Polynomial k) else 0
      else
        Polynomial.C (φ a (B x (v' b))) + Polynomial.X * Polynomial.C (φ a (B u (v' b)))
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k) :=
    Matrix.of fun a b =>
      Polynomial.C (φ a (B x (v' b))) + Polynomial.X * Polynomial.C (φ a (B u (v' b)))
  have hM_eq : M = M'.updateCol (Fin.last r)
      ((Polynomial.X : Polynomial k) • fun a =>
        if a = Fin.last r then (1 : Polynomial k) else 0) := by
    ext a b
    by_cases hb : b = Fin.last r
    · subst hb
      have hBxz : B x z = 0 := hz
      have hφ0 : φ a (B x (v' (Fin.last r))) = 0 := by simp [v', hBxz]
      have hφz : φ a (B u (v' (Fin.last r))) = if a = Fin.last r then (1 : k) else 0 := by
        simpa [v', w] using hφ a (Fin.last r)
      by_cases ha : a = Fin.last r
      · subst ha
        simp only [M, Matrix.of_apply, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul,
          hφ0, Polynomial.C_0, zero_add, hφz, ↓reduceIte, Polynomial.C_1, mul_one]
      · simp only [M, Matrix.of_apply, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul,
          hφ0, Polynomial.C_0, zero_add, hφz, ha, ↓reduceIte, mul_zero]
    · simp [M, M', Matrix.updateCol_ne hb, hb]
  have hM'_upd : M'.updateCol (Fin.last r)
      (fun a => if a = Fin.last r then (1 : Polynomial k) else 0) = M' := by
    ext a b
    by_cases hb : b = Fin.last r
    · subst hb; simp [M']
    · simp [Matrix.updateCol_ne hb]
  have hdet_M : M.det = Polynomial.X * M'.det := by
    rw [hM_eq, Matrix.det_updateCol_smul, hM'_upd]
  have heval0 : M'.det.eval 0 = 1 := by
    have hmap : M'.map (Polynomial.evalRingHom (0 : k)) =
        (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) := by
      ext a b
      simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, M', Matrix.of_apply, Matrix.one_apply]
      by_cases hb : b = Fin.last r
      · subst hb
        by_cases ha : a = Fin.last r
        · subst ha; simp
        · simp [ha]
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        simp only [hb, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, zero_mul, add_zero, v', Fin.snoc_castSucc, hv j]
        simpa [w] using hφ a (Fin.castSucc j)
    have hring := RingHom.map_det (Polynomial.evalRingHom (0 : k)) M'
    rw [RingHom.mapMatrix_apply, hmap, Matrix.det_one] at hring
    exact hring
  have hM'_ne : M'.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at heval0
    exact zero_ne_one heval0
  have hM_ne : M.det ≠ 0 := by
    rw [hdet_M]
    exact mul_ne_zero Polynomial.X_ne_zero hM'_ne
  have hex_t : ∃ t : k, M.det.eval t ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hM_ne (Polynomial.zero_of_eval_zero M.det hall)
  obtain ⟨t, ht⟩ := hex_t
  let y : V := x + t • u
  have hdet_y : (Matrix.of fun a b : Fin (r + 1) => φ a (B y (v' b))).det ≠ 0 := by
    have hring := RingHom.map_det (Polynomial.evalRingHom t) M
    rw [RingHom.mapMatrix_apply] at hring
    have hmap : M.map (Polynomial.evalRingHom t) =
        Matrix.of fun a b : Fin (r + 1) => φ a (B y (v' b)) := by
      ext a b
      simp [M, y, mul_comm t]
    rw [← hmap, ← hring]
    exact ht
  have hli_y : LinearIndependent k (fun b : Fin (r + 1) => B y (v' b)) :=
    linearIndependent_of_det_ne_zero φ _ hdet_y
  have : Module.Finite k (LinearMap.range (B y)) := LinearMap.finiteDimensional_range (B y)
  let w_y : Fin (r + 1) → LinearMap.range (B y) := fun b => ⟨B y (v' b), ⟨v' b, rfl⟩⟩
  have hli_sub : LinearIndependent k w_y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ b : Fin (r + 1), c b • B y (v' b) = 0 := by
      simpa [w_y] using congrArg Subtype.val hc
    exact Fintype.linearIndependent_iff.mp hli_y c hc'
  have hcard := hli_sub.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  have hle := hmax y
  omega

/-- Existence of a vector maximizing `finrank (range (B y))`. -/
private theorem exists_max_rank {V E : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup E] [Module k E] (B : V →ₗ[k] (V →ₗ[k] E)) :
    ∃ x : V, ∀ y : V,
      Module.finrank k (LinearMap.range (B y)) ≤ Module.finrank k (LinearMap.range (B x)) := by
  classical
  let S : Finset ℕ := (Finset.range (Module.finrank k V + 1)).filter
    (fun m => ∃ y : V, Module.finrank k (LinearMap.range (B y)) = m)
  have hmem : ∀ y : V, Module.finrank k (LinearMap.range (B y)) ∈ S := by
    intro y
    rw [Finset.mem_filter, Finset.mem_range]
    have hle := LinearMap.finrank_range_le (B y)
    exact ⟨by omega, y, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem 0⟩
  obtain ⟨_, ⟨x, hx⟩⟩ := (Finset.mem_filter.mp (S.max'_mem hne))
  refine ⟨x, fun y => ?_⟩
  rw [hx]
  exact S.le_max' _ (hmem y)

/-- Over an infinite field, if `G x₀` is injective, there exists `x : V` such that `G x` is
injective AND `x` globally maximizes `finrank (range (B y))`. -/
private theorem exists_injective_and_max_rank [Infinite k]
    {V E P F : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup E] [Module k E]
    [AddCommGroup P] [Module k P] [Module.Finite k P]
    [AddCommGroup F] [Module k F]
    (B : V →ₗ[k] (V →ₗ[k] E)) (G : V →ₗ[k] (P →ₗ[k] F))
    {x₀ : V} (hinj₀ : Function.Injective (G x₀)) :
    ∃ x : V, Function.Injective (G x) ∧
      ∀ y : V, Module.finrank k (LinearMap.range (B y)) ≤
        Module.finrank k (LinearMap.range (B x)) := by
  classical
  obtain ⟨y₁, hmax₁⟩ := exists_max_rank B
  set R₁ := LinearMap.range (B y₁)
  have : Module.Finite k R₁ := LinearMap.finiteDimensional_range (B y₁)
  set r := Module.finrank k R₁
  let bR : Module.Basis (Fin r) k R₁ := Module.finBasis k R₁
  choose v hv using fun j : Fin r => (bR j).2
  have hbR_li : LinearIndependent k (fun j : Fin r => (bR j).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsub : ∑ j : Fin r, c j • bR j = 0 := Subtype.ext (by simpa using hc)
    exact Fintype.linearIndependent_iff.mp bR.linearIndependent c hsub
  obtain ⟨φ, hφ⟩ := exists_dual_functionals hbR_li
  set p := Module.finrank k P
  let bP : Module.Basis (Fin p) k P := Module.finBasis k P
  have hGx₀_li : LinearIndependent k (fun j : Fin p => G x₀ (bP j)) :=
    bP.linearIndependent.map' (G x₀) (LinearMap.ker_eq_bot.mpr hinj₀)
  obtain ⟨ψ, hψ⟩ := exists_dual_functionals hGx₀_li
  let M₁ : Matrix (Fin r) (Fin r) (Polynomial k) :=
    Matrix.of fun a b =>
      Polynomial.C (φ a (B y₁ (v b))) + Polynomial.X * Polynomial.C (φ a (B x₀ (v b)))
  have hM₁_eval0 : M₁.det.eval 0 = 1 := by
    have hring := RingHom.map_det (Polynomial.evalRingHom (0 : k)) M₁
    rw [RingHom.mapMatrix_apply] at hring
    have hmap : M₁.map (Polynomial.evalRingHom 0) = (1 : Matrix (Fin r) (Fin r) k) := by
      ext a b
      simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, M₁, Matrix.of_apply,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        zero_mul, add_zero, hv b, Matrix.one_apply]
      exact hφ a b
    rw [hmap, Matrix.det_one] at hring
    exact hring
  have hM₁_ne : M₁.det ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hM₁_eval0; exact zero_ne_one hM₁_eval0
  let M₂_rev : Matrix (Fin p) (Fin p) (Polynomial k) :=
    Matrix.of fun a b =>
      Polynomial.X * Polynomial.C (ψ a (G y₁ (bP b))) + Polynomial.C (ψ a (G x₀ (bP b)))
  have hM₂_rev_eval0 : M₂_rev.det.eval 0 = 1 := by
    have hring := RingHom.map_det (Polynomial.evalRingHom (0 : k)) M₂_rev
    rw [RingHom.mapMatrix_apply] at hring
    have hmap : M₂_rev.map (Polynomial.evalRingHom 0) = (1 : Matrix (Fin p) (Fin p) k) := by
      ext a b
      simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, M₂_rev, Matrix.of_apply,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        zero_mul, zero_add, Matrix.one_apply]
      exact hψ a b
    rw [hmap, Matrix.det_one] at hring
    exact hring
  have hM₂_rev_ne : M₂_rev.det ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hM₂_rev_eval0; exact zero_ne_one hM₂_rev_eval0
  let bad : Finset k :=
    insert 0 (M₁.det.roots.toFinset ∪ M₂_rev.det.roots.toFinset.image Inv.inv)
  obtain ⟨t, ht_bad⟩ := Infinite.exists_notMem_finset bad
  have ht0 : t ≠ 0 := fun h => ht_bad (by simp [bad, h])
  have ht1 : M₁.det.eval t ≠ 0 := by
    intro h
    apply ht_bad
    simp only [bad, Finset.mem_insert, Finset.mem_union, Multiset.mem_toFinset,
      Polynomial.mem_roots hM₁_ne]
    exact Or.inr (Or.inl h)
  have ht2 : M₂_rev.det.eval t⁻¹ ≠ 0 := by
    intro h
    apply ht_bad
    simp only [bad, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    refine Or.inr (Or.inr ⟨t⁻¹, ?_, inv_inv t⟩)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hM₂_rev_ne]
    exact h
  let x : V := y₁ + t • x₀
  refine ⟨x, ?_, ?_⟩
  · have hx_eq : x = t • (t⁻¹ • y₁ + x₀) := by
      rw [smul_add, smul_inv_smul₀ ht0]
    have hdet_G : (Matrix.of fun a b : Fin p => ψ a (G (t⁻¹ • y₁ + x₀) (bP b))).det ≠ 0 := by
      have hring := RingHom.map_det (Polynomial.evalRingHom t⁻¹) M₂_rev
      rw [RingHom.mapMatrix_apply] at hring
      have hmap : M₂_rev.map (Polynomial.evalRingHom t⁻¹) =
          Matrix.of fun a b : Fin p => ψ a (G (t⁻¹ • y₁ + x₀) (bP b)) := by
        ext a b
        simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, M₂_rev, Matrix.of_apply,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
      rw [← hmap, ← hring]
      exact ht2
    have hli_G : LinearIndependent k (fun b : Fin p => G (t⁻¹ • y₁ + x₀) (bP b)) :=
      linearIndependent_of_det_ne_zero ψ _ hdet_G
    have hinj' : Function.Injective (G (t⁻¹ • y₁ + x₀)) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      have hz0 : G (t⁻¹ • y₁ + x₀) z = 0 := LinearMap.mem_ker.mp hz
      rw [← bP.sum_repr z, map_sum] at hz0
      simp only [map_smul] at hz0
      have hrep := Fintype.linearIndependent_iff.mp hli_G (bP.repr z) hz0
      rw [Submodule.mem_bot, ← bP.sum_repr z]
      simp [hrep]
    intro z₁ z₂ hz
    apply hinj'
    have h1 : t • G (t⁻¹ • y₁ + x₀) z₁ = t • G (t⁻¹ • y₁ + x₀) z₂ := by
      simpa [hx_eq] using hz
    exact smul_right_injective F ht0 h1
  · have hdet_B : (Matrix.of fun a b : Fin r => φ a (B x (v b))).det ≠ 0 := by
      have hring := RingHom.map_det (Polynomial.evalRingHom t) M₁
      rw [RingHom.mapMatrix_apply] at hring
      have hmap : M₁.map (Polynomial.evalRingHom t) =
          Matrix.of fun a b : Fin r => φ a (B x (v b)) := by
        ext a b
        simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, M₁, Matrix.of_apply,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          x, LinearMap.map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
      rw [← hmap, ← hring]
      exact ht1
    have hli_B : LinearIndependent k (fun b : Fin r => B x (v b)) :=
      linearIndependent_of_det_ne_zero φ _ hdet_B
    have : Module.Finite k (LinearMap.range (B x)) := LinearMap.finiteDimensional_range (B x)
    let w_x : Fin r → LinearMap.range (B x) := fun b => ⟨B x (v b), ⟨v b, rfl⟩⟩
    have hli_sub : LinearIndependent k w_x := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ b : Fin r, c b • B x (v b) = 0 := by
        simpa [w_x] using congrArg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp hli_B c hc'
    have hge : r ≤ Module.finrank k (LinearMap.range (B x)) := by
      simpa using hli_sub.fintype_card_le_finrank
    intro y
    exact le_trans (hmax₁ y) hge

/-! ### ExteriorAlgebra basis helpers -/

private theorem exteriorBasis_mul_not_disjoint {V : Type*} [AddCommGroup V] [Module k V]
    {n : ℕ} (e : Module.Basis (Fin n) k V) {I J : Finset (Fin n)} (h : ¬ Disjoint I J) :
    e.ExteriorAlgebra I * e.ExteriorAlgebra J = 0 := by
  let pI : Set.powersetCard (Fin n) I.card := Set.powersetCard.ofCard rfl
  let pJ : Set.powersetCard (Fin n) J.card := Set.powersetCard.ofCard rfl
  exact ExteriorAlgebra.basis_mul_of_not_disjoint e pI pJ h

private theorem formEval_exteriorBasis_of_card_ne {V : Type*} [AddCommGroup V] [Module k V]
    {n s : ℕ} (e : Module.Basis (Fin n) k V) (τ : V [⋀^Fin s]→ₗ[k] k)
    {I : Finset (Fin n)} (hcard : I.card ≠ s) :
    formEval τ (e.ExteriorAlgebra I) = 0 := by
  let pI : Set.powersetCard (Fin n) I.card := Set.powersetCard.ofCard rfl
  change formEval τ (e.ExteriorAlgebra pI.val) = 0
  rw [ExteriorAlgebra.basis_apply_powersetCard e pI]
  exact formEval_ιMulti_of_ne τ hcard _

private theorem formEval_exteriorBasis_mul_of_card_ne {V : Type*} [AddCommGroup V] [Module k V]
    {n s : ℕ} (e : Module.Basis (Fin n) k V) (τ : V [⋀^Fin s]→ₗ[k] k)
    {I J : Finset (Fin n)} (hcard : I.card + J.card ≠ s) :
    formEval τ (e.ExteriorAlgebra I * e.ExteriorAlgebra J) = 0 := by
  by_cases hdisj : Disjoint I J
  · let pI : Set.powersetCard (Fin n) I.card := Set.powersetCard.ofCard rfl
    let pJ : Set.powersetCard (Fin n) J.card := Set.powersetCard.ofCard rfl
    have hmul := ExteriorAlgebra.basis_mul_of_disjoint e pI pJ hdisj
    change e.ExteriorAlgebra I * e.ExteriorAlgebra J = _ at hmul
    rw [hmul, Units.smul_def, map_zsmul]
    have h0 : formEval τ (e.ExteriorAlgebra
        (Set.powersetCard.disjUnion (s := pI) (t := pJ) hdisj).val) = 0 :=
      formEval_exteriorBasis_of_card_ne e τ (by
        rw [(Set.powersetCard.disjUnion (s := pI) (t := pJ) hdisj).2]
        exact hcard)
    rw [h0, smul_zero]
  · rw [exteriorBasis_mul_not_disjoint e hdisj, map_zero]

private theorem formEval_exteriorBasis_mul_disjoint_ne_zero {V : Type*} [AddCommGroup V]
    [Module k V] {n s : ℕ} (e : Module.Basis (Fin n) k V) (τ : V [⋀^Fin s]→ₗ[k] k)
    {I J : Finset (Fin n)} (hdisj : Disjoint I J)
    (hne : formEval τ (e.ExteriorAlgebra (I ∪ J)) ≠ 0) :
    formEval τ (e.ExteriorAlgebra I * e.ExteriorAlgebra J) ≠ 0 := by
  let pI : Set.powersetCard (Fin n) I.card := Set.powersetCard.ofCard rfl
  let pJ : Set.powersetCard (Fin n) J.card := Set.powersetCard.ofCard rfl
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint e pI pJ hdisj
  change e.ExteriorAlgebra I * e.ExteriorAlgebra J = _ at hmul
  have hval : (Set.powersetCard.disjUnion (s := pI) (t := pJ) hdisj).val = I ∪ J := by
    simp [Set.powersetCard.disjUnion, pI, pJ]
  rw [hmul, hval, Units.smul_def, map_zsmul]
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := pI) (t := pJ) hdisj).sign
    with h | h <;> simpa [h] using hne

private theorem exteriorBasis_singleton {V : Type*} [AddCommGroup V] [Module k V]
    {n : ℕ} (e : Module.Basis (Fin n) k V) (i : Fin n) :
    e.ExteriorAlgebra ({i} : Finset (Fin n)) = ExteriorAlgebra.ι k (e i) := by
  let p : Set.powersetCard (Fin n) 1 := Set.powersetCard.ofCard (Finset.card_singleton i)
  change e.ExteriorAlgebra p.val = ExteriorAlgebra.ι k (e i)
  rw [ExteriorAlgebra.basis_apply_powersetCard e p, ExteriorAlgebra.ιMulti_family]
  have hmem : (Set.powersetCard.ofFinEmbEquiv.symm p) (0 : Fin 1) ∈ ({i} : Finset (Fin n)) := by
    have h1 := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem p _).mp ⟨(0 : Fin 1), rfl⟩
    change (Set.powersetCard.ofFinEmbEquiv.symm p) (0 : Fin 1) ∈ p.val at h1
    simpa [p] using h1
  have h0 : (Set.powersetCard.ofFinEmbEquiv.symm p) (0 : Fin 1) = i :=
    Finset.mem_singleton.mp hmem
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  have htail : Matrix.vecTail (e ∘ Set.powersetCard.ofFinEmbEquiv.symm p) = ![] := by
    ext j; exact j.elim0
  rw [htail, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  simp [h0]

private theorem formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer {V : Type*}
    [AddCommGroup V] [Module k V] {n s : ℕ} (e : Module.Basis (Fin n) k V)
    (τ : V [⋀^Fin s]→ₗ[k] k) {I : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ I) (hker : e i ∈ contractionKer τ) (y : ExteriorAlgebra k V) :
    formEval τ (e.ExteriorAlgebra I * y) = 0 := by
  let I' := I.erase i
  have hdisj : Disjoint ({i} : Finset (Fin n)) I' := by simp [I']
  let p1 : Set.powersetCard (Fin n) ({i} : Finset (Fin n)).card := Set.powersetCard.ofCard rfl
  let p2 : Set.powersetCard (Fin n) I'.card := Set.powersetCard.ofCard rfl
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint e p1 p2 hdisj
  change e.ExteriorAlgebra {i} * e.ExteriorAlgebra I' = _ at hmul
  have hval : (Set.powersetCard.disjUnion (s := p1) (t := p2) hdisj).val = I := by
    simp [Set.powersetCard.disjUnion, p1, p2, I', Finset.insert_erase hi]
  rw [hval, exteriorBasis_singleton] at hmul
  have hI : e.ExteriorAlgebra I =
      ((Set.powersetCard.permOfDisjoint (s := p1) (t := p2) hdisj).sign⁻¹ : ℤˣ) •
        (ExteriorAlgebra.ι k (e i) * e.ExteriorAlgebra I') := by
    rw [hmul, inv_smul_smul]
  rw [hI, Units.smul_def, smul_mul_assoc, map_zsmul, mul_assoc,
      hker (e.ExteriorAlgebra I' * y), smul_zero]

private theorem formEval_exteriorBasis_eq_apply_of_image {V : Type*} [AddCommGroup V]
    [Module k V] {n s : ℕ} (e : Module.Basis (Fin n) k V) (τ : V [⋀^Fin s]→ₗ[k] k)
    {U : Finset (Fin n)} (f : Fin s → Fin n) (hinj : Function.Injective f)
    (himg : Finset.univ.image f = U) :
    formEval τ (e.ExteriorAlgebra U) ≠ 0 ↔ τ (e ∘ f) ≠ 0 := by
  have hcard : U.card = s := by
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  subst hcard
  let pU : Set.powersetCard (Fin n) U.card := Set.powersetCard.ofCard rfl
  change formEval τ (e.ExteriorAlgebra pU.val) ≠ 0 ↔ τ (e ∘ f) ≠ 0
  rw [ExteriorAlgebra.basis_apply_powersetCard e pU, ExteriorAlgebra.ιMulti_family,
      formEval_ιMulti]
  let g : Fin U.card → U := fun j =>
    ⟨(Set.powersetCard.ofFinEmbEquiv.symm pU) j,
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem pU _).mp ⟨j, rfl⟩⟩
  let f' : Fin U.card → U := fun j =>
    ⟨f j, by rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun a b hab => (Set.powersetCard.ofFinEmbEquiv.symm pU).injective (congrArg Subtype.val hab),
       by simp⟩
  have hf'_bij : Function.Bijective f' :=
    (Fintype.bijective_iff_injective_and_card f').mpr
      ⟨fun a b hab => hinj (congrArg Subtype.val hab), by simp⟩
  let σ : Equiv.Perm (Fin U.card) := (Equiv.ofBijective f' hf'_bij).trans
    (Equiv.ofBijective g hg_bij).symm
  have hcomp : (e ∘ Set.powersetCard.ofFinEmbEquiv.symm pU) ∘ σ = e ∘ f := by
    ext j
    change e (g (σ j)).1 = e (f' j).1
    have h1 : g (σ j) = f' j := (Equiv.ofBijective g hg_bij).apply_symm_apply _
    rw [h1]
  rw [← hcomp, τ.map_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [Units.smul_def, h]

/-! ### Effective dimension of a `≥ 3`-dimensional space of forms with small `FormAlgebra` -/

private noncomputable def basisOfIsCompl {U : Type*} [AddCommGroup U] [Module k U]
    [Module.Finite k U] {V₁ V₂ : Submodule k U} (hc : IsCompl V₁ V₂)
    {p q : ℕ} (b₁ : Module.Basis (Fin p) k V₁) (b₂ : Module.Basis (Fin q) k V₂) :
    Module.Basis (Fin (p + q)) k U := by
  let vec : Fin (p + q) → U := Fin.addCases (fun i => (b₁ i).1) (fun j => (b₂ j).1)
  have hli : LinearIndependent k vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [vec, Fin.addCases_left, Fin.addCases_right] at hg
    have hm1 : ∑ i : Fin p, g (Fin.castAdd q i) • (b₁ i).1 ∈ V₁ :=
      Submodule.sum_mem V₁ fun i _ => Submodule.smul_mem V₁ _ (b₁ i).2
    have hm2 : ∑ j : Fin q, g (Fin.natAdd p j) • (b₂ j).1 ∈ V₂ :=
      Submodule.sum_mem V₂ fun j _ => Submodule.smul_mem V₂ _ (b₂ j).2
    have hneg : ∑ i : Fin p, g (Fin.castAdd q i) • (b₁ i).1 =
        - ∑ j : Fin q, g (Fin.natAdd p j) • (b₂ j).1 :=
      eq_neg_of_add_eq_zero_left hg
    have h01 : ∑ i : Fin p, g (Fin.castAdd q i) • (b₁ i).1 = 0 :=
      hc.disjoint.le_bot ⟨hm1, hneg ▸ Submodule.neg_mem V₂ hm2⟩
    have h02 : ∑ j : Fin q, g (Fin.natAdd p j) • (b₂ j).1 = 0 := by
      simpa [h01] using hg
    have hg1 := Fintype.linearIndependent_iff.mp b₁.linearIndependent
      (fun i => g (Fin.castAdd q i)) (Subtype.ext (by simpa using h01))
    have hg2 := Fintype.linearIndependent_iff.mp b₂.linearIndependent
      (fun j => g (Fin.natAdd p j)) (Subtype.ext (by simpa using h02))
    intro r
    exact Fin.addCases hg1 hg2 r
  have hdimU : Module.finrank k U = p + q := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hc
    rw [Module.finrank_eq_card_basis b₁, Module.finrank_eq_card_basis b₂,
        Fintype.card_fin, Fintype.card_fin] at hsum
    exact hsum.symm
  refine Module.Basis.mk hli ?_
  have hspan_dim : Module.finrank k (Submodule.span k (Set.range vec)) = Module.finrank k U := by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdimU]
  exact (Submodule.eq_top_of_finrank_eq hspan_dim).ge

private theorem basisOfIsCompl_castAdd {U : Type*} [AddCommGroup U] [Module k U]
    [Module.Finite k U] {V₁ V₂ : Submodule k U} (hc : IsCompl V₁ V₂)
    {p q : ℕ} (b₁ : Module.Basis (Fin p) k V₁) (b₂ : Module.Basis (Fin q) k V₂) (i : Fin p) :
    basisOfIsCompl hc b₁ b₂ (Fin.castAdd q i) = (b₁ i).1 := by
  simp [basisOfIsCompl, Module.Basis.mk_apply]

private theorem basisOfIsCompl_natAdd {U : Type*} [AddCommGroup U] [Module k U]
    [Module.Finite k U] {V₁ V₂ : Submodule k U} (hc : IsCompl V₁ V₂)
    {p q : ℕ} (b₁ : Module.Basis (Fin p) k V₁) (b₂ : Module.Basis (Fin q) k V₂) (j : Fin q) :
    basisOfIsCompl hc b₁ b₂ (Fin.natAdd p j) = (b₂ j).1 := by
  simp [basisOfIsCompl, Module.Basis.mk_apply]

private theorem exists_submodule_finrank_eq {U : Type*} [AddCommGroup U] [Module k U]
    [Module.Finite k U] (S : Submodule k U) {d : ℕ} (hd : d ≤ Module.finrank k S) :
    ∃ S₀ : Submodule k U, S₀ ≤ S ∧ Module.finrank k S₀ = d := by
  let bS := Module.finBasis k S
  let f : Fin d → U := S.subtype ∘ bS ∘ Fin.castLE hd
  have hli : LinearIndependent k f :=
    (bS.linearIndependent.comp (Fin.castLE hd) (Fin.castLE_injective hd)).map'
      S.subtype S.ker_subtype
  refine ⟨Submodule.span k (Set.range f), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (bS (Fin.castLE hd i)).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

private theorem finrank_alternating_le_one_of_finrank_le {W : Type*} [AddCommGroup W]
    [Module k W] [Module.Finite k W] {m : ℕ} (hle : Module.finrank k W ≤ m) :
    Module.finrank k (W [⋀^Fin m]→ₗ[k] k) ≤ 1 := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hsub : Subsingleton (W [⋀^Fin m]→ₗ[k] k) :=
      ⟨fun a b => by rw [alternating_eq_zero_of_finrank_lt hlt a,
                         alternating_eq_zero_of_finrank_lt hlt b]⟩
    rw [Module.finrank_zero_of_subsingleton]
    omega
  · let b : Module.Basis (Fin m) k W := Module.finBasisOfFinrankEq k W heq
    let f : k →ₗ[k] (W [⋀^Fin m]→ₗ[k] k) := LinearMap.toSpanSingleton k _ b.det
    have hsurj : Function.Surjective f := fun τ => ⟨τ b, (τ.eq_smul_basis_det b).symm⟩
    calc Module.finrank k (W [⋀^Fin m]→ₗ[k] k)
        ≤ Module.finrank k k := LinearMap.finrank_le_finrank_of_surjective hsurj
      _ = 1 := Module.finrank_self k

private theorem finrank_ge_succ_of_two_forms {W : Type*} [AddCommGroup W] [Module k W]
    [Module.Finite k W] {m : ℕ} {T : Submodule k (W [⋀^Fin m]→ₗ[k] k)}
    (hT : 2 ≤ Module.finrank k T) : m + 1 ≤ Module.finrank k W := by
  by_contra hlt
  have h1 : Module.finrank k W ≤ m := by omega
  have h2 : Module.finrank k T ≤ Module.finrank k (W [⋀^Fin m]→ₗ[k] k) := Submodule.finrank_le T
  have h3 := finrank_alternating_le_one_of_finrank_le (k := k) (W := W) h1
  omega

private theorem finrank_formAlgebra_pos_of_ne_bot {W : Type*} [AddCommGroup W] [Module k W]
    [Module.Finite k W] {m : ℕ} {T : Submodule k (W [⋀^Fin m]→ₗ[k] k)} (hT : T ≠ ⊥) :
    1 ≤ Module.finrank k (FormAlgebra T) := by
  have : Module.Finite k (ExteriorAlgebra k W) :=
    Module.Finite.of_basis (Module.finBasis k W).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  obtain ⟨τ, hτT, hτ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  have hex : ∃ v : Fin m → W, τ v ≠ 0 := by
    by_contra hall; push Not at hall; exact hτ0 (AlternatingMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  have h1_ne : (Submodule.Quotient.mk (1 : ExteriorAlgebra k W) : FormAlgebra T) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    have := h0 (ExteriorAlgebra.ιMulti k m v) τ hτT
    rw [one_mul, formEval_ιMulti] at this
    exact hv this
  have : Nontrivial (FormAlgebra T) := ⟨⟨_, 0, h1_ne⟩⟩
  exact Module.finrank_pos

private theorem three_mul_two_pow_le_finrank_of_two_forms {W : Type*} [AddCommGroup W]
    [Module k W] [Module.Finite k W] {r : ℕ} (hr : 1 ≤ r)
    {S : Submodule k (W [⋀^Fin r]→ₗ[k] k)} (hS : 2 ≤ Module.finrank k S) :
    3 * 2 ^ (r - 1) ≤ Module.finrank k (FormAlgebra S) := by
  have hS_ne : S ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hS; omega
  obtain ⟨τ₁, hτ₁S, hτ₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
  have hspan_le : Submodule.span k ({τ₁} : Set _) ≤ S := by
    rw [Submodule.span_singleton_le_iff_mem]; exact hτ₁S
  by_cases hvol : IsVolumeForm τ₁
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hcodim : Module.finrank k (W ⧸ contractionKer τ₁) = s + 1 :=
      (isVolumeForm_iff_finrank_effective_eq (by omega) τ₁ hτ₁0).mp hvol
    have hnot_le : ¬ (contractionKer τ₁ ≤ commonContractionKer S) := by
      intro hle
      obtain ⟨σ, hσ⟩ := (contractionKer τ₁).mkQ.exists_rightInverse_of_surjective
        (Submodule.range_mkQ _)
      obtain ⟨hdimS', _, _⟩ := descend_finrank_and_formAlgebra σ hσ S hle
      have hle1 := Submodule.finrank_le (S.map (pullFormLinear (s + 1) σ))
      have hle2 := finrank_alternating_le_one_of_finrank_le (k := k)
        (W := W ⧸ contractionKer τ₁) hcodim.le
      omega
    rw [le_commonContractionKer_iff] at hnot_le
    push Not at hnot_le
    obtain ⟨τ₂, hτ₂S, hnot_sub⟩ := hnot_le
    obtain ⟨v, hv₁, hv₂⟩ : ∃ v ∈ contractionKer τ₁, v ∉ contractionKer τ₂ := by
      by_contra hall; push Not at hall; exact hnot_sub hall
    have hcur_ne : contractAt v τ₂ ≠ 0 := by
      intro h0
      exact hv₂ ((mem_contractionKer_iff_curryLeft τ₂ v).mpr h0)
    have hsplit := (formAlgebra_split_le S v).2
    have hτ₁_ker : Submodule.span k ({τ₁} : Set _) ≤ S ⊓ LinearMap.ker (contractAt v) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨hτ₁S, (mem_contractionKer_iff_curryLeft τ₁ v).mp hv₁⟩
    have hge_ker : 2 ^ (s + 1) ≤ Module.finrank k (FormAlgebra (S ⊓ LinearMap.ker (contractAt v))) := by
      rw [← finrank_singleFormAlgebra_of_volume τ₁ hvol]
      exact formAlgebra_finrank_mono hτ₁_ker
    have hge_map : 2 ^ s ≤ Module.finrank k (FormAlgebra (S.map (contractAt v))) := by
      cases s with
      | zero =>
        have hne_bot : S.map (contractAt v) ≠ ⊥ := by
          intro hbot
          have hmem : contractAt v τ₂ ∈ S.map (contractAt v) := ⟨τ₂, hτ₂S, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hcur_ne hmem
        simpa using finrank_formAlgebra_pos_of_ne_bot hne_bot
      | succ s' =>
        have hspan2 : Submodule.span k ({contractAt v τ₂} : Set _) ≤ S.map (contractAt v) := by
          rw [Submodule.span_singleton_le_iff_mem]
          exact ⟨τ₂, hτ₂S, rfl⟩
        exact le_trans (finrank_singleFormAlgebra_ge_two_pow (by omega) hcur_ne)
          (formAlgebra_finrank_mono hspan2)
    have harith : 3 * 2 ^ s = 2 ^ s + 2 ^ (s + 1) := by
      rw [pow_succ]; ring
    simp only [Nat.add_sub_cancel]
    omega
  · have h1 := finrank_singleFormAlgebra_nonvolume_ge hr τ₁ hτ₁0 hvol
    have h2 := formAlgebra_finrank_mono hspan_le
    change Module.finrank k (SingleFormAlgebra τ₁) ≤ Module.finrank k (FormAlgebra S) at h2
    have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow_r] at h1
    omega

private theorem exists_basis_tuple_ne_zero {U : Type*} [AddCommGroup U] [Module k U]
    {n d : ℕ} (b : Module.Basis (Fin n) k U) {δ : U [⋀^Fin d]→ₗ[k] k} (hδ : δ ≠ 0) :
    ∃ f : Fin d → Fin n, δ (b ∘ f) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hB0 : ∀ I : Finset (Fin n), formEval δ (b.ExteriorAlgebra I) = 0 := by
    intro I
    by_cases hcard : I.card = d
    · subst hcard
      let pI : Set.powersetCard (Fin n) I.card := Set.powersetCard.ofCard rfl
      change formEval δ (b.ExteriorAlgebra pI.val) = 0
      rw [ExteriorAlgebra.basis_apply_powersetCard b pI, ExteriorAlgebra.ιMulti_family,
          formEval_ιMulti]
      exact hall _
    · exact formEval_exteriorBasis_of_card_ne b δ hcard
  apply hδ
  ext w
  rw [← formEval_ιMulti, ← b.ExteriorAlgebra.sum_repr (ExteriorAlgebra.ιMulti k d w), map_sum]
  apply Finset.sum_eq_zero
  intro I _
  rw [map_smul, hB0 I, smul_zero]

/-- Contraction into `b.det` for a basis `b : Basis (Fin (d + 1)) k U` gives a linear equivalence
`U ≃ₗ[k] (U [⋀^Fin d]→ₗ[k] k)`. -/
private noncomputable def volumeContractEquiv {U : Type*} [AddCommGroup U] [Module k U]
    {d : ℕ} (b : Module.Basis (Fin (d + 1)) k U) :
    U ≃ₗ[k] (U [⋀^Fin d]→ₗ[k] k) := by
  refine LinearEquiv.ofBijective (contractForm b.det) ⟨?_, ?_⟩
  · -- Injective
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    have hcur : AlternatingMap.curryLeft b.det u = 0 := LinearMap.mem_ker.mp hu
    have hcoord : ∀ i : Fin (d + 1), b.repr u i = 0 := by
      intro i
      have h0 : b.det (Fin.cons u (b ∘ i.succAbove)) = 0 :=
        congrFun (congrArg DFunLike.coe hcur) (b ∘ i.succAbove)
      have hupd : Fin.cons u (b ∘ i.succAbove) =
          Function.update (Fin.cons (b i) (b ∘ i.succAbove) : Fin (d + 1) → U) (0 : Fin (d + 1))
            (∑ j : Fin (d + 1), b.repr u j • b j) := by
        ext r
        refine Fin.cases ?_ (fun _ => rfl) r
        simp [b.sum_repr u]
      rw [hupd, b.det.map_update_sum] at h0
      have hother : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), j ≠ i →
          b.det (Function.update (Fin.cons (b i) (b ∘ i.succAbove) : Fin (d + 1) → U)
            (0 : Fin (d + 1)) (b.repr u j • b j)) = 0 := by
        intro j _ hji
        rw [b.det.map_update_smul]
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
        have h0r : (0 : Fin (d + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
        have heq_0r : Function.update (Fin.cons (b i) (b ∘ i.succAbove) : Fin (d + 1) → U)
            (0 : Fin (d + 1)) (b (i.succAbove r)) 0 =
            Function.update (Fin.cons (b i) (b ∘ i.succAbove) : Fin (d + 1) → U)
            (0 : Fin (d + 1)) (b (i.succAbove r)) r.succ := by
          simp
        rw [b.det.map_eq_zero_of_eq _ heq_0r h0r, smul_zero]
      rw [Finset.sum_eq_single i hother (fun h => absurd (Finset.mem_univ i) h),
          b.det.map_update_smul] at h0
      have hself : Function.update (Fin.cons (b i) (b ∘ i.succAbove) : Fin (d + 1) → U)
          (0 : Fin (d + 1)) (b i) = Fin.cons (b i) (b ∘ i.succAbove) := by
        ext r; refine Fin.cases rfl (fun _ => rfl) r
      rw [hself, alternating_cons_succAbove, b.det_self, mul_one, smul_eq_mul] at h0
      have hsign_ne : (-1 : k) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      exact (mul_eq_zero.mp h0).resolve_right hsign_ne
    rw [Submodule.mem_bot, ← b.sum_repr u]
    simp [hcoord]
  · -- Surjective
    intro η
    let u : U := ∑ j : Fin (d + 1), ((-1 : k) ^ (j : ℕ) * η (b ∘ j.succAbove)) • b j
    refine ⟨u, ?_⟩
    suffices hδ : contractForm b.det u - η = 0 from sub_eq_zero.mp hδ
    have h_on_succAbove : ∀ i : Fin (d + 1),
        (contractForm b.det u - η) (b ∘ i.succAbove) = 0 := by
      intro i
      change b.det (Fin.cons u (b ∘ i.succAbove)) - η (b ∘ i.succAbove) = 0
      have hupd : Fin.cons u (b ∘ i.succAbove) =
          Function.update (Fin.cons (b i) (b ∘ i.succAbove) : Fin (d + 1) → U) (0 : Fin (d + 1))
            (∑ j : Fin (d + 1), ((-1 : k) ^ (j : ℕ) * η (b ∘ j.succAbove)) • b j) := by
        ext r; refine Fin.cases rfl (fun _ => rfl) r
      rw [hupd, b.det.map_update_sum]
      have hother : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), j ≠ i →
          b.det (Function.update (Fin.cons (b i) (b ∘ i.succAbove) : Fin (d + 1) → U)
            (0 : Fin (d + 1)) (((-1 : k) ^ (j : ℕ) * η (b ∘ j.succAbove)) • b j)) = 0 := by
        intro j _ hji
        rw [b.det.map_update_smul]
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
        have h0r : (0 : Fin (d + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
        rw [b.det.map_eq_zero_of_eq _ (by simp) h0r, smul_zero]
      rw [Finset.sum_eq_single i hother (fun h => absurd (Finset.mem_univ i) h),
          b.det.map_update_smul]
      have hself : Function.update (Fin.cons (b i) (b ∘ i.succAbove) : Fin (d + 1) → U)
          (0 : Fin (d + 1)) (b i) = Fin.cons (b i) (b ∘ i.succAbove) := by
        ext r; refine Fin.cases rfl (fun _ => rfl) r
      rw [hself, alternating_cons_succAbove, b.det_self, mul_one, smul_eq_mul,
          mul_comm _ ((-1 : k) ^ (i : ℕ)), ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    by_contra hne
    obtain ⟨f, hf⟩ := exists_basis_tuple_ne_zero b hne
    have hfinj : Function.Injective f := by
      intro r₁ r₂ hr
      by_contra hne_r
      exact hf ((contractForm b.det u - η).map_eq_zero_of_eq (b ∘ f)
        (show b (f r₁) = b (f r₂) by rw [hr]) hne_r)
    have hcard_img : (Finset.univ.image f).card = d := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    have hne_univ : Finset.univ.image f ≠ (Finset.univ : Finset (Fin (d + 1))) := by
      intro heq
      have := congrArg Finset.card heq
      simp [hcard_img] at this
    have hex_miss : ∃ i : Fin (d + 1), i ∉ Finset.univ.image f := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_of_forall hall)
    obtain ⟨i, hi_miss⟩ := hex_miss
    have himg_eq : Finset.univ.image f = (Finset.univ : Finset (Fin (d + 1))).erase i := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxi => hi_miss (hxi ▸ hx), Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i), hcard_img, Finset.card_fin]
        omega
    have hne_fi : ∀ r : Fin d, f r ≠ i := fun r hfi => by
      apply hi_miss
      rw [← hfi]
      exact Finset.mem_image_of_mem f (Finset.mem_univ r)
    let g : Fin d → Fin d := fun r => (Fin.exists_succAbove_eq (hne_fi r)).choose
    have hg_spec : ∀ r : Fin d, i.succAbove (g r) = f r := fun r =>
      (Fin.exists_succAbove_eq (hne_fi r)).choose_spec
    have hg_inj : Function.Injective g := fun r₁ r₂ h =>
      hfinj (by rw [← hg_spec r₁, ← hg_spec r₂, h])
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
    have hbf : b ∘ f = (b ∘ i.succAbove) ∘ σ := by
      ext r; change b (f r) = b (i.succAbove (g r)); rw [hg_spec]
    rw [hbf, (contractForm b.det u - η).map_perm, h_on_succAbove i, smul_zero] at hf
    exact hf rfl

private theorem seven_mul_two_pow_le_finrank_of_codim_one {U : Type*} [AddCommGroup U]
    [Module k U] [Module.Finite k U] {m : ℕ} (hm : 2 ≤ m)
    (hU : Module.finrank k U = m + 2)
    {S : Submodule k (U [⋀^Fin (m + 1)]→ₗ[k] k)} (hS : 3 ≤ Module.finrank k S) :
    7 * 2 ^ (m - 1) ≤ Module.finrank k (FormAlgebra S) := by
  have : Module.Finite k (ExteriorAlgebra k U) :=
    Module.Finite.of_basis (Module.finBasis k U).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra S) := Module.Finite.quotient _ _
  let b₀ : Module.Basis (Fin (m + 2)) k U := Module.finBasisOfFinrankEq k U hU
  let eU := volumeContractEquiv b₀
  let U_S : Submodule k U := S.comap eU.toLinearMap
  have hdim_US : Module.finrank k U_S = Module.finrank k S := by
    let i1 : U_S →ₗ[k] S :=
      { toFun := fun x => ⟨eU x.1, x.2⟩
        map_add' := fun a b => Subtype.ext (map_add eU a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul eU c a.1) }
    let i2 : S →ₗ[k] U_S :=
      { toFun := fun y => ⟨eU.symm y.1, by simp [U_S, y.2]⟩
        map_add' := fun a b => Subtype.ext (map_add eU.symm a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul eU.symm c a.1) }
    let eU_S : U_S ≃ₗ[k] S :=
      LinearEquiv.ofLinearMap i1 i2 (by ext y; simp [i1, i2]) (by ext x; simp [i1, i2])
    exact LinearEquiv.finrank_eq eU_S
  obtain ⟨V₃, hV₃_le, hV₃_dim⟩ := exists_submodule_finrank_eq U_S (by omega : 3 ≤ Module.finrank k U_S)
  obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl V₃
  have hVc_dim : Module.finrank k Vc = m - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hVc
    omega
  let bV₃ : Module.Basis (Fin 3) k V₃ := Module.finBasisOfFinrankEq k V₃ hV₃_dim
  let bVc : Module.Basis (Fin (m - 1)) k Vc := Module.finBasisOfFinrankEq k Vc hVc_dim
  let e : Module.Basis (Fin (m + 2)) k U :=
    (basisOfIsCompl hVc bV₃ bVc).reindex (finCongr (by omega : 3 + (m - 1) = m + 2))
  have hed : e.det = (e.det b₀) • b₀.det := e.det.eq_smul_basis_det b₀
  let idx0 : Fin (m + 2) := ⟨0, by omega⟩
  let idx1 : Fin (m + 2) := ⟨1, by omega⟩
  let idx2 : Fin (m + 2) := ⟨2, by omega⟩
  have he_mem : ∀ r : Fin 3,
      AlternatingMap.curryLeft e.det (e ⟨r.1, by omega⟩) ∈ S := by
    intro r
    have her : e ⟨r.1, by omega⟩ = (bV₃ r).1 := by
      simp only [e, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
      have hcast : Fin.cast (by omega : m + 2 = 3 + (m - 1)) ⟨r.1, by omega⟩ =
          Fin.castAdd (m - 1) r := Fin.ext rfl
      rw [hcast, basisOfIsCompl_castAdd]
    have hmem_US : (bV₃ r).1 ∈ U_S := hV₃_le (bV₃ r).2
    have hmem_S : AlternatingMap.curryLeft b₀.det (bV₃ r).1 ∈ S := hmem_US
    have hcur_smul : AlternatingMap.curryLeft e.det (bV₃ r).1 =
        (e.det b₀) • AlternatingMap.curryLeft b₀.det (bV₃ r).1 := by
      ext w
      conv_lhs => rw [hed]
      rfl
    rw [her, hcur_smul]
    exact S.smul_mem _ hmem_S
  let top3 : Finset (Fin (m + 2)) := {idx0, idx1, idx2}
  let Idx := { I : Finset (Fin (m + 2)) // ¬ (top3 ⊆ I) }
  let fam : Idx → FormAlgebra S := fun I => Submodule.Quotient.mk (e.ExteriorAlgebra I.1)
  have hli : LinearIndependent k fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hI_mem : ∑ I : Idx, c I • e.ExteriorAlgebra I.1 ∈ formIdealSubmodule S := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
      exact hc
    intro I₀
    have hnot : ¬ (top3 ⊆ I₀.1) := I₀.2
    rw [Finset.not_subset] at hnot
    obtain ⟨r_idx, hr_top, hr_not_I₀⟩ := hnot
    have hr_lt3 : r_idx.1 < 3 := by
      simp only [top3, Finset.mem_insert, Finset.mem_singleton] at hr_top
      rcases hr_top with rfl | rfl | rfl
      · change 0 < 3; omega
      · change 1 < 3; omega
      · change 2 < 3; omega
    let τ_r := AlternatingMap.curryLeft e.det (e r_idx)
    have hτ_r : τ_r ∈ S := he_mem ⟨r_idx.1, hr_lt3⟩
    let J₀ : Finset (Fin (m + 2)) := I₀.1ᶜ.erase r_idx
    have h0 := hI_mem (e.ExteriorAlgebra J₀) τ_r hτ_r
    rw [Finset.sum_mul, map_sum] at h0
    have hother : ∀ I ∈ (Finset.univ : Finset Idx), I ≠ I₀ →
        formEval τ_r ((c I • e.ExteriorAlgebra I.1) * e.ExteriorAlgebra J₀) = 0 := by
      intro I _ hne
      rw [smul_mul_assoc, map_smul, ← formEval_ι_mul, ← mul_assoc, ← exteriorBasis_singleton]
      by_cases h1 : Disjoint ({r_idx} : Finset _) I.1
      · by_cases h2 : Disjoint I.1 J₀
        · have hsub : I.1 ⊆ I₀.1 := by
            intro x hx
            by_contra hx0
            have hxr : x ≠ r_idx := fun h =>
              Finset.disjoint_left.mp h1 (Finset.mem_singleton_self r_idx) (h ▸ hx)
            have hxJ : x ∈ J₀ := Finset.mem_erase.mpr ⟨hxr, Finset.mem_compl.mpr hx0⟩
            exact Finset.disjoint_left.mp h2 hx hxJ
          have hcard_lt : I.1.card < I₀.1.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Subtype.coe_ne_coe.mpr hne⟩)
          have hJ₀_card : J₀.card = (m + 2) - I₀.1.card - 1 := by
            have hr_compl : r_idx ∈ I₀.1ᶜ := Finset.mem_compl.mpr hr_not_I₀
            rw [Finset.card_erase_of_mem hr_compl, Finset.card_compl, Fintype.card_fin]
          have hr_not_J₀ : r_idx ∉ J₀ := Finset.notMem_erase _ _
          have hdisj_rI : Disjoint ({r_idx} : Finset _) I.1 := h1
          let p1 : Set.powersetCard (Fin (m + 2)) ({r_idx} : Finset _).card :=
            Set.powersetCard.ofCard rfl
          let p2 : Set.powersetCard (Fin (m + 2)) I.1.card := Set.powersetCard.ofCard rfl
          have hmul1 := ExteriorAlgebra.basis_mul_of_disjoint e p1 p2 hdisj_rI
          change e.ExteriorAlgebra {r_idx} * e.ExteriorAlgebra I.1 = _ at hmul1
          have hval1 : (Set.powersetCard.disjUnion (s := p1) (t := p2) hdisj_rI).val =
              insert r_idx I.1 := by
            simp [Set.powersetCard.disjUnion, p1, p2]
          rw [hmul1, hval1, Units.smul_def, smul_mul_assoc, map_zsmul]
          have hr_not_I : r_idx ∉ I.1 := Finset.disjoint_singleton_left.mp h1
          have hcard_ne : (insert r_idx I.1).card + J₀.card ≠ m + 2 := by
            rw [Finset.card_insert_of_notMem hr_not_I, hJ₀_card]
            have hI₀_le : I₀.1.card ≤ m + 1 := by
              have hle := Finset.card_le_card (Finset.subset_erase.mpr
                ⟨Finset.subset_univ I₀.1, hr_not_I₀⟩)
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin] at hle
              omega
            omega
          rw [formEval_exteriorBasis_mul_of_card_ne e e.det hcard_ne, smul_zero, smul_zero]
        · rw [mul_assoc, exteriorBasis_mul_not_disjoint e h2, mul_zero, map_zero, smul_zero]
      · rw [exteriorBasis_mul_not_disjoint e h1, zero_mul, map_zero, smul_zero]
    rw [Finset.sum_eq_single I₀ hother (fun h => absurd (Finset.mem_univ I₀) h),
        smul_mul_assoc, map_smul, smul_eq_mul, ← formEval_ι_mul, ← mul_assoc,
        ← exteriorBasis_singleton] at h0
    have hdisj1 : Disjoint ({r_idx} : Finset _) I₀.1 :=
      Finset.disjoint_singleton_left.mpr hr_not_I₀
    let p1 : Set.powersetCard (Fin (m + 2)) ({r_idx} : Finset _).card :=
      Set.powersetCard.ofCard rfl
    let p2 : Set.powersetCard (Fin (m + 2)) I₀.1.card := Set.powersetCard.ofCard rfl
    have hmul1 := ExteriorAlgebra.basis_mul_of_disjoint e p1 p2 hdisj1
    change e.ExteriorAlgebra {r_idx} * e.ExteriorAlgebra I₀.1 = _ at hmul1
    have hval1 : (Set.powersetCard.disjUnion (s := p1) (t := p2) hdisj1).val =
        insert r_idx I₀.1 := by
      simp [Set.powersetCard.disjUnion, p1, p2]
    rw [hmul1, hval1, Units.smul_def, smul_mul_assoc, map_zsmul] at h0
    have hdisj2 : Disjoint (insert r_idx I₀.1) J₀ := by
      rw [Finset.disjoint_insert_left]
      refine ⟨Finset.notMem_erase _ _, ?_⟩
      exact Disjoint.mono_right (Finset.erase_subset _ _) disjoint_compl_right
    have hunion : insert r_idx I₀.1 ∪ J₀ = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, J₀, Finset.mem_erase, Finset.mem_compl,
        Finset.mem_univ, iff_true]
      tauto
    have htop_ne : formEval e.det (e.ExteriorAlgebra (insert r_idx I₀.1 ∪ J₀)) ≠ 0 := by
      rw [hunion, formEval_exteriorBasis_eq_apply_of_image e e.det id Function.injective_id
        (by simp)]
      change e.det e ≠ 0
      rw [e.det_self]
      exact one_ne_zero
    have hmul_ne := formEval_exteriorBasis_mul_disjoint_ne_zero e e.det hdisj2 htop_ne
    have hunit_ne : (((Set.powersetCard.permOfDisjoint (s := p1) (t := p2) hdisj1).sign : ℤ) •
        formEval e.det (e.ExteriorAlgebra (insert r_idx I₀.1) * e.ExteriorAlgebra J₀)) ≠ 0 := by
      rcases Int.units_eq_one_or
        (Set.powersetCard.permOfDisjoint (s := p1) (t := p2) hdisj1).sign with h | h <;>
        simpa [h] using hmul_ne
    exact (mul_eq_zero.mp h0).resolve_right hunit_ne
  have hcard_le := hli.fintype_card_le_finrank
  -- Count card Idx = 2^(m + 2) - 2^(m - 1) = 7 * 2^(m - 1)
  have hcard_Idx : Fintype.card Idx = 7 * 2 ^ (m - 1) := by
    classical
    let S_good := (Finset.univ : Finset (Finset (Fin (m + 2)))).filter (fun I => ¬ (top3 ⊆ I))
    let S_bad := (Finset.univ : Finset (Finset (Fin (m + 2)))).filter (fun I => top3 ⊆ I)
    have hIdx_eq : Fintype.card Idx = S_good.card := Fintype.card_subtype _
    have hgood_compl : S_good = S_badᶜ := by
      ext I; simp [S_good, S_bad]
    have hgood_card : S_good.card = 2 ^ (m + 2) - S_bad.card := by
      rw [hgood_compl, Finset.card_compl, Fintype.card_finset, Fintype.card_fin]
    let emb_tail : Fin (m - 1) ↪ Fin (m + 2) :=
      ⟨fun i => ⟨i.1 + 3, by omega⟩, fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hbad_card : S_bad.card = (Finset.univ : Finset (Finset (Fin (m - 1)))).card := by
      symm
      refine Finset.card_bij (fun (A : Finset (Fin (m - 1))) _ => top3 ∪ A.map emb_tail)
        (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
        (fun A₁ _ A₂ _ heq => ?_)
        (fun I hI => ?_)
      · ext i
        have hdisj : ∀ B : Finset (Fin (m - 1)), emb_tail i ∉ top3 := by
          intro _
          simp only [top3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          change ¬ (i.1 + 3 = 0 ∨ i.1 + 3 = 1 ∨ i.1 + 3 = 2)
          omega
        have h1 := Finset.ext_iff.mp heq (emb_tail i)
        simp only [Finset.mem_union, hdisj A₁, false_or] at h1
        have hmem_map : ∀ B : Finset (Fin (m - 1)), emb_tail i ∈ B.map emb_tail ↔ i ∈ B :=
          fun B => Finset.mem_map' emb_tail
        rwa [hmem_map A₁, hmem_map A₂] at h1
      · have hsub : top3 ⊆ I := (Finset.mem_filter.mp hI).2
        let A : Finset (Fin (m - 1)) :=
          Finset.univ.filter (fun i => emb_tail i ∈ I)
        refine ⟨A, Finset.mem_univ _, ?_⟩
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, A]
        constructor
        · rintro (hx3 | ⟨i, hiI, rfl⟩)
          · exact hsub hx3
          · exact hiI
        · intro hxI
          by_cases hlt : x.1 < 3
          · left
            simp only [top3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            change x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2
            omega
          · right
            have hx_eq : emb_tail ⟨x.1 - 3, by omega⟩ = x :=
              Fin.ext (by change (x.1 - 3) + 3 = x.1; omega)
            exact ⟨⟨x.1 - 3, by omega⟩, hx_eq.symm ▸ hxI, hx_eq⟩
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hbad_card
    have harith : 2 ^ (m + 2) = 8 * 2 ^ (m - 1) := by
      have hm2 : m + 2 = (m - 1) + 3 := by omega
      rw [hm2, pow_add]; ring
    rw [hIdx_eq]
    omega
  omega

private theorem two_volumes_plus_third_ge_two_pow {W : Type*} [AddCommGroup W] [Module k W]
    [Module.Finite k W] {m : ℕ} (hm : 2 ≤ m) (hW : m + 3 ≤ Module.finrank k W)
    {T : Submodule k (W [⋀^Fin (m + 1)]→ₗ[k] k)} (hT : Module.finrank k T = 3)
    {τ₁ τ₂ : W [⋀^Fin (m + 1)]→ₗ[k] k} (hτ₁T : τ₁ ∈ T) (hτ₂T : τ₂ ∈ T)
    (hvol₁ : IsVolumeForm τ₁) (hvol₂ : IsVolumeForm τ₂)
    (hdisj_ker : contractionKer τ₁ ⊓ contractionKer τ₂ = ⊥) :
    2 ^ (m + 2) ≤ Module.finrank k (FormAlgebra T) := by
  have : Module.Finite k (ExteriorAlgebra k W) :=
    Module.Finite.of_basis (Module.finBasis k W).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  set B_sub := contractionKer τ₁
  set A_sub := contractionKer τ₂
  set n := Module.finrank k W
  set b₀ := n - (m + 1)
  have hb₀2 : 2 ≤ b₀ := by omega
  have hcodimB : Module.finrank k (W ⧸ B_sub) = m + 1 :=
    (isVolumeForm_iff_finrank_effective_eq (by omega) τ₁ hvol₁.1).mp hvol₁
  have hcodimA : Module.finrank k (W ⧸ A_sub) = m + 1 :=
    (isVolumeForm_iff_finrank_effective_eq (by omega) τ₂ hvol₂.1).mp hvol₂
  have hdimB : Module.finrank k B_sub = b₀ := by
    have := Submodule.finrank_quotient_add_finrank B_sub; omega
  have hdimA : Module.finrank k A_sub = b₀ := by
    have := Submodule.finrank_quotient_add_finrank A_sub; omega
  have hAB_disj : Disjoint A_sub B_sub := disjoint_iff.mpr (by rw [inf_comm]; exact hdisj_ker)
  have hdimAB : Module.finrank k (A_sub ⊔ B_sub : Submodule k W) = 2 * b₀ := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A_sub B_sub
    rw [disjoint_iff.mp hAB_disj, finrank_bot, add_zero, hdimA, hdimB] at this
    omega
  have h2b₀_le : 2 * b₀ ≤ n := by
    rw [← hdimAB]; exact Submodule.finrank_le _
  have hb₀_le : b₀ ≤ m + 1 := by omega
  obtain ⟨C_sub, hC_compl⟩ := Submodule.exists_isCompl (A_sub ⊔ B_sub)
  have hdimC : Module.finrank k C_sub = m + 1 - b₀ := by
    have := Submodule.finrank_add_eq_of_isCompl hC_compl
    omega
  -- Build combined basis e : Basis (Fin n) k W adapted to A ⊕ B ⊕ C
  let bA : Module.Basis (Fin b₀) k A_sub := Module.finBasisOfFinrankEq k A_sub hdimA
  let bB : Module.Basis (Fin b₀) k B_sub := Module.finBasisOfFinrankEq k B_sub hdimB
  let bC : Module.Basis (Fin (m + 1 - b₀)) k C_sub := Module.finBasisOfFinrankEq k C_sub hdimC
  let A_in_AB : Submodule k (A_sub ⊔ B_sub : Submodule k W) :=
    A_sub.comap (A_sub ⊔ B_sub).subtype
  let B_in_AB : Submodule k (A_sub ⊔ B_sub : Submodule k W) :=
    B_sub.comap (A_sub ⊔ B_sub).subtype
  have hAB_compl : IsCompl A_in_AB B_in_AB := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨x, hx⟩ ⟨hxA, hxB⟩
      have h0 : x = 0 := hAB_disj.le_bot ⟨hxA, hxB⟩
      exact Subtype.ext h0
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, hx⟩ _
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      have ha' : (⟨a, Submodule.mem_sup_left ha⟩ : (A_sub ⊔ B_sub : Submodule k W)) ∈ A_in_AB := ha
      have hb' : (⟨b, Submodule.mem_sup_right hb⟩ : (A_sub ⊔ B_sub : Submodule k W)) ∈ B_in_AB := hb
      exact Submodule.add_mem_sup ha' hb'
  let bA' : Module.Basis (Fin b₀) k A_in_AB :=
    bA.map { toFun := fun x => ⟨⟨x.1, Submodule.mem_sup_left x.2⟩, x.2⟩
             invFun := fun y => ⟨y.1.1, y.2⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl }
  let bB' : Module.Basis (Fin b₀) k B_in_AB :=
    bB.map { toFun := fun x => ⟨⟨x.1, Submodule.mem_sup_right x.2⟩, x.2⟩
             invFun := fun y => ⟨y.1.1, y.2⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl }
  let bAB : Module.Basis (Fin (b₀ + b₀)) k (A_sub ⊔ B_sub : Submodule k W) :=
    basisOfIsCompl hAB_compl bA' bB'
  let e : Module.Basis (Fin n) k W :=
    (basisOfIsCompl hC_compl bAB bC).reindex
      (finCongr (by omega : (b₀ + b₀) + (m + 1 - b₀) = n))
  classical
  let setA : Finset (Fin n) := Finset.univ.filter (fun i => i.1 < b₀)
  let setB : Finset (Fin n) := Finset.univ.filter (fun i => b₀ ≤ i.1 ∧ i.1 < 2 * b₀)
  let setC : Finset (Fin n) := Finset.univ.filter (fun i => 2 * b₀ ≤ i.1)
  have he_memA : ∀ i ∈ setA, e i ∈ A_sub := by
    intro i hi
    have hlt : i.1 < b₀ := (Finset.mem_filter.mp hi).2
    simp only [e, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
    let i0 : Fin b₀ := ⟨i.1, hlt⟩
    have h1 : Fin.cast (by omega : n = (b₀ + b₀) + (m + 1 - b₀)) i =
        Fin.castAdd (m + 1 - b₀) (Fin.castAdd b₀ i0) := Fin.ext rfl
    rw [h1, basisOfIsCompl_castAdd, basisOfIsCompl_castAdd]
    exact (bA i0).2
  have he_memB : ∀ i ∈ setB, e i ∈ B_sub := by
    intro i hi
    have hbounds := (Finset.mem_filter.mp hi).2
    simp only [e, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
    let i0 : Fin b₀ := ⟨i.1 - b₀, by omega⟩
    have h1 : Fin.cast (by omega : n = (b₀ + b₀) + (m + 1 - b₀)) i =
        Fin.castAdd (m + 1 - b₀) (Fin.natAdd b₀ i0) :=
      Fin.ext (by simp [i0]; omega)
    rw [h1, basisOfIsCompl_castAdd, basisOfIsCompl_natAdd]
    exact (bB i0).2
  have hdisj_AB : Disjoint setA setB := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hdisj_AC : Disjoint setA setC := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hdisj_BC : Disjoint setB setC := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  -- Evaluate τ₁ on setA ∪ setC ≠ 0, and τ₂ on setB ∪ setC ≠ 0
  have hAC_compl : setA ∪ setC = setBᶜ := by
    ext i; simp only [Finset.mem_union, Finset.mem_compl, setA, setB, setC, Finset.mem_filter,
      Finset.mem_univ, true_and]; omega
  have hBC_compl : setB ∪ setC = setAᶜ := by
    ext i; simp only [Finset.mem_union, Finset.mem_compl, setA, setB, setC, Finset.mem_filter,
      Finset.mem_univ, true_and]; omega
  have hsetA_card : setA.card = b₀ := by
    have hbij : setA.card = (Finset.univ : Finset (Fin b₀)).card := by
      symm
      refine Finset.card_bij (fun (j : Fin b₀) _ => (⟨j.1, by omega⟩ : Fin n))
        (fun j _ => by simp [setA, j.2])
        (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsetB_card : setB.card = b₀ := by
    have hbij : setB.card = (Finset.univ : Finset (Fin b₀)).card := by
      symm
      refine Finset.card_bij (fun (j : Fin b₀) _ => (⟨b₀ + j.1, by omega⟩ : Fin n))
        (fun j _ => by simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun j₁ _ j₂ _ h => Fin.ext (by
          have := congrArg (Fin.val : Fin n → ℕ) h; dsimp at this; omega))
        (fun i hi => by
          have hb := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1 - b₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hAC_card : (setA ∪ setC).card = m + 1 := by
    rw [hAC_compl, Finset.card_compl, Fintype.card_fin, hsetB_card]; omega
  have hBC_card : (setB ∪ setC).card = m + 1 := by
    rw [hBC_compl, Finset.card_compl, Fintype.card_fin, hsetA_card]; omega
  have hsetC_card : setC.card = m + 1 - b₀ := by
    have := Finset.card_union_of_disjoint hdisj_AC
    omega
  have hτ₁_AC_ne : formEval τ₁ (e.ExteriorAlgebra (setA ∪ setC)) ≠ 0 := by
    intro h0
    obtain ⟨U₁, hU₁⟩ : ∃ U₁ : Finset (Fin n), formEval τ₁ (e.ExteriorAlgebra U₁) ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨f, hf⟩ := exists_basis_tuple_ne_zero e hvol₁.1
      have hfinj : Function.Injective f := fun a b h => by
        by_contra hne
        exact hf (τ₁.map_eq_zero_of_eq (e ∘ f) (show e (f a) = e (f b) by rw [h]) hne)
      exact ((formEval_exteriorBasis_eq_apply_of_image e τ₁ f hfinj rfl).mpr hf)
        (hall (Finset.univ.image f))
    have hU₁_card : U₁.card = m + 1 := by
      by_contra hne; exact hU₁ (formEval_exteriorBasis_of_card_ne e τ₁ hne)
    have hU₁_disjB : Disjoint U₁ setB := by
      rw [Finset.disjoint_left]
      intro i hiU hiB
      have := formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e τ₁ hiU (he_memB i hiB) 1
      rw [mul_one] at this
      exact hU₁ this
    have hU₁_sub : U₁ ⊆ setA ∪ setC := by
      rw [hAC_compl]
      intro x hxU
      rw [Finset.mem_compl]
      exact Finset.disjoint_left.mp hU₁_disjB hxU
    have hU₁_eq : U₁ = setA ∪ setC :=
      Finset.eq_of_subset_of_card_le hU₁_sub (by omega)
    exact hU₁ (hU₁_eq ▸ h0)
  have hτ₂_BC_ne : formEval τ₂ (e.ExteriorAlgebra (setB ∪ setC)) ≠ 0 := by
    intro h0
    obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Finset (Fin n), formEval τ₂ (e.ExteriorAlgebra U₂) ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨f, hf⟩ := exists_basis_tuple_ne_zero e hvol₂.1
      have hfinj : Function.Injective f := fun a b h => by
        by_contra hne
        exact hf (τ₂.map_eq_zero_of_eq (e ∘ f) (show e (f a) = e (f b) by rw [h]) hne)
      exact ((formEval_exteriorBasis_eq_apply_of_image e τ₂ f hfinj rfl).mpr hf)
        (hall (Finset.univ.image f))
    have hU₂_card : U₂.card = m + 1 := by
      by_contra hne; exact hU₂ (formEval_exteriorBasis_of_card_ne e τ₂ hne)
    have hU₂_disjA : Disjoint U₂ setA := by
      rw [Finset.disjoint_left]
      intro i hiU hiA
      have := formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e τ₂ hiU (he_memA i hiA) 1
      rw [mul_one] at this
      exact hU₂ this
    have hU₂_sub : U₂ ⊆ setB ∪ setC := by
      rw [hBC_compl]
      intro x hxU
      rw [Finset.mem_compl]
      exact Finset.disjoint_left.mp hU₂_disjA hxU
    have hU₂_eq : U₂ = setB ∪ setC :=
      Finset.eq_of_subset_of_card_le hU₂_sub (by omega)
    exact hU₂ (hU₂_eq ▸ h0)
  -- Notice setA is nonempty (b₀ ≥ 2), so τ₂ vanishes on setA ∪ setC, and τ₁ vanishes on setB ∪ setC!
  have hτ₂_AC_zero : formEval τ₂ (e.ExteriorAlgebra (setA ∪ setC)) = 0 := by
    have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ setA := by simp [setA]; omega
    have := formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e τ₂
      (Finset.mem_union_left setC h0_mem) (he_memA _ h0_mem) 1
    rwa [mul_one] at this
  have hτ₁_BC_zero : formEval τ₁ (e.ExteriorAlgebra (setB ∪ setC)) = 0 := by
    have hb_mem : (⟨b₀, by omega⟩ : Fin n) ∈ setB := by simp [setB]; omega
    have := formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e τ₁
      (Finset.mem_union_left setC hb_mem) (he_memB _ hb_mem) 1
    rwa [mul_one] at this
  -- Pick τ₃ ∈ T with τ₃ = 0 on B_ext (setA ∪ setC) and B_ext (setB ∪ setC), τ₃ ≠ 0
  let span12 : Submodule k (W [⋀^Fin (m + 1)]→ₗ[k] k) := Submodule.span k {τ₁, τ₂}
  have hspan12_le : span12 ≤ T := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [hτ₁T, hτ₂T]
  have hdim12 : Module.finrank k span12 ≤ 2 := by
    let f12 : (k × k) →ₗ[k] span12 :=
      { toFun := fun p =>
          ⟨p.1 • τ₁ + p.2 • τ₂,
            span12.add_mem (span12.smul_mem p.1 (Submodule.subset_span (Or.inl rfl)))
              (span12.smul_mem p.2 (Submodule.subset_span (Or.inr rfl)))⟩
        map_add' := fun p q => Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun c p => Subtype.ext (by simp [smul_add, mul_smul]) }
    have hsurj12 : Function.Surjective f12 := by
      rintro ⟨x, hx⟩
      refine Submodule.span_induction ?_ ⟨(0, 0), Subtype.ext (by simp [f12])⟩
        (fun a b _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, Subtype.ext (by
          have hp' : p.1 • τ₁ + p.2 • τ₂ = a := congrArg Subtype.val hp
          have hq' : q.1 • τ₁ + q.2 • τ₂ = b := congrArg Subtype.val hq
          change (p.1 + q.1) • τ₁ + (p.2 + q.2) • τ₂ = a + b
          rw [← hp', ← hq']
          simp [add_smul]; abel)⟩)
        (fun c a _ ⟨p, hp⟩ => ⟨c • p, Subtype.ext (by
          have hp' : p.1 • τ₁ + p.2 • τ₂ = a := congrArg Subtype.val hp
          change (c * p.1) • τ₁ + (c * p.2) • τ₂ = c • a
          rw [← hp']
          simp [smul_add, mul_smul])⟩) hx
      rintro _ (rfl | rfl)
      · exact ⟨(1, 0), Subtype.ext (by simp [f12])⟩
      · exact ⟨(0, 1), Subtype.ext (by simp [f12])⟩
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj12
    rw [Module.finrank_prod, Module.finrank_self] at hle
    omega
  have hnot_T_le : ¬ (T ≤ span12) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨τ₃_raw, hτ₃_rawT, hτ₃_not12⟩ : ∃ τ₃_raw ∈ T, τ₃_raw ∉ span12 := by
    by_contra hall; push Not at hall; exact hnot_T_le hall
  let c₁ := (formEval τ₁ (e.ExteriorAlgebra (setA ∪ setC)))⁻¹ *
    formEval τ₃_raw (e.ExteriorAlgebra (setA ∪ setC))
  let c₂ := (formEval τ₂ (e.ExteriorAlgebra (setB ∪ setC)))⁻¹ *
    formEval τ₃_raw (e.ExteriorAlgebra (setB ∪ setC))
  let τ₃ := τ₃_raw - c₁ • τ₁ - c₂ • τ₂
  have hτ₃T : τ₃ ∈ T :=
    T.sub_mem (T.sub_mem hτ₃_rawT (T.smul_mem c₁ hτ₁T)) (T.smul_mem c₂ hτ₂T)
  have hτ₃_ne : τ₃ ≠ 0 := by
    intro h0
    apply hτ₃_not12
    have hraw : τ₃_raw = c₁ • τ₁ + c₂ • τ₂ := by
      have h1 : τ₃_raw - c₁ • τ₁ = c₂ • τ₂ := sub_eq_zero.mp h0
      have h2 : τ₃_raw = c₂ • τ₂ + c₁ • τ₁ := sub_eq_iff_eq_add.mp h1
      exact h2.trans (add_comm _ _)
    rw [hraw]
    exact span12.add_mem (span12.smul_mem c₁ (Submodule.subset_span (Or.inl rfl)))
      (span12.smul_mem c₂ (Submodule.subset_span (Or.inr rfl)))
  have hformEval_sub : ∀ (η₁ η₂ : W [⋀^Fin (m + 1)]→ₗ[k] k) (z : ExteriorAlgebra k W),
      formEval (η₁ - η₂) z = formEval η₁ z - formEval η₂ z := by
    intro η₁ η₂ z
    have h : (fun i : ℕ => if hi : i = m + 1 then hi ▸ (η₁ - η₂) else 0) =
        (fun i : ℕ => if hi : i = m + 1 then hi ▸ η₁ else 0) -
        (fun i : ℕ => if hi : i = m + 1 then hi ▸ η₂ else 0) := by
      ext i v
      by_cases hi : i = m + 1
      · subst hi; simp
      · simp [hi]
    dsimp only [formEval]; rw [h, map_sub]; rfl
  have hτ₃_AC : formEval τ₃ (e.ExteriorAlgebra (setA ∪ setC)) = 0 := by
    simp only [τ₃, hformEval_sub, formEval_smul, hτ₂_AC_zero, mul_zero, sub_zero, c₁]
    rw [mul_comm (formEval τ₁ _)⁻¹, mul_assoc, inv_mul_cancel₀ hτ₁_AC_ne, mul_one, sub_self]
  have hτ₃_BC : formEval τ₃ (e.ExteriorAlgebra (setB ∪ setC)) = 0 := by
    simp only [τ₃, hformEval_sub, formEval_smul, hτ₁_BC_zero, mul_zero, sub_zero, c₂]
    rw [mul_comm (formEval τ₂ _)⁻¹, mul_assoc, inv_mul_cancel₀ hτ₂_BC_ne, mul_one, sub_self]
  -- Pick U₀ with formEval τ₃ (B_ext U₀) ≠ 0
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Finset (Fin n), formEval τ₃ (e.ExteriorAlgebra U₀) ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨f, hf⟩ := exists_basis_tuple_ne_zero e hτ₃_ne
    have hfinj : Function.Injective f := fun a b h => by
      by_contra hne
      exact hf (τ₃.map_eq_zero_of_eq (e ∘ f) (show e (f a) = e (f b) by rw [h]) hne)
    exact ((formEval_exteriorBasis_eq_apply_of_image e τ₃ f hfinj rfl).mpr hf)
      (hall (Finset.univ.image f))
  have hU₀_card : U₀.card = m + 1 := by
    by_contra hne; exact hU₀ (formEval_exteriorBasis_of_card_ne e τ₃ hne)
  have hU₀_not_AC : ¬ (U₀ ⊆ setA ∪ setC) := fun hsub =>
    hU₀ ((Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ hτ₃_AC)
  have hU₀_not_BC : ¬ (U₀ ⊆ setB ∪ setC) := fun hsub =>
    hU₀ ((Finset.eq_of_subset_of_card_le hsub (by omega)) ▸ hτ₃_BC)
  rw [Finset.not_subset] at hU₀_not_AC hU₀_not_BC
  obtain ⟨j₀, hj₀U, hj₀_notAC⟩ := hU₀_not_AC
  obtain ⟨i₀, hi₀U, hi₀_notBC⟩ := hU₀_not_BC
  have hj₀B : j₀ ∈ setB := by rw [hAC_compl, Finset.mem_compl] at hj₀_notAC; exact not_not.mp hj₀_notAC
  have hi₀A : i₀ ∈ setA := by rw [hBC_compl, Finset.mem_compl] at hi₀_notBC; exact not_not.mp hi₀_notBC
  have hij₀ : i₀ ≠ j₀ := fun h => Finset.disjoint_left.mp hdisj_AB hi₀A (h ▸ hj₀B)
  let R₀ : Finset (Fin n) := (U₀.erase i₀).erase j₀
  have hR₀_card : R₀.card = m - 1 := by
    have hj₀_er : j₀ ∈ U₀.erase i₀ := Finset.mem_erase.mpr ⟨hij₀.symm, hj₀U⟩
    rw [Finset.card_erase_of_mem hj₀_er, Finset.card_erase_of_mem hi₀U, hU₀_card]
    omega
  -- Three disjoint families of subsets of Fin n:
  -- Fam1: S ⊆ setA ∪ setC (2^(m + 1))
  -- Fam2: S ⊆ setB ∪ setC with ¬(S ⊆ setC) (2^(m + 1) - 2^(m + 1 - b₀))
  -- Fam3: {i₀, j₀} ∪ D with D ⊆ R₀ (2^(m - 1))
  let Fam1 := { S : Finset (Fin n) // S ⊆ setA ∪ setC }
  let Fam2 := { S : Finset (Fin n) // S ⊆ setB ∪ setC ∧ ¬ (S ⊆ setC) }
  let Fam3 := { D : Finset (Fin n) // D ⊆ R₀ }
  let Idx := Fam1 ⊕ Fam2 ⊕ Fam3
  let setOfIdx : Idx → Finset (Fin n)
    | Sum.inl S => S.1
    | Sum.inr (Sum.inl S) => S.1
    | Sum.inr (Sum.inr D) => insert i₀ (insert j₀ D.1)
  let fam : Idx → FormAlgebra T := fun x =>
    Submodule.Quotient.mk (e.ExteriorAlgebra (setOfIdx x))
  have hli : LinearIndependent k fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmemI : ∑ x : Idx, g x • e.ExteriorAlgebra (setOfIdx x) ∈ formIdealSubmodule T := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
      exact hg
    -- Step 1: Kill Fam1 using τ₁ (since Fam2 and Fam3 every element meets setB!)
    have hmeetsB_2 : ∀ S : Fam2, ∃ b ∈ S.1, b ∈ setB := by
      intro S
      obtain ⟨b, hbS, hb_notC⟩ := Finset.not_subset.mp S.2.2
      exact ⟨b, hbS, (Finset.mem_union.mp (S.2.1 hbS)).resolve_right hb_notC⟩
    have hmeetsB_3 : ∀ D : Fam3, j₀ ∈ insert i₀ (insert j₀ D.1) ∧ j₀ ∈ setB :=
      fun _ => ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hj₀B⟩
    have hg1 : ∀ S₀ : Fam1, g (Sum.inl S₀) = 0 := by
      intro S₀
      let J := (setA ∪ setC) \ S₀.1
      have h0 := hmemI (e.ExteriorAlgebra J) τ₁ hτ₁T
      rw [Finset.sum_mul, map_sum] at h0
      have hother : ∀ x ∈ (Finset.univ : Finset Idx), x ≠ Sum.inl S₀ →
          formEval τ₁ ((g x • e.ExteriorAlgebra (setOfIdx x)) * e.ExteriorAlgebra J) = 0 := by
        intro x _ hne
        rw [smul_mul_assoc, map_smul]
        rcases x with S | (S | D)
        · dsimp only [setOfIdx]
          have hneS : S.1 ≠ S₀.1 := Subtype.coe_ne_coe.mpr fun h => hne (congrArg Sum.inl h)
          by_cases hdisj : Disjoint S.1 J
          · have hsub : S.1 ⊆ S₀.1 := fun a ha => by
              by_contra hna
              exact Finset.disjoint_left.mp hdisj ha (Finset.mem_sdiff.mpr ⟨S.2 ha, hna⟩)
            have hlt : S.1.card < S₀.1.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneS⟩)
            have hJcard : S₀.1.card + J.card = m + 1 := by
              rw [add_comm, Finset.card_sdiff_add_card_eq_card S₀.2, hAC_card]
            rw [formEval_exteriorBasis_mul_of_card_ne e τ₁ (by omega), smul_zero]
          · rw [exteriorBasis_mul_not_disjoint e hdisj, map_zero, smul_zero]
        · obtain ⟨b, hbS, hbB⟩ := hmeetsB_2 S
          rw [formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e τ₁ hbS
            (he_memB b hbB), smul_zero]
        · rw [formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e τ₁
            (hmeetsB_3 D).1 (he_memB j₀ hj₀B), smul_zero]
      rw [Finset.sum_eq_single (Sum.inl S₀) hother (fun h => absurd (Finset.mem_univ _) h),
          smul_mul_assoc, map_smul, smul_eq_mul] at h0
      have hdisj : Disjoint S₀.1 J := Finset.disjoint_sdiff
      have hunion : S₀.1 ∪ J = setA ∪ setC := Finset.union_sdiff_of_subset S₀.2
      exact (mul_eq_zero.mp h0).resolve_right
        (formEval_exteriorBasis_mul_disjoint_ne_zero e τ₁ hdisj (hunion ▸ hτ₁_AC_ne))
    -- Step 2: Now Fam1 coeffs are 0! Kill Fam2 using τ₂ (since Fam3 meets setA at i₀!)
    have hg2 : ∀ S₀ : Fam2, g (Sum.inr (Sum.inl S₀)) = 0 := by
      intro S₀
      let J := (setB ∪ setC) \ S₀.1
      have h0 := hmemI (e.ExteriorAlgebra J) τ₂ hτ₂T
      rw [Finset.sum_mul, map_sum] at h0
      have hother : ∀ x ∈ (Finset.univ : Finset Idx), x ≠ Sum.inr (Sum.inl S₀) →
          formEval τ₂ ((g x • e.ExteriorAlgebra (setOfIdx x)) * e.ExteriorAlgebra J) = 0 := by
        intro x _ hne
        rcases x with S | (S | D)
        · rw [hg1 S, zero_smul, zero_mul, map_zero]
        · dsimp only [setOfIdx]
          rw [smul_mul_assoc, map_smul]
          have hneS : S.1 ≠ S₀.1 := Subtype.coe_ne_coe.mpr fun h =>
            hne (congrArg (Sum.inr ∘ Sum.inl) h)
          by_cases hdisj : Disjoint S.1 J
          · have hsub : S.1 ⊆ S₀.1 := fun a ha => by
              by_contra hna
              exact Finset.disjoint_left.mp hdisj ha (Finset.mem_sdiff.mpr ⟨S.2.1 ha, hna⟩)
            have hlt : S.1.card < S₀.1.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneS⟩)
            have hJcard : S₀.1.card + J.card = m + 1 := by
              rw [add_comm, Finset.card_sdiff_add_card_eq_card S₀.2.1, hBC_card]
            rw [formEval_exteriorBasis_mul_of_card_ne e τ₂ (by omega), smul_zero]
          · rw [exteriorBasis_mul_not_disjoint e hdisj, map_zero, smul_zero]
        · rw [smul_mul_assoc, map_smul,
              formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e τ₂
                (Finset.mem_insert_self i₀ _) (he_memA i₀ hi₀A), smul_zero]
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl S₀)) hother
          (fun h => absurd (Finset.mem_univ _) h),
          smul_mul_assoc, map_smul, smul_eq_mul] at h0
      have hdisj : Disjoint S₀.1 J := Finset.disjoint_sdiff
      have hunion : S₀.1 ∪ J = setB ∪ setC := Finset.union_sdiff_of_subset S₀.2.1
      exact (mul_eq_zero.mp h0).resolve_right
        (formEval_exteriorBasis_mul_disjoint_ne_zero e τ₂ hdisj (hunion ▸ hτ₂_BC_ne))
    -- Step 3: Now Fam1 and Fam2 coeffs are 0! Kill Fam3 using τ₃!
    have hg3 : ∀ D₀ : Fam3, g (Sum.inr (Sum.inr D₀)) = 0 := by
      intro D₀
      let J := R₀ \ D₀.1
      have hi₀_notR : i₀ ∉ R₀ := fun h =>
        (Finset.mem_erase.mp (Finset.erase_subset j₀ _ h)).1 rfl
      have hj₀_notR : j₀ ∉ R₀ := Finset.notMem_erase j₀ _
      have h0 := hmemI (e.ExteriorAlgebra J) τ₃ hτ₃T
      rw [Finset.sum_mul, map_sum] at h0
      have hother : ∀ x ∈ (Finset.univ : Finset Idx), x ≠ Sum.inr (Sum.inr D₀) →
          formEval τ₃ ((g x • e.ExteriorAlgebra (setOfIdx x)) * e.ExteriorAlgebra J) = 0 := by
        intro x _ hne
        rcases x with S | (S | D)
        · rw [hg1 S, zero_smul, zero_mul, map_zero]
        · rw [hg2 S, zero_smul, zero_mul, map_zero]
        · dsimp only [setOfIdx]
          rw [smul_mul_assoc, map_smul]
          have hneD : D.1 ≠ D₀.1 := Subtype.coe_ne_coe.mpr fun h =>
            hne (congrArg (Sum.inr ∘ Sum.inr) h)
          by_cases hdisj : Disjoint (insert i₀ (insert j₀ D.1)) J
          · have hsub : D.1 ⊆ D₀.1 := fun a ha => by
              by_contra hna
              have haJ : a ∈ J := Finset.mem_sdiff.mpr ⟨D.2 ha, hna⟩
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)) haJ
            have hlt : D.1.card < D₀.1.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneD⟩)
            have hi₀_notD : i₀ ∉ insert j₀ D.1 := by
              rw [Finset.mem_insert, not_or]
              exact ⟨hij₀, fun h => hi₀_notR (D.2 h)⟩
            have hj₀_notD : j₀ ∉ D.1 := fun h => hj₀_notR (D.2 h)
            have hDcard : (insert i₀ (insert j₀ D.1)).card = D.1.card + 2 := by
              rw [Finset.card_insert_of_notMem hi₀_notD, Finset.card_insert_of_notMem hj₀_notD]
            have hJcard : D₀.1.card + J.card = m - 1 := by
              rw [add_comm, Finset.card_sdiff_add_card_eq_card D₀.2, hR₀_card]
            rw [formEval_exteriorBasis_mul_of_card_ne e τ₃ (by omega), smul_zero]
          · rw [exteriorBasis_mul_not_disjoint e hdisj, map_zero, smul_zero]
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr D₀)) hother
          (fun h => absurd (Finset.mem_univ _) h),
          smul_mul_assoc, map_smul, smul_eq_mul] at h0
      have hdisj : Disjoint (insert i₀ (insert j₀ D₀.1)) J := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
        refine ⟨fun h => hi₀_notR (Finset.sdiff_subset h),
                fun h => hj₀_notR (Finset.sdiff_subset h),
                Finset.disjoint_sdiff⟩
      have hunion : insert i₀ (insert j₀ D₀.1) ∪ J = U₀ := by
        have h1 : D₀.1 ∪ J = R₀ := Finset.union_sdiff_of_subset D₀.2
        have h2 : insert i₀ (insert j₀ D₀.1) ∪ J = insert i₀ (insert j₀ (D₀.1 ∪ J)) := by
          ext x; simp
        rw [h2, h1]
        have hj₀_er : j₀ ∈ U₀.erase i₀ := Finset.mem_erase.mpr ⟨hij₀.symm, hj₀U⟩
        simp only [R₀, Finset.insert_erase hj₀_er, Finset.insert_erase hi₀U]
      exact (mul_eq_zero.mp h0).resolve_right
        (formEval_exteriorBasis_mul_disjoint_ne_zero e τ₃ hdisj (hunion ▸ hU₀))
    intro x
    rcases x with S | (S | D)
    · exact hg1 S
    · exact hg2 S
    · exact hg3 D
  -- Count Fintype.card Idx = 2^(m+1) + (2^(m+1) - 2^(m+1-b₀)) + 2^(m-1) ≥ 2^(m+2)
  have hcard_le := hli.fintype_card_le_finrank
  have hcard1 : Fintype.card Fam1 = 2 ^ (m + 1) := by
    rw [Fintype.card_subtype]
    have heq : Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ setA ∪ setC) =
        (setA ∪ setC).powerset := by ext S; simp
    rw [heq, Finset.card_powerset, hAC_card]
  have hcard3 : Fintype.card Fam3 = 2 ^ (m - 1) := by
    rw [Fintype.card_subtype]
    have heq : Finset.univ.filter (fun D : Finset (Fin n) => D ⊆ R₀) = R₀.powerset := by
      ext D; simp
    rw [heq, Finset.card_powerset, hR₀_card]
  have hcard2 : Fintype.card Fam2 = 2 ^ (m + 1) - 2 ^ (m + 1 - b₀) := by
    rw [Fintype.card_subtype]
    have heq : Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ setB ∪ setC ∧ ¬ (S ⊆ setC)) =
        (setB ∪ setC).powerset \ setC.powerset := by
      ext S; simp
    have hsub_pow : setC.powerset ⊆ (setB ∪ setC).powerset :=
      Finset.powerset_mono.mpr Finset.subset_union_right
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_pow, Finset.card_powerset,
        Finset.card_powerset, hBC_card, hsetC_card]
  have hcard_Idx : Fintype.card Idx =
      2 ^ (m + 1) + (2 ^ (m + 1) - 2 ^ (m + 1 - b₀)) + 2 ^ (m - 1) := by
    dsimp only [Idx]
    rw [Fintype.card_sum, Fintype.card_sum, hcard1, hcard2, hcard3, add_assoc]
  have hpow_le1 : 2 ^ (m + 1 - b₀) ≤ 2 ^ (m - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow_le2 : 2 ^ (m + 1 - b₀) ≤ 2 ^ (m + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow_m2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
    rw [pow_succ, mul_two]
  omega

private theorem det_update_basis_perm {A : Type*} [AddCommGroup A] [Module k A]
    {N : ℕ} (e : Module.Basis (Fin N) k A) (σ : Equiv.Perm (Fin N)) (s : Fin N) (z : A) :
    e.det (Function.update (e ∘ σ) s z) =
      ((Equiv.Perm.sign σ : ℤ) : k) * e.repr z (σ s) := by
  conv_lhs => rw [← e.sum_repr z]
  rw [e.det.map_update_sum]
  have hother : ∀ i ∈ (Finset.univ : Finset (Fin N)), i ≠ σ s →
      e.det (Function.update (e ∘ σ) s (e.repr z i • e i)) = 0 := by
    intro i _ hne
    rw [e.det.map_update_smul]
    have hts : s ≠ σ.symm i := fun h => hne (by
      have h' := congrArg σ h
      simpa using h'.symm)
    have heq_st : Function.update (e ∘ σ) s (e i) s =
        Function.update (e ∘ σ) s (e i) (σ.symm i) := by
      simp [Function.update_of_ne hts.symm]
    rw [e.det.map_eq_zero_of_eq _ heq_st hts, smul_zero]
  rw [Finset.sum_eq_single (σ s) hother (fun h => absurd (Finset.mem_univ _) h),
      e.det.map_update_smul]
  have hself : Function.update (e ∘ σ) s (e (σ s)) = e ∘ σ := by
    ext t
    by_cases ht : t = s
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  rw [hself, e.det.map_perm, e.det_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [Units.smul_def, h]; simp
  · rw [Units.smul_def, h]; simp

private theorem exists_perm_three {N : ℕ} (hN : 3 ≤ N)
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin N),
      σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b ∧ σ ⟨2, by omega⟩ = c := by
  classical
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  let S_src : Finset (Fin N) := {i0, i1, i2}
  let S_dst : Finset (Fin N) := {a, b, c}
  have hcard_src : S_src.card = 3 := by
    have h01 : i0 ∉ ({i1, i2} : Finset (Fin N)) := by
      simp [i0, i1, i2, Fin.ext_iff]
    have h12 : i1 ∉ ({i2} : Finset (Fin N)) := by
      simp [i1, i2, Fin.ext_iff]
    rw [Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h12, Finset.card_singleton]
  have hcard_dst : S_dst.card = 3 := by
    have ha : a ∉ ({b, c} : Finset (Fin N)) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset (Fin N)) := by simp [hbc]
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]
  have hcard_compl : Fintype.card (S_srcᶜ : Finset (Fin N)) =
      Fintype.card (S_dstᶜ : Finset (Fin N)) := by
    simp [hcard_src, hcard_dst]
  let e_compl := Fintype.equivOfCardEq hcard_compl
  let f : Fin N → Fin N := fun x =>
    if hx0 : x = i0 then a
    else if hx1 : x = i1 then b
    else if hx2 : x = i2 then c
    else (e_compl ⟨x, by
      simp only [Finset.mem_compl, S_src, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hx0, hx1, hx2⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hmem_compl : ∀ (z : Fin N) (hz0 : z ≠ i0) (hz1 : z ≠ i1) (hz2 : z ≠ i2),
        (e_compl ⟨z, by
          simp only [Finset.mem_compl, S_src, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hz0, hz1, hz2⟩⟩).1 ∉ S_dst := by
      intro z hz0 hz1 hz2
      exact Finset.mem_compl.mp (e_compl ⟨z, by
        simp only [Finset.mem_compl, S_src, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hz0, hz1, hz2⟩⟩).2
    have ha_mem : a ∈ S_dst := by simp [S_dst]
    have hb_mem : b ∈ S_dst := by simp [S_dst]
    have hc_mem : c ∈ S_dst := by simp [S_dst]
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    by_cases hx0 : x = i0 <;> by_cases hy0 : y = i0
    · rw [hx0, hy0]
    · subst hx0
      by_cases hy1 : y = i1
      · subst hy1; simp [f, h01.symm] at hxy; exact absurd hxy hab
      · by_cases hy2 : y = i2
        · subst hy2; simp [f, h02.symm, h12.symm] at hxy; exact absurd hxy hac
        · simp [f, hy0, hy1, hy2] at hxy
          exact absurd (hxy ▸ ha_mem) (hmem_compl y hy0 hy1 hy2)
    · subst hy0
      by_cases hx1 : x = i1
      · subst hx1; simp [f, h01.symm] at hxy; exact absurd hxy.symm hab
      · by_cases hx2 : x = i2
        · subst hx2; simp [f, h02.symm, h12.symm] at hxy; exact absurd hxy.symm hac
        · simp [f, hx0, hx1, hx2] at hxy
          exact absurd (hxy.symm ▸ ha_mem) (hmem_compl x hx0 hx1 hx2)
    · by_cases hx1 : x = i1 <;> by_cases hy1 : y = i1
      · rw [hx1, hy1]
      · subst hx1
        by_cases hy2 : y = i2
        · subst hy2; simp [f, h01.symm, h02.symm, h12.symm] at hxy; exact absurd hxy hbc
        · simp [f, h01.symm, hy0, hy1, hy2] at hxy
          exact absurd (hxy ▸ hb_mem) (hmem_compl y hy0 hy1 hy2)
      · subst hy1
        by_cases hx2 : x = i2
        · subst hx2; simp [f, h01.symm, h02.symm, h12.symm] at hxy; exact absurd hxy.symm hbc
        · simp [f, h01.symm, hx0, hx1, hx2] at hxy
          exact absurd (hxy.symm ▸ hb_mem) (hmem_compl x hx0 hx1 hx2)
      · by_cases hx2 : x = i2 <;> by_cases hy2 : y = i2
        · rw [hx2, hy2]
        · subst hx2
          simp [f, h02.symm, h12.symm, hy0, hy1, hy2] at hxy
          exact absurd (hxy ▸ hc_mem) (hmem_compl y hy0 hy1 hy2)
        · subst hy2
          simp [f, h02.symm, h12.symm, hx0, hx1, hx2] at hxy
          exact absurd (hxy.symm ▸ hc_mem) (hmem_compl x hx0 hx1 hx2)
        · simp [f, hx0, hx1, hx2, hy0, hy1, hy2] at hxy
          exact hxy
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, ?_, ?_, ?_⟩
  · change f i0 = a; simp [f]
  · change f i1 = b; simp [f, i0, i1, Fin.ext_iff]
  · change f i2 = c; simp [f, i0, i1, i2, Fin.ext_iff]

/-- If `T'` is a 3-dimensional space of `m`-forms (`m ≥ 2`) on an `(m + 1)`-dimensional space `A`
and `L : A →ₗ[k] A` commutes between slots 0 and 1 of every `α ∈ T'`, then `L` is scalar. -/
private theorem scalar_of_commute_three_codim_one {A : Type*} [AddCommGroup A] [Module k A]
    [Module.Finite k A] {m : ℕ} (hm : 2 ≤ m) (hA : Module.finrank k A = m + 1)
    {T' : Submodule k (A [⋀^Fin m]→ₗ[k] k)} (hT' : Module.finrank k T' = 3)
    (L : A →ₗ[k] A)
    (hcomm : ∀ α ∈ T', ∀ a : Fin m → A,
      α (Function.update a ⟨0, by omega⟩ (L (a ⟨0, by omega⟩))) =
        α (Function.update a ⟨1, by omega⟩ (L (a ⟨1, by omega⟩)))) :
    ∃ c : k, L = c • LinearMap.id := by
  let s0 : Fin m := ⟨0, by omega⟩
  let s1 : Fin m := ⟨1, by omega⟩
  let b₀ : Module.Basis (Fin (m + 1)) k A := Module.finBasisOfFinrankEq k A hA
  let eA := volumeContractEquiv b₀
  let V₃ : Submodule k A := T'.comap eA.toLinearMap
  have hV₃_dim : Module.finrank k V₃ = 3 := by
    let i1 : V₃ →ₗ[k] T' :=
      { toFun := fun x => ⟨eA x.1, x.2⟩
        map_add' := fun a b => Subtype.ext (map_add eA a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul eA c a.1) }
    let i2 : T' →ₗ[k] V₃ :=
      { toFun := fun y => ⟨eA.symm y.1, by simp [V₃, y.2]⟩
        map_add' := fun a b => Subtype.ext (map_add eA.symm a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul eA.symm c a.1) }
    let eV₃ : V₃ ≃ₗ[k] T' :=
      LinearEquiv.ofLinearMap i1 i2 (by ext y; simp [i1, i2]) (by ext x; simp [i1, i2])
    rw [← hT']
    exact LinearEquiv.finrank_eq eV₃
  obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl V₃
  have hVc_dim : Module.finrank k Vc = m - 2 := by
    have := Submodule.finrank_add_eq_of_isCompl hVc
    omega
  let bV₃ : Module.Basis (Fin 3) k V₃ := Module.finBasisOfFinrankEq k V₃ hV₃_dim
  let bVc : Module.Basis (Fin (m - 2)) k Vc := Module.finBasisOfFinrankEq k Vc hVc_dim
  let e : Module.Basis (Fin (m + 1)) k A :=
    (basisOfIsCompl hVc bV₃ bVc).reindex (finCongr (by omega : 3 + (m - 2) = m + 1))
  have hed : e.det = (e.det b₀) • b₀.det := e.det.eq_smul_basis_det b₀
  have he_mem : ∀ r : Fin (m + 1), r.1 < 3 → AlternatingMap.curryLeft e.det (e r) ∈ T' := by
    intro r hr
    let r3 : Fin 3 := ⟨r.1, hr⟩
    have her : e r = (bV₃ r3).1 := by
      simp only [e, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
      have hcast : Fin.cast (by omega : m + 1 = 3 + (m - 2)) r = Fin.castAdd (m - 2) r3 :=
        Fin.ext rfl
      rw [hcast, basisOfIsCompl_castAdd]
    have hmem_T' : AlternatingMap.curryLeft b₀.det (bV₃ r3).1 ∈ T' := (bV₃ r3).2
    have hcur_smul : AlternatingMap.curryLeft e.det (bV₃ r3).1 =
        (e.det b₀) • AlternatingMap.curryLeft b₀.det (bV₃ r3).1 := by
      ext w
      conv_lhs => rw [hed]
      rfl
    rw [her, hcur_smul]
    exact T'.smul_mem _ hmem_T'
  let M (i j : Fin (m + 1)) : k := e.repr (L (e j)) i
  have hpick_not_two : ∀ (x y : Fin (m + 1)),
      ∃ r : Fin (m + 1), r.1 < 3 ∧ r ≠ x ∧ r ≠ y := by
    intro x y
    let r0 : Fin (m + 1) := ⟨0, by omega⟩
    let r1 : Fin (m + 1) := ⟨1, by omega⟩
    let r2 : Fin (m + 1) := ⟨2, by omega⟩
    have h01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
    have h02 : r0 ≠ r2 := by simp [r0, r2, Fin.ext_iff]
    have h12 : r1 ≠ r2 := by simp [r1, r2, Fin.ext_iff]
    by_cases h0 : r0 ≠ x ∧ r0 ≠ y
    · exact ⟨r0, by dsimp [r0]; omega, h0⟩
    · by_cases h1 : r1 ≠ x ∧ r1 ≠ y
      · exact ⟨r1, by dsimp [r1]; omega, h1⟩
      · refine ⟨r2, by dsimp [r2]; omega, ?_⟩
        rw [not_and_or, not_ne_iff, not_ne_iff] at h0 h1
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact absurd (h0.trans h1.symm) h01
        · subst h0; subst h1; exact ⟨h02.symm, h12.symm⟩
        · subst h0; subst h1; exact ⟨h12.symm, h02.symm⟩
        · exact absurd (h0.trans h1.symm) h01
  have hdiag_eq : ∀ j₁ j₂ : Fin (m + 1), M j₁ j₁ = M j₂ j₂ := by
    intro j₁ j₂
    by_cases hj : j₁ = j₂
    · rw [hj]
    · obtain ⟨r, hr3, hrj₁, hrj₂⟩ := hpick_not_two j₁ j₂
      obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three (by omega : 3 ≤ m + 1) hrj₁ hrj₂ hj
      let w : Fin m → A := fun t => e (σ t.succ)
      have hcons : Fin.cons (e r) w = e ∘ σ := by
        ext s; refine Fin.cases ?_ (fun _ => rfl) s
        change e r = e (σ ⟨0, by omega⟩); rw [hσ0]
      have h1 := hcomm (AlternatingMap.curryLeft e.det (e r)) (he_mem r hr3) w
      change e.det (Fin.cons (e r) (Function.update w s0 (L (w s0)))) =
          e.det (Fin.cons (e r) (Function.update w s1 (L (w s1)))) at h1
      have hw0 : w s0 = e j₁ := by
        change e (σ ⟨1, by omega⟩) = e j₁; rw [hσ1]
      have hw1 : w s1 = e j₂ := by
        change e (σ ⟨2, by omega⟩) = e j₂; rw [hσ2]
      have hlhs : Fin.cons (e r) (Function.update w s0 (L (w s0))) =
          Function.update (e ∘ σ) ⟨1, by omega⟩ (L (e j₁)) := by
        rw [← hcons, hw0]
        ext s; refine Fin.cases rfl (fun t => ?_) s
        by_cases ht : t = s0
        · subst ht; rfl
        · have hts : t.succ ≠ ⟨1, by omega⟩ := fun h => ht (Fin.ext (by
            have := congrArg Fin.val h; dsimp [s0] at this ⊢; omega))
          simp [Function.update_of_ne ht, Function.update_of_ne hts]
      have hrhs : Fin.cons (e r) (Function.update w s1 (L (w s1))) =
          Function.update (e ∘ σ) ⟨2, by omega⟩ (L (e j₂)) := by
        rw [← hcons, hw1]
        ext s; refine Fin.cases rfl (fun t => ?_) s
        by_cases ht : t = s1
        · subst ht; rfl
        · have hts : t.succ ≠ ⟨2, by omega⟩ := fun h => ht (Fin.ext (by
            have := congrArg Fin.val h; dsimp [s1] at this ⊢; omega))
          simp [Function.update_of_ne ht, Function.update_of_ne hts]
      rw [hlhs, hrhs, det_update_basis_perm, det_update_basis_perm, hσ1, hσ2] at h1
      have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : k) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      exact mul_left_cancel₀ hsign_ne h1
  have hoff_lt3 : ∀ (r i : Fin (m + 1)), r.1 < 3 → i ≠ r → M i r = 0 := by
    intro r i hr3 hir
    obtain ⟨c, _, hcr, hci⟩ := hpick_not_two r i
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three (by omega : 3 ≤ m + 1) hir.symm hcr.symm hci.symm
    let w : Fin m → A := fun t => e (σ t.succ)
    let w' : Fin m → A := Function.update w s0 (e r)
    have hcons : Fin.cons (e r) w = e ∘ σ := by
      ext s; refine Fin.cases ?_ (fun _ => rfl) s
      change e r = e (σ ⟨0, by omega⟩); rw [hσ0]
    have h1 := hcomm (AlternatingMap.curryLeft e.det (e r)) (he_mem r hr3) w'
    change e.det (Fin.cons (e r) (Function.update w' s0 (L (w' s0)))) =
        e.det (Fin.cons (e r) (Function.update w' s1 (L (w' s1)))) at h1
    have hw'0 : w' s0 = e r := by simp [w']
    have hlhs : Fin.cons (e r) (Function.update w' s0 (L (w' s0))) =
        Function.update (e ∘ σ) ⟨1, by omega⟩ (L (e r)) := by
      rw [← hcons, hw'0]
      ext s; refine Fin.cases rfl (fun t => ?_) s
      by_cases ht : t = s0
      · subst ht; rfl
      · have hts : t.succ ≠ ⟨1, by omega⟩ := fun h => ht (Fin.ext (by
          have := congrArg Fin.val h; dsimp [s0] at this ⊢; omega))
        simp [w', Function.update_of_ne ht, Function.update_of_ne hts]
    have hrhs_zero : e.det (Fin.cons (e r) (Function.update w' s1 (L (w' s1)))) = 0 := by
      have h01 : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      refine e.det.map_eq_zero_of_eq _ ?_ h01
      change e r = (Function.update w' s1 (L (w' s1))) s0
      have h01' : s0 ≠ s1 := by simp [s0, s1, Fin.ext_iff]
      rw [Function.update_of_ne h01', hw'0]
    rw [hlhs, hrhs_zero, det_update_basis_perm, hσ1] at h1
    have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : k) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact (mul_eq_zero.mp h1).resolve_left hsign_ne
  have hoff : ∀ i j : Fin (m + 1), i ≠ j → M i j = 0 := by
    intro i j hij
    by_cases hj3 : j.1 < 3
    · exact hoff_lt3 j i hj3 hij
    · let r0 : Fin (m + 1) := ⟨0, by omega⟩
      let r1 : Fin (m + 1) := ⟨1, by omega⟩
      let r2 : Fin (m + 1) := ⟨2, by omega⟩
      have h01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
      have h02 : r0 ≠ r2 := by simp [r0, r2, Fin.ext_iff]
      have h12 : r1 ≠ r2 := by simp [r1, r2, Fin.ext_iff]
      have hex_a : ∃ a₁ a₂ : Fin (m + 1),
          a₁.1 < 3 ∧ a₂.1 < 3 ∧ a₁ ≠ a₂ ∧ a₁ ≠ i ∧ a₂ ≠ i := by
        by_cases hi0 : i = r0
        · exact ⟨r1, r2, by dsimp [r1]; omega, by dsimp [r2]; omega, h12,
            fun h => h01 (hi0 ▸ h.symm), fun h => h02 (hi0 ▸ h.symm)⟩
        · by_cases hi1 : i = r1
          · exact ⟨r0, r2, by dsimp [r0]; omega, by dsimp [r2]; omega, h02,
              fun h => hi0 h.symm, fun h => h12 (hi1 ▸ h.symm)⟩
          · exact ⟨r0, r1, by dsimp [r0]; omega, by dsimp [r1]; omega, h01,
              fun h => hi0 h.symm, fun h => hi1 h.symm⟩
      obtain ⟨a₁, a₂, ha₁3, ha₂3, ha₁₂, ha₁i, ha₂i⟩ := hex_a
      obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three (by omega : 3 ≤ m + 1) ha₁i ha₁₂ ha₂i.symm
      let w : Fin m → A := fun t => e (σ t.succ)
      let w' : Fin m → A := Function.update w s0 (e j)
      have hcons : Fin.cons (e a₁) w = e ∘ σ := by
        ext s; refine Fin.cases ?_ (fun _ => rfl) s
        change e a₁ = e (σ ⟨0, by omega⟩); rw [hσ0]
      have h1 := hcomm (AlternatingMap.curryLeft e.det (e a₁)) (he_mem a₁ ha₁3) w'
      change e.det (Fin.cons (e a₁) (Function.update w' s0 (L (w' s0)))) =
          e.det (Fin.cons (e a₁) (Function.update w' s1 (L (w' s1)))) at h1
      have hw'0 : w' s0 = e j := by simp [w']
      have hlhs : Fin.cons (e a₁) (Function.update w' s0 (L (w' s0))) =
          Function.update (e ∘ σ) ⟨1, by omega⟩ (L (e j)) := by
        rw [← hcons, hw'0]
        ext s; refine Fin.cases rfl (fun t => ?_) s
        by_cases ht : t = s0
        · subst ht; rfl
        · have hts : t.succ ≠ ⟨1, by omega⟩ := fun h => ht (Fin.ext (by
            have := congrArg Fin.val h; dsimp [s0] at this ⊢; omega))
          simp [w', Function.update_of_ne ht, Function.update_of_ne hts]
      have hrhs_zero : e.det (Fin.cons (e a₁) (Function.update w' s1 (L (w' s1)))) = 0 := by
        let tj : Fin (m + 1) := σ.symm j
        have htj0 : tj ≠ ⟨0, by omega⟩ := fun h => by
          have : j = a₁ := by rw [← σ.apply_symm_apply j]; change σ tj = a₁; rw [h, hσ0]
          omega
        have htj1 : tj ≠ ⟨1, by omega⟩ := fun h => by
          have : j = i := by rw [← σ.apply_symm_apply j]; change σ tj = i; rw [h, hσ1]
          exact hij this.symm
        have htj2 : tj ≠ ⟨2, by omega⟩ := fun h => by
          have : j = a₂ := by rw [← σ.apply_symm_apply j]; change σ tj = a₂; rw [h, hσ2]
          omega
        have h1_ne_tj : (⟨1, by omega⟩ : Fin (m + 1)) ≠ tj := htj1.symm
        refine e.det.map_eq_zero_of_eq _ ?_ h1_ne_tj
        have hslot1 : (Fin.cons (e a₁) (Function.update w' s1 (L (w' s1))) : Fin (m + 1) → A)
            ⟨1, by omega⟩ = e j := by
          change (Function.update w' s1 (L (w' s1))) s0 = e j
          have h01' : s0 ≠ s1 := by simp [s0, s1, Fin.ext_iff]
          rw [Function.update_of_ne h01', hw'0]
        obtain ⟨tj', htj'_eq⟩ := Fin.exists_succ_eq.mpr htj0
        have htj'_ne0 : tj' ≠ s0 := fun h => htj1 (by rw [← htj'_eq, h]; rfl)
        have htj'_ne1 : tj' ≠ s1 := fun h => htj2 (by rw [← htj'_eq, h]; rfl)
        have hslot_tj : (Fin.cons (e a₁) (Function.update w' s1 (L (w' s1))) : Fin (m + 1) → A)
            tj = e j := by
          rw [← htj'_eq]
          change (Function.update w' s1 (L (w' s1))) tj' = e j
          rw [Function.update_of_ne htj'_ne1]
          simp only [w', Function.update_of_ne htj'_ne0, w]
          rw [htj'_eq]
          change e (σ tj) = e j
          rw [σ.apply_symm_apply]
        rw [hslot1, hslot_tj]
      rw [hlhs, hrhs_zero, det_update_basis_perm, hσ1] at h1
      have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : k) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      exact (mul_eq_zero.mp h1).resolve_left hsign_ne
  let c : k := M ⟨0, by omega⟩ ⟨0, by omega⟩
  refine ⟨c, ?_⟩
  apply e.ext
  intro j
  rw [LinearMap.smul_apply, LinearMap.id_apply, ← e.sum_repr (L (e j))]
  have hother : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), i ≠ j →
      e.repr (L (e j)) i • e i = 0 := by
    intro i _ hij
    change M i j • e i = 0
    rw [hoff i j hij, zero_smul]
  rw [Finset.sum_eq_single j hother (fun h => absurd (Finset.mem_univ j) h)]
  change M j j • e j = c • e j
  rw [hdiag_eq j ⟨0, by omega⟩]

set_option maxHeartbeats 2400000 in
/-- **Core algebraic dimension bound for 3-spaces of forms.** Over an infinite field `k`, if `T` is
a `≥ 3`-dimensional space of alternating `m`-forms (`m ≥ 1`) on `W` with `commonContractionKer T = ⊥`
and `m + 2 ≤ finrank k W`, then `2 ^ (m + 1) ≤ finrank k (FormAlgebra T)`. -/
private theorem two_pow_le_finrank_formAlgebra_of_three_forms [Infinite k] :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
        (T : Submodule k (W [⋀^Fin m]→ₗ[k] k)),
        commonContractionKer T = ⊥ →
        3 ≤ Module.finrank k T →
        m + 2 ≤ Module.finrank k W →
        2 ^ (m + 1) ≤ Module.finrank k (FormAlgebra T) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 W _ _ _ T hcomm hT3 hW
    have : Module.Finite k (ExteriorAlgebra k W) :=
      Module.Finite.of_basis (Module.finBasis k W).ExteriorAlgebra
    have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
    rcases eq_or_lt_of_le hm1 with rfl | hm2_lt
    · -- Case m = 1: degree 0 (dim 1) + degree 1 (dim finrank W ≥ 3) ≥ 4 = 2^2
      let L₁ : (k × W) →ₗ[k] FormAlgebra T :=
        { toFun := fun p =>
            Submodule.Quotient.mk (algebraMap k _ p.1 + ExteriorAlgebra.ι k p.2)
          map_add' := fun p q => by
            rw [← Submodule.Quotient.mk_add]
            congr 1
            simp only [Prod.fst_add, Prod.snd_add, map_add]
            abel
          map_smul' := fun c p => by
            rw [← Submodule.Quotient.mk_smul]
            congr 1
            simp [Algebra.algebraMap_eq_smul_one, smul_add, mul_smul] }
      have hL₁_inj : Function.Injective L₁ := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨c, w⟩ hker
        have hI : algebraMap k (ExteriorAlgebra k W) c + ExteriorAlgebra.ι k w ∈
            formIdealSubmodule T :=
          (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hker)
        have h0_deg : algebraMap k (ExteriorAlgebra k W) c ∈ ⋀[k]^0 W := by
          rw [Algebra.algebraMap_eq_smul_one, ← ExteriorAlgebra.ιMulti_span_fixedDegree k 0]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨![], rfl⟩)
        have hw_mem : w ∈ commonContractionKer T := by
          rw [commonContractionKer, Submodule.mem_iInf]
          rintro ⟨τ, hτ⟩
          rw [mem_contractionKer_iff_curryLeft]
          ext v
          have hv0 : v = ![] := by ext i; exact i.elim0
          rw [hv0]
          change τ (Fin.cons w ![]) = 0
          have h1 := hI 1 τ hτ
          rw [mul_one, map_add,
              formEval_eq_zero_of_mem_exteriorPower_ne τ (by decide : 0 ≠ 1) h0_deg,
              zero_add, ← mul_one (ExteriorAlgebra.ι k w), formEval_ι_mul] at h1
          have h1' : ExteriorAlgebra.ιMulti k 0 (![] : Fin 0 → W) = 1 :=
            ExteriorAlgebra.ιMulti_zero_apply _
          rw [← h1', formEval_ιMulti] at h1
          exact h1
        rw [hcomm, Submodule.mem_bot] at hw_mem
        subst hw_mem
        rw [map_zero, add_zero] at hI
        have hT_ne : T ≠ ⊥ := by intro h; rw [h, finrank_bot] at hT3; omega
        obtain ⟨τ, hτT, hτ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
        have hex : ∃ v : Fin 1 → W, τ v ≠ 0 := by
          by_contra hall; push Not at hall; exact hτ0 (AlternatingMap.ext hall)
        obtain ⟨v, hv⟩ := hex
        have hc0 := hI (ExteriorAlgebra.ιMulti k 1 v) τ hτT
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
            formEval_ιMulti, smul_eq_mul] at hc0
        have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_right hv
        subst hc; rfl
      have hle := LinearMap.finrank_le_finrank_of_injective hL₁_inj
      rw [Module.finrank_prod, Module.finrank_self] at hle
      omega
    · have hm2 : 2 ≤ m := hm2_lt
      rcases eq_or_lt_of_le hm2 with rfl | hm3_lt
      · -- Case m = 2: degree 0 (1) + degree 1 (finrank W ≥ 4) + degree 2 (≥ 3) ≥ 8
        have : Module.Free k T := Module.Free.of_divisionRing k T
        let bT := Module.finBasis k T
        let f : Fin 3 → (W [⋀^Fin 2]→ₗ[k] k) := fun j => (bT (Fin.castLE hT3 j)).1
        have hf_mem : ∀ j : Fin 3, f j ∈ T := fun j => (bT (Fin.castLE hT3 j)).2
        have hf_li : LinearIndependent k f := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hT0 : ∑ j : Fin 3, c j • bT (Fin.castLE hT3 j) = 0 := Subtype.ext (by simpa [f] using hc)
          have hrep : bT.repr (∑ j : Fin 3, c j • bT (Fin.castLE hT3 j)) = 0 := by rw [hT0, map_zero]
          rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
            Module.Basis.repr_self, Module.Basis.repr_self, Module.Basis.repr_self] at hrep
          intro j
          have hj := congrArg (fun u => u (Fin.castLE hT3 j)) hrep
          simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
            zero_apply] at hj
          fin_cases j <;> simp [Fin.ext_iff] at hj <;> exact hj
        let bW := Module.finBasis k W
        let Pair := Fin (Module.finrank k W) × Fin (Module.finrank k W)
        let pairElem (p : Pair) : ExteriorAlgebra k W :=
          ExteriorAlgebra.ι k (bW p.1) * ExteriorAlgebra.ι k (bW p.2)
        have hpair_deg : ∀ p : Pair, pairElem p ∈ ⋀[k]^2 W := fun p =>
          SetLike.GradedMul.mul_mem (ι_mem_exteriorPower_one (bW p.1))
            (ι_mem_exteriorPower_one (bW p.2))
        have hpair_eval : ∀ (τ : W [⋀^Fin 2]→ₗ[k] k) (p : Pair),
            formEval τ (pairElem p) = τ ![bW p.1, bW p.2] := by
          intro τ p
          have hm2 : ExteriorAlgebra.ιMulti k 2 ![bW p.1, bW p.2] = pairElem p := by
            rw [ExteriorAlgebra.ιMulti_succ_apply]
            have ht1 : Matrix.vecTail ![bW p.1, bW p.2] = ![bW p.2] := by
              ext i; fin_cases i; rfl
            rw [ht1, ExteriorAlgebra.ιMulti_succ_apply]
            have ht0 : Matrix.vecTail ![bW p.2] = ![] := by ext i; exact i.elim0
            rw [ht0, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
            rfl
          rw [← hm2, formEval_ιMulti]
        let embed₂ : (Pair → k) →ₗ[k] ExteriorAlgebra k W :=
          { toFun := fun g => ∑ p : Pair, g p • pairElem p
            map_add' := fun g₁ g₂ => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun c g => by simp [Finset.smul_sum, mul_smul] }
        have hembed_deg : ∀ g : Pair → k, embed₂ g ∈ ⋀[k]^2 W := fun g =>
          Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hpair_deg p)
        let E_coords : (Pair → k) →ₗ[k] (Fin 3 → k) :=
          LinearMap.pi fun j => (formEval (f j)).comp embed₂
        have hEc_surj : Function.Surjective E_coords := by
          rw [← LinearMap.range_eq_top]
          by_contra hne_top
          let R := LinearMap.range E_coords
          have hex_y₀ : ∃ y₀ : Fin 3 → k, y₀ ∉ R := by
            by_contra hall; push Not at hall
            exact hne_top (eq_top_iff.mpr fun y _ => hall y)
          obtain ⟨y₀, hy₀⟩ := hex_y₀
          have hmk_ne : R.mkQ y₀ ≠ 0 := fun h => hy₀ ((Submodule.Quotient.mk_eq_zero R).mp h)
          have hli_y₀ : LinearIndependent k ![R.mkQ y₀] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have hg0 : g 0 • R.mkQ y₀ = 0 := by simpa using hg
            have h0 : g 0 = 0 := (smul_eq_zero.mp hg0).resolve_right hmk_ne
            intro i; fin_cases i; exact h0
          obtain ⟨φq, hφq⟩ := exists_dual_functionals hli_y₀
          let ψ : (Fin 3 → k) →ₗ[k] k := (φq 0).comp R.mkQ
          have hψ_ne : ψ ≠ 0 := by
            intro h0
            have h1 := LinearMap.congr_fun h0 y₀
            have h2 := hφq 0 0
            simp only [ψ, LinearMap.comp_apply, LinearMap.zero_apply] at h1
            simp at h2
            exact one_ne_zero (h2.symm.trans h1)
          have hψ_vanish : ∀ y ∈ R, ψ y = 0 := by
            intro y hy
            have hmk0 : R.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero R).mpr hy
            simp [ψ, hmk0]
          let c : Fin 3 → k := fun j => ψ (Pi.single j 1)
          let τ_c : W [⋀^Fin 2]→ₗ[k] k := ∑ j : Fin 3, c j • f j
          have hτ_c_pair : ∀ p : Pair, τ_c ![bW p.1, bW p.2] = 0 := by
            intro p
            classical
            have hembed_single : embed₂ (Pi.single p (1 : k) : Pair → k) = pairElem p := by
              change ∑ q : Pair, ((Pi.single p (1 : k) : Pair → k) q) • pairElem q = pairElem p
              rw [Finset.sum_eq_single p]
              · simp
              · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
              · intro h; exact absurd (Finset.mem_univ p) h
            have h0 := hψ_vanish (E_coords (Pi.single p (1 : k) : Pair → k)) ⟨_, rfl⟩
            have hsum_pi : E_coords (Pi.single p (1 : k) : Pair → k) =
                ∑ j : Fin 3, (f j ![bW p.1, bW p.2]) • (Pi.single j (1 : k) : Fin 3 → k) := by
              ext j
              change formEval (f j) (embed₂ (Pi.single p (1 : k) : Pair → k)) = _
              rw [hembed_single, hpair_eval]
              simp [Pi.single_apply]
            rw [hsum_pi, map_sum] at h0
            simp only [map_smul, smul_eq_mul] at h0
            have hτ_exp : τ_c = c 0 • f 0 + c 1 • f 1 + c 2 • f 2 := by
              simp [τ_c, Fin.sum_univ_three, add_assoc]
            rw [hτ_exp]
            change c 0 * f 0 ![bW p.1, bW p.2] + c 1 * f 1 ![bW p.1, bW p.2] +
              c 2 * f 2 ![bW p.1, bW p.2] = 0
            rw [Fin.sum_univ_three] at h0
            have h0' : f 0 ![bW p.1, bW p.2] * c 0 + f 1 ![bW p.1, bW p.2] * c 1 +
                f 2 ![bW p.1, bW p.2] * c 2 = 0 := by
              simpa [c, add_assoc] using h0
            have hcomm_sum : c 0 * f 0 ![bW p.1, bW p.2] + c 1 * f 1 ![bW p.1, bW p.2] +
                c 2 * f 2 ![bW p.1, bW p.2] =
                f 0 ![bW p.1, bW p.2] * c 0 + f 1 ![bW p.1, bW p.2] * c 1 +
                f 2 ![bW p.1, bW p.2] * c 2 := by ring
            rw [hcomm_sum]
            exact h0'
          have hτ_c_zero : τ_c = 0 := by
            by_contra hne
            obtain ⟨idx, hidx⟩ := exists_basis_tuple_ne_zero bW hne
            have hcomp : bW ∘ idx = ![bW (idx 0), bW (idx 1)] := by
              ext i; fin_cases i <;> rfl
            rw [hcomp] at hidx
            exact hidx (hτ_c_pair (idx 0, idx 1))
          have hc_zero : ∀ j : Fin 3, c j = 0 :=
            Fintype.linearIndependent_iff.mp hf_li c hτ_c_zero
          apply hψ_ne
          refine LinearMap.ext fun y => ?_
          have hy_eq : y = ∑ j : Fin 3, y j • (Pi.single j (1 : k) : Fin 3 → k) := by
            ext j; simp [Pi.single_apply]
          rw [hy_eq, map_sum, LinearMap.zero_apply]
          simp [c, hc_zero]
        choose g_sec hg_sec using fun i : Fin 3 => hEc_surj (Pi.single i (1 : k) : Fin 3 → k)
        let σ₂ : (Fin 3 → k) →ₗ[k] ExteriorAlgebra k W :=
          { toFun := fun φ => ∑ i : Fin 3, φ i • embed₂ (g_sec i)
            map_add' := fun φ₁ φ₂ => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun c φ => by simp [Finset.smul_sum, mul_smul] }
        have hσ₂_eval : ∀ (φ : Fin 3 → k) (j : Fin 3), formEval (f j) (σ₂ φ) = φ j := by
          intro φ j
          change formEval (f j) (∑ i : Fin 3, φ i • embed₂ (g_sec i)) = φ j
          rw [map_sum]
          have hterm : ∀ i : Fin 3,
              formEval (f j) (φ i • embed₂ (g_sec i)) = φ i * (Pi.single i (1 : k) : Fin 3 → k) j := by
            intro i
            rw [map_smul, smul_eq_mul]
            have h1 := congrFun (hg_sec i) j
            simpa [E_coords] using congrArg (φ i * ·) h1
          simp only [hterm, Fin.sum_univ_three]
          fin_cases j <;> simp
        let L₂ : (k × W × (Fin 3 → k)) →ₗ[k] FormAlgebra T :=
          { toFun := fun p =>
              Submodule.Quotient.mk (algebraMap k _ p.1 + ExteriorAlgebra.ι k p.2.1 + σ₂ p.2.2)
            map_add' := fun p q => by
              rw [← Submodule.Quotient.mk_add]
              congr 1
              simp only [Prod.fst_add, Prod.snd_add, map_add]
              abel
            map_smul' := fun c p => by
              rw [← Submodule.Quotient.mk_smul]
              congr 1
              simp [Algebra.algebraMap_eq_smul_one, smul_add, mul_smul] }
        have hL₂_inj : Function.Injective L₂ := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          rintro ⟨c, w, φ⟩ hker
          have hI : algebraMap k (ExteriorAlgebra k W) c + ExteriorAlgebra.ι k w + σ₂ φ ∈
              formIdealSubmodule T :=
            (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hker)
          have h0_deg : algebraMap k (ExteriorAlgebra k W) c ∈ ⋀[k]^0 W := by
            rw [Algebra.algebraMap_eq_smul_one, ← ExteriorAlgebra.ιMulti_span_fixedDegree k 0]
            exact Submodule.smul_mem _ c (Submodule.subset_span ⟨![], rfl⟩)
          have h1_deg : ExteriorAlgebra.ι k w ∈ ⋀[k]^1 W := ι_mem_exteriorPower_one w
          have hφ0 : φ = 0 := by
            ext j
            rw [← hσ₂_eval φ j]
            have h1 := hI 1 (f j) (hf_mem j)
            rw [mul_one, map_add, map_add,
                formEval_eq_zero_of_mem_exteriorPower_ne _ (by decide : 0 ≠ 2) h0_deg,
                formEval_eq_zero_of_mem_exteriorPower_ne _ (by decide : 1 ≠ 2) h1_deg,
                zero_add, zero_add] at h1
            exact h1
          subst hφ0
          rw [map_zero, add_zero] at hI
          have hw_mem : w ∈ commonContractionKer T := by
            rw [commonContractionKer, Submodule.mem_iInf]
            rintro ⟨τ, hτ⟩
            rw [mem_contractionKer_iff_curryLeft]
            ext v
            have hv1 : v = ![v 0] := by ext i; fin_cases i; rfl
            rw [hv1]
            have h1 := hI (ExteriorAlgebra.ι k (v 0)) τ hτ
            rw [add_mul, map_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
                formEval_eq_zero_of_mem_exteriorPower_ne τ (by decide : 1 ≠ 2)
                  (Submodule.smul_mem _ c (ι_mem_exteriorPower_one (v 0))),
                zero_add, formEval_ι_mul] at h1
            have hm1 : ExteriorAlgebra.ι k (v 0) = ExteriorAlgebra.ιMulti k 1 ![v 0] := by
              rw [ExteriorAlgebra.ιMulti_succ_apply]
              have ht0 : Matrix.vecTail ![v 0] = ![] := by ext i; exact i.elim0
              rw [ht0, ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl
            rw [hm1, formEval_ιMulti] at h1
            exact h1
          rw [hcomm, Submodule.mem_bot] at hw_mem
          subst hw_mem
          rw [map_zero, add_zero] at hI
          have hT_ne : T ≠ ⊥ := by intro h; rw [h, finrank_bot] at hT3; omega
          obtain ⟨τ, hτT, hτ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
          have hex : ∃ v : Fin 2 → W, τ v ≠ 0 := by
            by_contra hall; push Not at hall; exact hτ0 (AlternatingMap.ext hall)
          obtain ⟨v, hv⟩ := hex
          have hc0 := hI (ExteriorAlgebra.ιMulti k 2 v) τ hτT
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
              formEval_ιMulti, smul_eq_mul] at hc0
          have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_right hv
          subst hc; rfl
        have hle := LinearMap.finrank_le_finrank_of_injective hL₂_inj
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
            Module.finrank_fin_fun] at hle
        omega
      · -- Case m ≥ 3: write m = m' + 1 with m' ≥ 2
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hm'2 : 2 ≤ m' := by omega
        -- Step A: Reduce to finrank k T = 3
        obtain ⟨T₀, hT₀_le, hT₀_dim⟩ := exists_submodule_finrank_eq T hT3
        let K₀ := commonContractionKer T₀
        obtain ⟨σ₀, hσ₀⟩ := K₀.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ K₀)
        obtain ⟨hdimT₀', hdimAlg₀', hcomm₀'⟩ :=
          descend_finrank_and_formAlgebra σ₀ hσ₀ T₀ (le_refl K₀)
        rw [Submodule.mkQ_map_self] at hcomm₀'
        set T₀' := T₀.map (pullFormLinear (m' + 1) σ₀)
        by_cases hWK₀ : m' + 3 ≤ Module.finrank k (W ⧸ K₀)
        · -- Enough to prove for T₀' on W ⧸ K₀ (which has finrank = 3!)
          suffices h3_case : ∀ {W' : Type _} [AddCommGroup W'] [Module k W'] [Module.Finite k W']
              (S : Submodule k (W' [⋀^Fin (m' + 1)]→ₗ[k] k)),
              commonContractionKer S = ⊥ →
              Module.finrank k S = 3 →
              m' + 3 ≤ Module.finrank k W' →
              2 ^ (m' + 2) ≤ Module.finrank k (FormAlgebra S) by
            calc 2 ^ (m' + 2)
                ≤ Module.finrank k (FormAlgebra T₀') :=
                  h3_case T₀' hcomm₀' (hdimT₀'.trans hT₀_dim) hWK₀
              _ = Module.finrank k (FormAlgebra T₀) := hdimAlg₀'
              _ ≤ Module.finrank k (FormAlgebra T) := formAlgebra_finrank_mono hT₀_le
          -- Now prove h3_case for finrank S = 3!
          clear! W T T₀ K₀ σ₀
          intro W _ _ _ T hcomm hT_eq3 hW
          by_contra hlt_alg
          push_neg at hlt_alg
          -- Fact 1: ∀ v ≠ 0, finrank (T ⊓ ker (contractAt v)) ≤ 1
          have hker_le_one : ∀ v : W, v ≠ 0 →
              Module.finrank k (T ⊓ LinearMap.ker (contractAt v) : Submodule k _) ≤ 1 := by
            intro v hv0
            obtain ⟨hsumT, hsumAlg⟩ := formAlgebra_split_le T v
            have hTv_ne : T.map (contractAt v) ≠ ⊥ := by
              intro hbot
              have hv_comm : v ∈ commonContractionKer T := by
                rw [commonContractionKer, Submodule.mem_iInf]
                rintro ⟨τ, hτ⟩
                rw [mem_contractionKer_iff_curryLeft]
                have hmem : contractAt v τ ∈ T.map (contractAt v) := ⟨τ, hτ, rfl⟩
                rwa [hbot, Submodule.mem_bot] at hmem
              rw [hcomm, Submodule.mem_bot] at hv_comm
              exact hv0 hv_comm
            have hTv_pos : 1 ≤ Module.finrank k (T.map (contractAt v)) := by
              by_contra h0
              have : Module.finrank k (T.map (contractAt v)) = 0 := by omega
              exact hTv_ne ((Submodule.finrank_eq_zero).mp this)
            by_contra hge2
            have h2 : 2 ≤ Module.finrank k (T ⊓ LinearMap.ker (contractAt v) : Submodule k _) := by
              omega
            obtain ⟨η, hη_mem, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTv_ne
            have hspan_η : Submodule.span k ({η} : Set _) ≤ T.map (contractAt v) :=
              (Submodule.span_singleton_le_iff_mem _ _).mpr hη_mem
            have hge_Tv : 2 ^ m' ≤ Module.finrank k (FormAlgebra (T.map (contractAt v))) :=
              le_trans (finrank_singleFormAlgebra_ge_two_pow (by omega) hη0)
                (formAlgebra_finrank_mono hspan_η)
            have hge_Tker : 3 * 2 ^ m' ≤
                Module.finrank k (FormAlgebra (T ⊓ LinearMap.ker (contractAt v))) :=
              three_mul_two_pow_le_finrank_of_two_forms (by omega) h2
            have harith : 2 ^ m' + 3 * 2 ^ m' = 2 ^ (m' + 2) := by
              rw [show m' + 2 = m' + 1 + 1 from rfl, pow_succ, pow_succ]; ring
            omega
          -- Fact 2: Every 0 ≠ τ ∈ T with contractionKer τ ≠ ⊥ is a volume form
          have hvol_of_ker : ∀ τ ∈ T, τ ≠ 0 → contractionKer τ ≠ ⊥ → IsVolumeForm τ := by
            intro τ hτT hτ0 hker_ne
            by_contra hnotvol
            obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
            obtain ⟨_, hsumAlg⟩ := formAlgebra_split_le T v
            have hTv_ne : T.map (contractAt v) ≠ ⊥ := by
              intro hbot
              have hv_comm : v ∈ commonContractionKer T := by
                rw [commonContractionKer, Submodule.mem_iInf]
                rintro ⟨τ', hτ'⟩
                rw [mem_contractionKer_iff_curryLeft]
                have hmem : contractAt v τ' ∈ T.map (contractAt v) := ⟨τ', hτ', rfl⟩
                rwa [hbot, Submodule.mem_bot] at hmem
              rw [hcomm, Submodule.mem_bot] at hv_comm
              exact hv0 hv_comm
            obtain ⟨η, hη_mem, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTv_ne
            have hge_Tv : 2 ^ m' ≤ Module.finrank k (FormAlgebra (T.map (contractAt v))) :=
              le_trans (finrank_singleFormAlgebra_ge_two_pow (by omega) hη0)
                (formAlgebra_finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hη_mem))
            have hτ_in : Submodule.span k ({τ} : Set _) ≤ T ⊓ LinearMap.ker (contractAt v) :=
              (Submodule.span_singleton_le_iff_mem _ _).mpr
                ⟨hτT, (mem_contractionKer_iff_curryLeft τ v).mp hv_ker⟩
            have hge_Tker : 2 ^ (m' + 1) + 2 ^ m' ≤
                Module.finrank k (FormAlgebra (T ⊓ LinearMap.ker (contractAt v))) :=
              le_trans (finrank_singleFormAlgebra_nonvolume_ge (by omega) τ hτ0 hnotvol)
                (formAlgebra_finrank_mono hτ_in)
            have harith : 2 ^ m' + (2 ^ (m' + 1) + 2 ^ m') = 2 ^ (m' + 2) := by
              rw [show m' + 2 = m' + 1 + 1 from rfl, pow_succ, pow_succ]; ring
            omega
          -- Fact 3: There exists x₀ : W such that (contractAt x₀).domRestrict T is injective
          have hex_x₀ : ∃ x₀ : W, Function.Injective ((contractAt x₀).domRestrict T) := by
            by_cases hex_vol : ∃ τ₁ ∈ T, τ₁ ≠ 0 ∧ contractionKer τ₁ ≠ ⊥
            · obtain ⟨τ₁, hτ₁T, hτ₁0, hker₁_ne⟩ := hex_vol
              have hvol₁ : IsVolumeForm τ₁ := hvol_of_ker τ₁ hτ₁T hτ₁0 hker₁_ne
              have hK₁_ne_top : contractionKer τ₁ ≠ ⊤ := by
                intro htop
                have hcodim := (isVolumeForm_iff_finrank_effective_eq (by omega) τ₁ hτ₁0).mp hvol₁
                rw [htop] at hcodim
                have : Subsingleton (W ⧸ (⊤ : Submodule k W)) :=
                  Submodule.Quotient.subsingleton_iff.mpr rfl
                rw [Module.finrank_zero_of_subsingleton] at hcodim
                omega
              have hex_out : ∃ x₀ : W, x₀ ∉ contractionKer τ₁ := by
                by_contra hall; push Not at hall
                exact hK₁_ne_top (eq_top_iff.mpr fun x _ => hall x)
              obtain ⟨x₀, hx₀_not⟩ := hex_out
              refine ⟨x₀, ?_⟩
              rw [injective_iff_map_eq_zero]
              rintro ⟨τ₂, hτ₂T⟩ hker₂
              by_contra hτ₂_ne
              have hτ₂0 : τ₂ ≠ 0 := fun h => hτ₂_ne (Subtype.ext h)
              have hx₀0 : x₀ ≠ 0 := fun h => hx₀_not (h ▸ (contractionKer τ₁).zero_mem)
              have hx₀_ker₂ : x₀ ∈ contractionKer τ₂ :=
                (mem_contractionKer_iff_curryLeft τ₂ x₀).mpr hker₂
              have hker₂_ne : contractionKer τ₂ ≠ ⊥ := fun h =>
                hx₀0 ((Submodule.mem_bot k).mp (h ▸ hx₀_ker₂))
              have hvol₂ : IsVolumeForm τ₂ := hvol_of_ker τ₂ hτ₂T hτ₂0 hker₂_ne
              have hnot_dep : ∀ c : k, τ₂ ≠ c • τ₁ := by
                intro c hc
                subst hc
                have hc0 : c ≠ 0 := fun h => hτ₂0 (by simp [h])
                have hcur0 : c • AlternatingMap.curryLeft τ₁ x₀ = 0 := by
                  ext w; exact congrFun (congrArg DFunLike.coe hker₂) w
                have hcur1 : AlternatingMap.curryLeft τ₁ x₀ = 0 :=
                  (smul_eq_zero.mp hcur0).resolve_left hc0
                exact hx₀_not ((mem_contractionKer_iff_curryLeft τ₁ x₀).mpr hcur1)
              have hdisj12 : contractionKer τ₁ ⊓ contractionKer τ₂ = ⊥ := by
                rw [eq_bot_iff]
                intro u ⟨hu1, hu2⟩
                rw [Submodule.mem_bot]
                by_contra hu0
                let K_u : Submodule k (W [⋀^Fin (m' + 1)]→ₗ[k] k) := T ⊓ LinearMap.ker (contractAt u)
                have hle1 : Module.finrank k K_u ≤ 1 := hker_le_one u hu0
                have hτ₁u : τ₁ ∈ K_u := ⟨hτ₁T, (mem_contractionKer_iff_curryLeft τ₁ u).mp hu1⟩
                have hτ₂u : τ₂ ∈ K_u := ⟨hτ₂T, (mem_contractionKer_iff_curryLeft τ₂ u).mp hu2⟩
                have : Module.Free k K_u := Module.Free.of_divisionRing k K_u
                let bKu := Module.finBasis k K_u
                by_cases hdim0 : Module.finrank k K_u = 0
                · have h1 := (bKu.sum_repr ⟨τ₁, hτ₁u⟩).symm
                  have hsum0 : ∑ i : Fin (Module.finrank k K_u), bKu.repr ⟨τ₁, hτ₁u⟩ i • bKu i = 0 :=
                    Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
                  rw [hsum0] at h1
                  exact hτ₁0 (congrArg Subtype.val h1)
                · have hdim1 : Module.finrank k K_u = 1 := by omega
                  let i0 : Fin (Module.finrank k K_u) := ⟨0, by omega⟩
                  have hrepr_eq : ∀ z : K_u, z.1 = bKu.repr z i0 • (bKu i0).1 := by
                    intro z
                    have hz := (bKu.sum_repr z).symm
                    have hsum1 : ∑ i : Fin (Module.finrank k K_u), bKu.repr z i • bKu i =
                        bKu.repr z i0 • bKu i0 := by
                      rw [Finset.sum_eq_single i0]
                      · intro i _ hi; exact absurd (Fin.ext (by omega)) hi
                      · intro h; exact absurd (Finset.mem_univ i0) h
                    rw [hsum1] at hz
                    exact congrArg Subtype.val hz
                  set c1 := bKu.repr ⟨τ₁, hτ₁u⟩ i0
                  set c2 := bKu.repr ⟨τ₂, hτ₂u⟩ i0
                  have h1 : τ₁ = c1 • (bKu i0).1 := hrepr_eq ⟨τ₁, hτ₁u⟩
                  have h2 : τ₂ = c2 • (bKu i0).1 := hrepr_eq ⟨τ₂, hτ₂u⟩
                  have hc1_ne : c1 ≠ 0 := by
                    intro hc0; rw [hc0, zero_smul] at h1; exact hτ₁0 h1
                  apply hnot_dep (c2 * c1⁻¹)
                  rw [h2, h1, smul_smul, mul_assoc, inv_mul_cancel₀ hc1_ne, mul_one]
              have hge_alg := two_volumes_plus_third_ge_two_pow hm'2 hW hT_eq3 hτ₁T hτ₂T
                hvol₁ hvol₂ hdisj12
              omega
            · push Not at hex_vol
              have hW_pos : 0 < Module.finrank k W := by omega
              have : Nontrivial W := Module.nontrivial_of_finrank_pos hW_pos
              obtain ⟨x₀, hx₀0⟩ := exists_ne (0 : W)
              refine ⟨x₀, ?_⟩
              rw [injective_iff_map_eq_zero]
              rintro ⟨τ, hτT⟩ hker
              by_contra hτ_ne
              have hτ0 : τ ≠ 0 := fun h => hτ_ne (Subtype.ext h)
              have hx₀_ker : x₀ ∈ contractionKer τ :=
                (mem_contractionKer_iff_curryLeft τ x₀).mpr hker
              have hker_eq := hex_vol τ hτT hτ0
              rw [hker_eq, Submodule.mem_bot] at hx₀_ker
              exact hx₀0 hx₀_ker
          obtain ⟨x₀, hx₀_inj⟩ := hex_x₀
          -- Step B: Simultaneous injective contractAt|_T and maximal rank of Φ
          obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
          obtain ⟨r'', rfl⟩ : ∃ r'', m'' = r'' + 1 := ⟨m'' - 1, by omega⟩
          let G : W →ₗ[k] (T →ₗ[k] (W [⋀^Fin (r'' + 1 + 1)]→ₗ[k] k)) :=
            { toFun := fun y => (contractAt y).domRestrict T
              map_add' := fun y₁ y₂ => by ext ⟨τ, _⟩ v; simp [contractAt]
              map_smul' := fun c y => by ext ⟨τ, _⟩ v; simp [contractAt] }
          let Φ : W →ₗ[k] (W →ₗ[k] (T →ₗ[k] (W [⋀^Fin (r'' + 1)]→ₗ[k] k))) :=
            { toFun := fun y =>
                { toFun := fun v =>
                    { toFun := fun τ =>
                        AlternatingMap.curryLeft (AlternatingMap.curryLeft τ.1 y) v
                      map_add' := fun τ₁ τ₂ => by ext w; simp
                      map_smul' := fun c τ => by ext w; simp }
                  map_add' := fun v₁ v₂ => by ext τ w; simp
                  map_smul' := fun c v => by ext τ w; simp }
              map_add' := fun y₁ y₂ => by ext v τ w; simp
              map_smul' := fun c y => by ext v τ w; simp }
          have : Module.Free k T := Module.Free.of_divisionRing k T
          let bT : Module.Basis (Fin 3) k T := Module.finBasisOfFinrankEq k T hT_eq3
          let bW : Module.Basis (Fin (Module.finrank k W)) k W := Module.finBasis k W
          let G' : W →ₗ[k] ((Fin 3 → k) →ₗ[k] ((Fin (r'' + 1 + 1) → Fin (Module.finrank k W)) → k)) :=
            { toFun := fun y =>
                { toFun := fun c f => ∑ i : Fin 3, c i * (G y (bT i)) (bW ∘ f)
                  map_add' := fun c1 c2 => by
                    ext f; simp [add_mul, Finset.sum_add_distrib]
                  map_smul' := fun r c => by
                    ext f; simp [Finset.mul_sum, mul_assoc] }
              map_add' := fun y1 y2 => LinearMap.ext fun c => funext fun f => by
                change ∑ i : Fin 3, c i * (G (y1 + y2) (bT i)) (bW ∘ f) =
                  (∑ i : Fin 3, c i * (G y1 (bT i)) (bW ∘ f)) +
                  (∑ i : Fin 3, c i * (G y2 (bT i)) (bW ∘ f))
                rw [map_add]
                simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun r y => LinearMap.ext fun c => funext fun f => by
                change ∑ i : Fin 3, c i * (G (r • y) (bT i)) (bW ∘ f) =
                  r * ∑ i : Fin 3, c i * (G y (bT i)) (bW ∘ f)
                rw [map_smul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by
                  simp only [LinearMap.smul_apply, AlternatingMap.smul_apply, smul_eq_mul]; ring }
          let Φ' : W →ₗ[k] (W →ₗ[k] (Fin 3 → (Fin (r'' + 1) → Fin (Module.finrank k W)) → k)) :=
            { toFun := fun y =>
                { toFun := fun v i f => (Φ y v (bT i)) (bW ∘ f)
                  map_add' := fun v1 v2 => by ext i f; simp
                  map_smul' := fun r v => by ext i f; simp }
              map_add' := fun y1 y2 => by ext v i f; simp
              map_smul' := fun r y => by ext v i f; simp }
          have hG'_apply : ∀ (y : W) (c : Fin 3 → k) (f : Fin (r'' + 1 + 1) → Fin (Module.finrank k W)),
              G' y c f = (G y (∑ i : Fin 3, c i • bT i)) (bW ∘ f) := by
            intro y c f
            change ∑ i : Fin 3, c i * (G y (bT i)) (bW ∘ f) = _
            rw [Fin.sum_univ_three, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul]
            rfl
          have hx₀_G' : Function.Injective (G' x₀) := by
            rw [injective_iff_map_eq_zero]
            intro c hc
            have hGc0 : G x₀ (∑ i : Fin 3, c i • bT i) = 0 := by
              apply bW.ext_alternating
              intro f _
              change (G x₀ (∑ i : Fin 3, c i • bT i)) (bW ∘ f) = 0
              rw [← hG'_apply x₀ c f]; exact congrFun hc f
            have hsum0 : ∑ i : Fin 3, c i • bT i = 0 :=
              hx₀_inj (hGc0.trans (map_zero (G x₀)).symm)
            have hrep : bT.repr (∑ i : Fin 3, c i • bT i) = 0 := by rw [hsum0, map_zero]
            rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul,
              Module.Basis.repr_self, Module.Basis.repr_self, Module.Basis.repr_self] at hrep
            ext j
            have hj := congrArg (fun u => u j) hrep
            simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
              zero_apply] at hj
            fin_cases j <;> simp [Fin.ext_iff] at hj <;> exact hj
          obtain ⟨x, hx_inj', hx_max'⟩ := exists_injective_and_max_rank Φ' G' hx₀_G'
          have hx_inj : Function.Injective (G x) := by
            rw [injective_iff_map_eq_zero]
            intro τ hτ
            let c : Fin 3 → k := fun i => bT.repr τ i
            have hτ_eq : τ = ∑ i : Fin 3, c i • bT i := (bT.sum_repr τ).symm
            have hGc : G' x c = 0 := by
              ext f; rw [hG'_apply, ← hτ_eq, hτ]; rfl
            have hc0 : c = 0 := (injective_iff_map_eq_zero _).mp hx_inj' c hGc
            rw [hτ_eq]; simp [hc0]
          have hfv_Φ : ∀ (u : W) {z : W}, z ∈ LinearMap.ker (Φ x) → ∃ v : W, Φ x v = Φ u z := by
            intro u z hz
            have hz' : z ∈ LinearMap.ker (Φ' x) := by
              rw [LinearMap.mem_ker]; ext i f
              change (Φ x z (bT i)) (bW ∘ f) = 0
              have h0 : Φ x z = 0 := hz
              rw [h0]; rfl
            obtain ⟨v, hv⟩ := first_variation_range Φ' x hx_max' u hz'
            refine ⟨v, ?_⟩
            apply bT.ext; intro i
            apply bW.ext_alternating; intro f _
            exact congrFun (congrFun hv i) f
          set Tx := T.map (contractAt x)
          have hdim_Tx : Module.finrank k Tx = 3 := by
            let toTx : T →ₗ[k] Tx :=
              { toFun := fun τ => ⟨G x τ, ⟨τ.1, τ.2, rfl⟩⟩
                map_add' := fun _ _ => Subtype.ext (map_add (G x) _ _)
                map_smul' := fun c _ => Subtype.ext (map_smul (G x) c _) }
            have hbij : Function.Bijective toTx :=
              ⟨fun a b h => hx_inj (congrArg Subtype.val h),
               fun ⟨_, ⟨τ, hτ, rfl⟩⟩ => ⟨⟨τ, hτ⟩, rfl⟩⟩
            have heq := LinearEquiv.finrank_eq (LinearEquiv.ofBijective toTx hbij)
            rw [← heq, hT_eq3]
          set Zx := commonContractionKer Tx
          have hker_Φx : LinearMap.ker (Φ x) = Zx := by
            ext v
            simp only [LinearMap.mem_ker, Zx, commonContractionKer, Submodule.mem_iInf,
              Subtype.forall, Tx, Submodule.mem_map]
            constructor
            · rintro hv _ ⟨τ, hτ, rfl⟩
              rw [mem_contractionKer_iff_curryLeft]
              exact congrArg (fun L => L ⟨τ, hτ⟩) hv
            · intro hv
              ext ⟨τ, hτ⟩ w
              have h1 := hv (contractAt x τ) ⟨τ, hτ, rfl⟩
              rw [mem_contractionKer_iff_curryLeft] at h1
              exact congrFun (congrArg DFunLike.coe h1) w
          -- Use IH on Tx descended to W ⧸ Zx to get finrank (W ⧸ Zx) = m'' + 2 = m' + 1
          obtain ⟨σx, hσx⟩ := Zx.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ Zx)
          obtain ⟨hdimTx', hdimAlgx', hcommx'⟩ :=
            descend_finrank_and_formAlgebra σx hσx Tx (le_refl Zx)
          rw [Submodule.mkQ_map_self] at hcommx'
          set Tx' := Tx.map (pullFormLinear (r'' + 1 + 1) σx)
          have halgx_lt : Module.finrank k (FormAlgebra Tx') < 2 ^ (r'' + 1 + 2) := by
            rw [hdimAlgx']
            have h2 : 2 * Module.finrank k (FormAlgebra Tx) ≤ Module.finrank k (FormAlgebra T) :=
              two_mul_finrank_contraction_le T x
            have hpow : 2 ^ (r'' + 1 + 1 + 2) = 2 * 2 ^ (r'' + 1 + 2) := by rw [pow_succ, mul_comm]
            omega
          have hWZx_le : Module.finrank k (W ⧸ Zx) ≤ r'' + 1 + 2 := by
            by_contra hgt
            have hge : (r'' + 1 + 1) + 2 ≤ Module.finrank k (W ⧸ Zx) := by omega
            have hih := ih (r'' + 1 + 1) (by omega) (by omega) Tx' hcommx'
              (by rw [hdimTx', hdim_Tx]) hge
            have hpow_eq : 2 ^ (r'' + 1 + 1 + 1) = 2 ^ (r'' + 1 + 2) := rfl
            rw [hpow_eq] at hih
            omega
          have hWZx_ge : r'' + 1 + 2 ≤ Module.finrank k (W ⧸ Zx) :=
            finrank_ge_succ_of_two_forms (T := Tx') (by rw [hdimTx', hdim_Tx]; omega)
          have hWZx_eq : Module.finrank k (W ⧸ Zx) = r'' + 1 + 2 := by omega
          have hdim_Zx : 2 ≤ Module.finrank k Zx := by
            have := Submodule.finrank_quotient_add_finrank Zx
            omega
          -- x ∈ Zx and x ≠ 0
          have hx_Zx : x ∈ Zx := by
            rw [← hker_Φx, LinearMap.mem_ker]
            ext ⟨τ, _⟩ w
            exact congrFun (congrArg DFunLike.coe (curryLeft_self τ x)) w
          have hx0 : x ≠ 0 := by
            intro h; subst h
            have hG0 : G 0 = 0 := map_zero G
            have hT_ne : T ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hT_eq3; omega
            obtain ⟨τ, hτT, hτ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
            have heq : G 0 ⟨τ, hτT⟩ = G 0 0 := by rw [hG0]; rfl
            exact hτ0 (congrArg Subtype.val (hx_inj heq))
          -- Zx is isotropic for every τ ∈ T!
          have hZx_iso : ∀ τ ∈ T, IsIsotropic τ Zx := by
            intro τ hτT
            rw [isIsotropic_iff_curryLeft₂]
            intro z₁ hz₁ z₂ hz₂
            ext w
            let u := w 0
            have hcons : w = Matrix.vecCons u (Matrix.vecTail w) := (Fin.cons_self_tail w).symm
            rw [hcons]
            change (((τ.curryLeft z₁).curryLeft z₂).curryLeft u) (Matrix.vecTail w) = 0
            have hz₁_ker : z₁ ∈ LinearMap.ker (Φ x) := by rwa [hker_Φx]
            obtain ⟨v, hv⟩ := hfv_Φ u hz₁_ker
            have hv_τ : (τ.curryLeft x).curryLeft v = (τ.curryLeft u).curryLeft z₁ :=
              congrArg (fun L => L ⟨τ, hτT⟩) hv
            have h1 : ((τ.curryLeft z₁).curryLeft z₂).curryLeft u =
                ((τ.curryLeft u).curryLeft z₁).curryLeft z₂ := by
              rw [curryLeft_swap (τ.curryLeft z₁) z₂ u, curryLeft_swap τ z₁ u]
              ext t; simp [neg_neg]
            have h2 : ((τ.curryLeft x).curryLeft v).curryLeft z₂ =
                - (((τ.curryLeft x).curryLeft z₂).curryLeft v) :=
              curryLeft_swap (τ.curryLeft x) v z₂
            have hz₂_ker : z₂ ∈ LinearMap.ker (Φ x) := by rwa [hker_Φx]
            have h3 : (τ.curryLeft x).curryLeft z₂ = 0 :=
              congrArg (fun L => L ⟨τ, hτT⟩) (LinearMap.mem_ker.mp hz₂_ker)
            rw [h1, ← hv_τ, h2, h3]
            simp
          -- Pick z₂ ∈ Zx outside span {x}
          have hnot_Zx_le : ¬ (Zx ≤ Submodule.span k ({x} : Set W)) := by
            intro hle
            have h1 := Submodule.finrank_mono hle
            rw [finrank_span_singleton hx0] at h1
            omega
          obtain ⟨z₂, hz₂_Zx, hz₂_not_span⟩ : ∃ z₂ ∈ Zx, z₂ ∉ Submodule.span k ({x} : Set W) := by
            by_contra hall; push Not at hall; exact hnot_Zx_le hall
          have hZx_le_ker : ∀ τ ∈ T, ∀ z ∈ Zx, Zx ≤ contractionKer (AlternatingMap.curryLeft τ z) := by
            intro τ hτ z hz z' hz'
            rw [mem_contractionKer_iff_curryLeft]
            exact (isIsotropic_iff_curryLeft₂ τ Zx).mp (hZx_iso τ hτ) z hz z' hz'
          set A := W ⧸ Zx
          let Ψx : A → T → (A [⋀^Fin (r'' + 1)]→ₗ[k] k) := fun a τ =>
            AlternatingMap.curryLeft ((AlternatingMap.curryLeft τ.1 x).compLinearMap σx) a
          let Ψz : A → T → (A [⋀^Fin (r'' + 1)]→ₗ[k] k) := fun a τ =>
            AlternatingMap.curryLeft ((AlternatingMap.curryLeft τ.1 z₂).compLinearMap σx) a
          have hΨx_add : ∀ (a₁ a₂ : A) (τ : T), Ψx (a₁ + a₂) τ = Ψx a₁ τ + Ψx a₂ τ := fun a₁ a₂ τ => by
            ext v
            change ((AlternatingMap.curryLeft τ.1 x).compLinearMap σx) (Matrix.vecCons (a₁ + a₂) v) =
              ((AlternatingMap.curryLeft τ.1 x).compLinearMap σx) (Matrix.vecCons a₁ v) +
              ((AlternatingMap.curryLeft τ.1 x).compLinearMap σx) (Matrix.vecCons a₂ v)
            have h1 : Matrix.vecCons (a₁ + a₂) v = Function.update (Matrix.vecCons a₁ v) 0 (a₁ + a₂) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h2 : Function.update (Matrix.vecCons a₁ v) 0 a₁ = Matrix.vecCons a₁ v := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h3 : Function.update (Matrix.vecCons a₁ v) 0 a₂ = Matrix.vecCons a₂ v := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [h1, AlternatingMap.map_update_add, h2, h3]
          have hΨx_smul : ∀ (c : k) (a : A) (τ : T), Ψx (c • a) τ = c • Ψx a τ := fun c a τ => by
            ext v
            change ((AlternatingMap.curryLeft τ.1 x).compLinearMap σx) (Matrix.vecCons (c • a) v) =
              c • ((AlternatingMap.curryLeft τ.1 x).compLinearMap σx) (Matrix.vecCons a v)
            have h1 : Matrix.vecCons (c • a) v = Function.update (Matrix.vecCons a v) 0 (c • a) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h2 : Function.update (Matrix.vecCons a v) 0 a = Matrix.vecCons a v := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [h1, AlternatingMap.map_update_smul, h2]
          have hΨz_add : ∀ (a₁ a₂ : A) (τ : T), Ψz (a₁ + a₂) τ = Ψz a₁ τ + Ψz a₂ τ := fun a₁ a₂ τ => by
            ext v
            change ((AlternatingMap.curryLeft τ.1 z₂).compLinearMap σx) (Matrix.vecCons (a₁ + a₂) v) =
              ((AlternatingMap.curryLeft τ.1 z₂).compLinearMap σx) (Matrix.vecCons a₁ v) +
              ((AlternatingMap.curryLeft τ.1 z₂).compLinearMap σx) (Matrix.vecCons a₂ v)
            have h1 : Matrix.vecCons (a₁ + a₂) v = Function.update (Matrix.vecCons a₁ v) 0 (a₁ + a₂) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h2 : Function.update (Matrix.vecCons a₁ v) 0 a₁ = Matrix.vecCons a₁ v := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h3 : Function.update (Matrix.vecCons a₁ v) 0 a₂ = Matrix.vecCons a₂ v := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [h1, AlternatingMap.map_update_add, h2, h3]
          have hΨz_smul : ∀ (c : k) (a : A) (τ : T), Ψz (c • a) τ = c • Ψz a τ := fun c a τ => by
            ext v
            change ((AlternatingMap.curryLeft τ.1 z₂).compLinearMap σx) (Matrix.vecCons (c • a) v) =
              c • ((AlternatingMap.curryLeft τ.1 z₂).compLinearMap σx) (Matrix.vecCons a v)
            have h1 : Matrix.vecCons (c • a) v = Function.update (Matrix.vecCons a v) 0 (c • a) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h2 : Function.update (Matrix.vecCons a v) 0 a = Matrix.vecCons a v := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [h1, AlternatingMap.map_update_smul, h2]
          have hΨx_eq : ∀ {a₁ a₂ : A}, (∀ τ : T, Ψx a₁ τ = Ψx a₂ τ) → a₁ = a₂ := by
            intro a₁ a₂ h
            rw [← sub_eq_zero]
            have ha_comm : a₁ - a₂ ∈ commonContractionKer Tx' := by
              rw [commonContractionKer, Submodule.mem_iInf]
              rintro ⟨α, hα⟩
              rcases hα with ⟨_, ⟨τ, hτT, rfl⟩, rfl⟩
              rw [mem_contractionKer_iff_curryLeft]
              have hsub : Ψx (a₁ - a₂) ⟨τ, hτT⟩ = Ψx a₁ ⟨τ, hτT⟩ - Ψx a₂ ⟨τ, hτT⟩ := by
                rw [sub_eq_add_neg, hΨx_add, show -a₂ = (-1 : k) • a₂ by simp, hΨx_smul]
                ext u; simp [sub_eq_add_neg]
              change Ψx (a₁ - a₂) ⟨τ, hτT⟩ = 0
              rw [hsub, h ⟨τ, hτT⟩, sub_self]
            rwa [hcommx', Submodule.mem_bot] at ha_comm
          have hΨz_range : ∀ a : A, ∃ b : A, ∀ τ : T, Ψx b τ = Ψz a τ := by
            intro a
            have hz₂_ker : z₂ ∈ LinearMap.ker (Φ x) := by rwa [hker_Φx]
            obtain ⟨w, hw⟩ := hfv_Φ (σx a) hz₂_ker
            refine ⟨- Zx.mkQ w, fun ⟨τ, hτT⟩ => ?_⟩
            ext rest
            have hw_τ : AlternatingMap.curryLeft (AlternatingMap.curryLeft τ x) w =
                AlternatingMap.curryLeft (AlternatingMap.curryLeft τ (σx a)) z₂ :=
              congrArg (fun L => L ⟨τ, hτT⟩) hw
            have hsw := curryLeft_swap τ z₂ (σx a)
            have hpull_x := desc_pull_eq_of_le_contractionKer σx hσx (hZx_le_ker τ hτT x hx_Zx)
            have hpull_z := desc_pull_eq_of_le_contractionKer σx hσx (hZx_le_ker τ hτT z₂ hz₂_Zx)
            have hmk_σ : ∀ b : A, Zx.mkQ (σx b) = b := fun b =>
              LinearMap.congr_fun hσx b
            change ((AlternatingMap.curryLeft τ x).compLinearMap σx) (Fin.cons (- Zx.mkQ w) rest) =
                ((AlternatingMap.curryLeft τ z₂).compLinearMap σx) (Fin.cons a rest)
            have hlhs : ((AlternatingMap.curryLeft τ x).compLinearMap σx)
                (Fin.cons (- Zx.mkQ w) rest) =
                (AlternatingMap.curryLeft τ x) (Fin.cons (-w) (σx ∘ rest)) := by
              conv_rhs => rw [← hpull_x]
              change ((AlternatingMap.curryLeft τ x).compLinearMap σx) (Fin.cons (- Zx.mkQ w) rest) =
                ((AlternatingMap.curryLeft τ x).compLinearMap σx)
                  (Zx.mkQ ∘ Fin.cons (-w) (σx ∘ rest))
              congr 1
              ext j; refine Fin.cases ?_ (fun i => ?_) j
              · simp
              · simp [hmk_σ]
            have hrhs : ((AlternatingMap.curryLeft τ z₂).compLinearMap σx) (Fin.cons a rest) =
                (AlternatingMap.curryLeft τ z₂) (Fin.cons (σx a) (σx ∘ rest)) := by
              conv_rhs => rw [← hpull_z]
              change ((AlternatingMap.curryLeft τ z₂).compLinearMap σx) (Fin.cons a rest) =
                ((AlternatingMap.curryLeft τ z₂).compLinearMap σx)
                  (Zx.mkQ ∘ Fin.cons (σx a) (σx ∘ rest))
              congr 1
              ext j; refine Fin.cases ?_ (fun i => ?_) j
              · simp [hmk_σ]
              · simp [hmk_σ]
            rw [hlhs, hrhs]
            change AlternatingMap.curryLeft (AlternatingMap.curryLeft τ x) (-w) (σx ∘ rest) =
                AlternatingMap.curryLeft (AlternatingMap.curryLeft τ z₂) (σx a) (σx ∘ rest)
            rw [hsw]
            have hneg_w : AlternatingMap.curryLeft (AlternatingMap.curryLeft τ x) (-w) =
                - AlternatingMap.curryLeft (AlternatingMap.curryLeft τ x) w := by
              ext u'; simp
            rw [hneg_w, hw_τ]
          let L : A →ₗ[k] A :=
            { toFun := fun a => Classical.choose (hΨz_range a)
              map_add' := fun a1 a2 => hΨx_eq fun τ => by
                rw [hΨx_add, Classical.choose_spec (hΨz_range a1) τ,
                  Classical.choose_spec (hΨz_range a2) τ,
                  Classical.choose_spec (hΨz_range (a1 + a2)) τ, hΨz_add]
              map_smul' := fun c a => hΨx_eq fun τ => by
                rw [hΨx_smul, Classical.choose_spec (hΨz_range a) τ,
                  Classical.choose_spec (hΨz_range (c • a)) τ, hΨz_smul]; rfl }
          have hL_spec : ∀ (a : A) (τ : T), Ψx (L a) τ = Ψz a τ :=
            fun a τ => Classical.choose_spec (hΨz_range a) τ
          have hcomm_L : ∀ α ∈ Tx', ∀ v : Fin (r'' + 2) → A,
              α (Function.update v 0 (L (v 0))) = α (Function.update v 1 (L (v 1))) := by
            intro α hα v
            rcases hα with ⟨_, ⟨τ, hτT, rfl⟩, rfl⟩
            let α_τ : A [⋀^Fin (r'' + 2)]→ₗ[k] k :=
              (AlternatingMap.curryLeft τ x).compLinearMap σx
            let β_τ : A [⋀^Fin (r'' + 2)]→ₗ[k] k :=
              (AlternatingMap.curryLeft τ z₂).compLinearMap σx
            change α_τ (Function.update v 0 (L (v 0))) = α_τ (Function.update v 1 (L (v 1)))
            have hβ_eq : ∀ u' : Fin (r'' + 2) → A,
                α_τ (Function.update u' 0 (L (u' 0))) = β_τ u' := by
              intro u'
              have hcons : Function.update u' 0 (L (u' 0)) =
                  Fin.cons (L (u' 0)) (Matrix.vecTail u') := by
                ext j; refine Fin.cases (by simp) (fun i => ?_) j
                have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
                simp [Function.update_of_ne hne, Matrix.vecTail]
              have hcons' : u' = Fin.cons (u' 0) (Matrix.vecTail u') :=
                (Fin.cons_self_tail u').symm
              rw [hcons]
              conv_rhs => rw [hcons']
              have h1 := hL_spec (u' 0) ⟨τ, hτT⟩
              exact congrFun (congrArg DFunLike.coe h1) (Matrix.vecTail u')
            let rest : Fin r'' → A := Matrix.vecTail (Matrix.vecTail v)
            have hv_eq : v = Fin.cons (v 0) (Fin.cons (v 1) rest) := by
              ext j
              refine Fin.cases rfl (fun i => Fin.cases ?_ (fun t => ?_) i) j
              · rfl
              · simp [rest, Matrix.vecTail]
            have hupd1 : Function.update v 1 (L (v 1)) =
                Fin.cons (v 0) (Fin.cons (L (v 1)) rest) := by
              ext j
              refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun t => ?_) i) j
              · have : (0 : Fin (r'' + 2)) ≠ 1 := by
                  intro h; have := congrArg Fin.val h; simp at this
                simp [Function.update_of_ne this]
              · simp
              · have : t.succ.succ ≠ (1 : Fin (r'' + 2)) := by
                  intro h; exact Fin.succ_ne_zero t (Fin.succ_inj.mp h)
                simp [Function.update_of_ne this, rest, Matrix.vecTail]
            rw [hβ_eq v, hupd1]
            conv_lhs => rw [hv_eq]
            have hsw_β : β_τ (Fin.cons (v 0) (Fin.cons (v 1) rest)) =
                - β_τ (Fin.cons (v 1) (Fin.cons (v 0) rest)) :=
              congrFun (congrArg DFunLike.coe (curryLeft_swap β_τ (v 0) (v 1))) rest
            have hβ_10 := (hβ_eq (Fin.cons (v 1) (Fin.cons (v 0) rest))).symm
            have hupd_10 : Function.update (Fin.cons (α := fun _ => A) (v 1) (Fin.cons (α := fun _ => A) (v 0) rest)) 0 (L (v 1)) =
                Fin.cons (α := fun _ => A) (L (v 1)) (Fin.cons (α := fun _ => A) (v 0) rest) := by
              ext j; refine Fin.cases (by simp) (fun i => by
                simp [Function.update_of_ne (Fin.succ_ne_zero i)]) j
            have hsw_α : α_τ (Fin.cons (L (v 1)) (Fin.cons (v 0) rest)) =
                - α_τ (Fin.cons (v 0) (Fin.cons (L (v 1)) rest)) :=
              congrFun (congrArg DFunLike.coe (curryLeft_swap α_τ (L (v 1)) (v 0))) rest
            rw [hsw_β, hβ_10]
            simp only [Fin.cons_zero]
            rw [hupd_10, hsw_α, neg_neg]
          obtain ⟨c, hcL⟩ := scalar_of_commute_three_codim_one (by omega : 2 ≤ r'' + 2)
            hWZx_eq (hdimTx'.trans hdim_Tx) L (fun α hα v => by
              have h0 : (⟨0, by omega⟩ : Fin (r'' + 2)) = 0 := Fin.ext (by simp)
              have h1 : (⟨1, by omega⟩ : Fin (r'' + 2)) = 1 := Fin.ext (by simp)
              rw [h0, h1]
              exact hcomm_L α hα v)
          -- Deduce z₂ - c • x ∈ commonContractionKer T = ⊥, contradiction!
          have hmem_comm : z₂ - c • x ∈ commonContractionKer T := by
            rw [commonContractionKer, Submodule.mem_iInf]
            rintro ⟨τ, hτT⟩
            rw [mem_contractionKer_iff_curryLeft]
            have hdesc_eq : (AlternatingMap.curryLeft τ z₂).compLinearMap σx =
                c • ((AlternatingMap.curryLeft τ x).compLinearMap σx) := by
              ext v
              have hv_cons : v = Fin.cons (v 0) (Matrix.vecTail v) := (Fin.cons_self_tail v).symm
              have h1 := hL_spec (v 0) ⟨τ, hτT⟩
              have h2 := congrFun (congrArg DFunLike.coe h1) (Matrix.vecTail v)
              rw [hcL, LinearMap.smul_apply, LinearMap.id_apply] at h2
              change ((AlternatingMap.curryLeft τ x).compLinearMap σx)
                  (Fin.cons (c • v 0) (Matrix.vecTail v)) =
                ((AlternatingMap.curryLeft τ z₂).compLinearMap σx)
                  (Fin.cons (v 0) (Matrix.vecTail v)) at h2
              have hsmul0 : ((AlternatingMap.curryLeft τ x).compLinearMap σx)
                  (Fin.cons (c • v 0) (Matrix.vecTail v)) =
                  c * ((AlternatingMap.curryLeft τ x).compLinearMap σx)
                    (Fin.cons (v 0) (Matrix.vecTail v)) :=
                congrFun (congrArg DFunLike.coe (hΨx_smul c (v 0) ⟨τ, hτT⟩)) (Matrix.vecTail v)
              rw [hv_cons, ← h2, hsmul0]
              rfl
            have hpull_x := desc_pull_eq_of_le_contractionKer σx hσx (hZx_le_ker τ hτT x hx_Zx)
            have hpull_z := desc_pull_eq_of_le_contractionKer σx hσx (hZx_le_ker τ hτT z₂ hz₂_Zx)
            have hcur_eq : AlternatingMap.curryLeft τ z₂ = c • AlternatingMap.curryLeft τ x := by
              rw [← hpull_z, ← hpull_x, hdesc_eq]
              ext v; rfl
            ext v
            change AlternatingMap.curryLeft τ (z₂ - c • x) v = 0
            have hlin : AlternatingMap.curryLeft τ (z₂ - c • x) =
                AlternatingMap.curryLeft τ z₂ - c • AlternatingMap.curryLeft τ x := by
              ext u'; simp
            rw [hlin, hcur_eq, sub_self]
            rfl
          rw [hcomm, Submodule.mem_bot] at hmem_comm
          have hz₂_eq : z₂ = c • x := sub_eq_zero.mp hmem_comm
          exact hz₂_not_span (hz₂_eq ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))
        · -- Subcase 0b: finrank (W ⧸ K₀) < m' + 3, so finrank (W ⧸ K₀) = m' + 2 and K₀ ≠ ⊥
          have hWK₀_ge : m' + 2 ≤ Module.finrank k (W ⧸ K₀) :=
            finrank_ge_succ_of_two_forms (T := T₀') (by rw [hdimT₀', hT₀_dim]; omega)
          have hWK₀_eq : Module.finrank k (W ⧸ K₀) = m' + 2 := by omega
          have hK₀_pos : 1 ≤ Module.finrank k K₀ := by
            have := Submodule.finrank_quotient_add_finrank K₀
            omega
          have hK₀_ne : K₀ ≠ ⊥ := by
            intro h; rw [h, finrank_bot] at hK₀_pos; omega
          obtain ⟨v, hvK₀, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₀_ne
          obtain ⟨_, hsumAlg⟩ := formAlgebra_split_le T v
          have hTv_ne : T.map (contractAt v) ≠ ⊥ := by
            intro hbot
            have hv_comm : v ∈ commonContractionKer T := by
              rw [commonContractionKer, Submodule.mem_iInf]
              rintro ⟨τ, hτ⟩
              rw [mem_contractionKer_iff_curryLeft]
              have hmem : contractAt v τ ∈ T.map (contractAt v) := ⟨τ, hτ, rfl⟩
              rwa [hbot, Submodule.mem_bot] at hmem
            rw [hcomm, Submodule.mem_bot] at hv_comm
            exact hv0 hv_comm
          obtain ⟨η, hη_mem, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTv_ne
          have hge_Tv : 2 ^ m' ≤ Module.finrank k (FormAlgebra (T.map (contractAt v))) :=
            le_trans (finrank_singleFormAlgebra_ge_two_pow (by omega) hη0)
              (formAlgebra_finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hη_mem))
          have hT₀_in_ker : T₀ ≤ T ⊓ LinearMap.ker (contractAt v) := by
            intro τ hτ
            refine ⟨hT₀_le hτ, ?_⟩
            change AlternatingMap.curryLeft τ v = 0
            rw [← mem_contractionKer_iff_curryLeft]
            exact le_commonContractionKer_iff.mp (le_refl K₀) τ hτ hvK₀
          have hge_Tker : 7 * 2 ^ (m' - 1) ≤
              Module.finrank k (FormAlgebra (T ⊓ LinearMap.ker (contractAt v))) := by
            calc 7 * 2 ^ (m' - 1)
                ≤ Module.finrank k (FormAlgebra T₀') :=
                  seven_mul_two_pow_le_finrank_of_codim_one hm'2 hWK₀_eq
                    (by rw [hdimT₀', hT₀_dim])
              _ = Module.finrank k (FormAlgebra T₀) := hdimAlg₀'
              _ ≤ Module.finrank k (FormAlgebra (T ⊓ LinearMap.ker (contractAt v))) :=
                  formAlgebra_finrank_mono hT₀_in_ker
          have harith : 2 ^ (m' + 2) ≤ 2 ^ m' + 7 * 2 ^ (m' - 1) := by
            have hm'1 : m' = (m' - 1) + 1 := by omega
            have hm'3 : m' + 2 = (m' - 1) + 3 := by omega
            have h1 : 2 ^ (m' + 2) = 8 * 2 ^ (m' - 1) := by rw [hm'3, pow_add]; ring
            have h2 : 2 ^ m' = 2 * 2 ^ (m' - 1) := by
              rw [← mul_comm (2 ^ (m' - 1)) 2, ← pow_succ, ← hm'1]
            omega
          change 2 ^ (m' + 2) ≤ Module.finrank k (FormAlgebra T)
          omega

/-- Corollary: over an infinite field `k`, if `T` is a `≥ 3`-dimensional space of `m`-forms (`m ≥ 1`)
on `V` with `finrank k (FormAlgebra T) < 2 ^ (m + 1)`, then `finrank k (V ⧸ commonContractionKer T) = m + 1`. -/
private theorem finrank_quotient_commonContractionKer_eq_of_three_forms [Infinite k]
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {m : ℕ} (hm : 1 ≤ m) (T : Submodule k (V [⋀^Fin m]→ₗ[k] k))
    (hT3 : 3 ≤ Module.finrank k T)
    (hsmall : Module.finrank k (FormAlgebra T) < 2 ^ (m + 1)) :
    Module.finrank k (V ⧸ commonContractionKer T) = m + 1 := by
  let K := commonContractionKer T
  obtain ⟨σ, hσ⟩ := K.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ K)
  obtain ⟨hdimT', hdimAlg', hcomm'⟩ := descend_finrank_and_formAlgebra σ hσ T (le_refl K)
  rw [Submodule.mkQ_map_self] at hcomm'
  set T' := T.map (pullFormLinear m σ)
  have hge : m + 1 ≤ Module.finrank k (V ⧸ K) :=
    finrank_ge_succ_of_two_forms (T := T') (by omega)
  have hle : Module.finrank k (V ⧸ K) ≤ m + 1 := by
    by_contra hgt
    have hge2 : m + 2 ≤ Module.finrank k (V ⧸ K) := by omega
    have hpow := two_pow_le_finrank_formAlgebra_of_three_forms m hm T' hcomm'
      (by omega) hge2
    omega
  change Module.finrank k (V ⧸ K) = m + 1
  omega



private theorem contractionKer_le_curryLeft {V : Type*} [AddCommGroup V] [Module k V]
    {s : ℕ} (τ : V [⋀^Fin (s + 1)]→ₗ[k] k) (x : V) :
    contractionKer τ ≤ contractionKer (AlternatingMap.curryLeft τ x) := by
  intro z hz y
  rw [← formEval_ι_mul, ← mul_assoc]
  have hanti := ι_mul_mem_exteriorPower_anticomm x (ι_mem_exteriorPower_one (k := k) z)
  rw [hanti, pow_one, neg_one_zsmul, neg_mul, map_neg, mul_assoc,
      hz (ExteriorAlgebra.ι k x * y), neg_zero]

private theorem no_isotropic_three_on_quotient [Infinite k] (h2 : (2 : k) ≠ 0)
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D]
    {m b : ℕ} (hm : 3 ≤ m) (hb : 6 ≤ b) (hdim : Module.finrank k D = (m + 3) + b)
    (τ : D [⋀^Fin (m + 3)]→ₗ[k] k) (hτ : τ ≠ 0) (heff : IsEffective τ)
    (hsmall : Module.finrank k (SingleFormAlgebra τ) < 2 ^ (m + 4))
    (hnoiso : ¬ ∃ Y : Submodule k D, IsIsotropic τ Y ∧ Module.finrank k Y = 3)
    (x : D) (hZ_le : Module.finrank k (contractionKer (AlternatingMap.curryLeft τ x)) ≤ 2)
    (σ : (D ⧸ contractionKer (AlternatingMap.curryLeft τ x)) →ₗ[k] D)
    (hσ : (contractionKer (AlternatingMap.curryLeft τ x)).mkQ.comp σ = LinearMap.id) :
    ¬ ∃ Y : Submodule k (D ⧸ contractionKer (AlternatingMap.curryLeft τ x)),
        IsIsotropic ((AlternatingMap.curryLeft τ x).compLinearMap σ) Y ∧
        Module.finrank k Y = 3 := by
  let Z := contractionKer (AlternatingMap.curryLeft τ x)
  let α : (D ⧸ Z) [⋀^Fin (m + 2)]→ₗ[k] k := (AlternatingMap.curryLeft τ x).compLinearMap σ
  obtain ⟨heff_α, hdimAlg_α⟩ := descend_singleForm (AlternatingMap.curryLeft τ x) σ hσ
  change Module.finrank k (SingleFormAlgebra α) =
    Module.finrank k (SingleFormAlgebra (AlternatingMap.curryLeft τ x)) at hdimAlg_α
  have hsmall_α : Module.finrank k (SingleFormAlgebra α) < 2 ^ (m + 3) := by
    let Tτ := Submodule.span k ({τ} : Set (D [⋀^Fin (m + 3)]→ₗ[k] k))
    have hmap : Tτ.map (contractAt x) =
        Submodule.span k ({AlternatingMap.curryLeft τ x} : Set _) := by
      rw [Submodule.map_span, Set.image_singleton]; rfl
    have h2mul := two_mul_finrank_contraction_le Tτ x
    rw [hmap] at h2mul
    change 2 * Module.finrank k (SingleFormAlgebra (AlternatingMap.curryLeft τ x)) ≤
      Module.finrank k (SingleFormAlgebra τ) at h2mul
    have hpow : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by
      rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]; ring
    omega
  rintro ⟨Y, hisoY, hdimY⟩
  change IsIsotropic α Y at hisoY
  have hinj_cα : Function.Injective (contractForm α) := by
    rw [← LinearMap.ker_eq_bot, ker_contractForm]
    exact heff_α
  let TY : Submodule k ((D ⧸ Z) [⋀^Fin (m + 1)]→ₗ[k] k) := Y.map (contractForm α)
  have hdimTY : Module.finrank k TY = 3 := by
    let i1 : Y →ₗ[k] TY :=
      { toFun := fun y => ⟨contractForm α y.1, ⟨y.1, y.2, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add (contractForm α) a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul (contractForm α) c a.1) }
    have hinj1 : Function.Injective i1 := fun a b h =>
      Subtype.ext (hinj_cα (congrArg (fun z => z.1) h))
    have hsurj1 : Function.Surjective i1 := by
      rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    rw [← hdimY]
    exact le_antisymm
      (LinearMap.finrank_le_finrank_of_surjective hsurj1)
      (LinearMap.finrank_le_finrank_of_injective (f := i1) hinj1)
  have hsmall_TY : Module.finrank k (FormAlgebra TY) < 2 ^ (m + 2) := by
    have h2mul := two_mul_finrank_isotropic_contraction_le α Y hisoY
    change 2 * Module.finrank k (FormAlgebra TY) ≤
      Module.finrank k (SingleFormAlgebra α) at h2mul
    have hpow : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by
      rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
    omega
  let K := commonContractionKer TY
  have hDK : Module.finrank k ((D ⧸ Z) ⧸ K) = m + 2 :=
    finrank_quotient_commonContractionKer_eq_of_three_forms (by omega : 1 ≤ m + 1)
      TY (by omega) hsmall_TY
  have hisoK : IsIsotropic α K := by
    rw [isIsotropic_iff_curryLeft₂]
    intro z hz z' hz'
    have hz_Y : ∀ y ∈ Y, AlternatingMap.curryLeft (AlternatingMap.curryLeft α y) z = 0 := by
      intro y hy
      rw [← mem_contractionKer_iff_curryLeft]
      exact le_commonContractionKer_iff.mp (le_refl K) (contractForm α y) ⟨y, hy, rfl⟩ hz
    let Yz : Submodule k (D ⧸ Z) := Y ⊔ Submodule.span k ({z} : Set (D ⧸ Z))
    have hisoYz : IsIsotropic α Yz := by
      rw [isIsotropic_iff_curryLeft₂]
      intro u hu v hv
      rw [Submodule.mem_sup] at hu hv
      rcases hu with ⟨y₁, hy₁, s₁, hs₁, rfl⟩
      rcases hv with ⟨y₂, hy₂, s₂, hs₂, rfl⟩
      rw [Submodule.mem_span_singleton] at hs₁ hs₂
      rcases hs₁ with ⟨c₁, rfl⟩
      rcases hs₂ with ⟨c₂, rfl⟩
      have hyy : AlternatingMap.curryLeft (AlternatingMap.curryLeft α y₁) y₂ = 0 :=
        (isIsotropic_iff_curryLeft₂ α Y).mp hisoY y₁ hy₁ y₂ hy₂
      have hyz : AlternatingMap.curryLeft (AlternatingMap.curryLeft α y₁) z = 0 :=
        hz_Y y₁ hy₁
      have hzy : AlternatingMap.curryLeft (AlternatingMap.curryLeft α z) y₂ = 0 := by
        rw [curryLeft_swap, hz_Y y₂ hy₂, neg_zero]
      have hzz : AlternatingMap.curryLeft (AlternatingMap.curryLeft α z) z = 0 :=
        curryLeft_self α z
      ext w
      change (contractForm (contractForm α (y₁ + c₁ • z)) (y₂ + c₂ • z)) w = 0
      rw [map_add (contractForm α), map_smul (contractForm α)]
      change (contractForm (contractForm α y₁ + c₁ • contractForm α z) (y₂ + c₂ • z)) w = 0
      rw [map_add, map_smul]
      change (contractForm (contractForm α y₁) y₂ + c₁ • contractForm (contractForm α z) y₂ +
        c₂ • (contractForm (contractForm α y₁) z + c₁ • contractForm (contractForm α z) z)) w = 0
      change (AlternatingMap.curryLeft (AlternatingMap.curryLeft α y₁) y₂ +
        c₁ • AlternatingMap.curryLeft (AlternatingMap.curryLeft α z) y₂ +
        c₂ • (AlternatingMap.curryLeft (AlternatingMap.curryLeft α y₁) z +
          c₁ • AlternatingMap.curryLeft (AlternatingMap.curryLeft α z) z)) w = 0
      rw [hyy, hyz, hzy, hzz]
      simp
    let TYz := Yz.map (contractForm α)
    have hTY_le : TY ≤ TYz := Submodule.map_mono le_sup_left
    have hTYz_ge3 : 3 ≤ Module.finrank k TYz := by
      have := Submodule.finrank_mono hTY_le
      omega
    have hsmall_TYz : Module.finrank k (FormAlgebra TYz) < 2 ^ (m + 2) := by
      have h2mul := two_mul_finrank_isotropic_contraction_le α Yz hisoYz
      change 2 * Module.finrank k (FormAlgebra TYz) ≤
        Module.finrank k (SingleFormAlgebra α) at h2mul
      have hpow : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by
        rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
      omega
    have hDKz : Module.finrank k ((D ⧸ Z) ⧸ commonContractionKer TYz) = m + 2 :=
      finrank_quotient_commonContractionKer_eq_of_three_forms (by omega : 1 ≤ m + 1)
        TYz hTYz_ge3 hsmall_TYz
    have hKz_le : commonContractionKer TYz ≤ K := by
      rw [le_commonContractionKer_iff]
      intro η hη
      exact le_commonContractionKer_iff.mp (le_refl _) η (hTY_le hη)
    have hKz_dim : Module.finrank k (commonContractionKer TYz) = Module.finrank k K := by
      have h1 := Submodule.finrank_quotient_add_finrank K
      have h2 := Submodule.finrank_quotient_add_finrank (commonContractionKer TYz)
      omega
    have hKz_eq : commonContractionKer TYz = K :=
      Submodule.eq_of_le_of_finrank_eq hKz_le hKz_dim
    have hz'_mem : z' ∈ commonContractionKer TYz := hKz_eq.symm ▸ hz'
    have hz_in_TYz : contractForm α z ∈ TYz :=
      ⟨z, Submodule.mem_sup_right (Submodule.subset_span rfl), rfl⟩
    rw [← mem_contractionKer_iff_curryLeft]
    exact le_commonContractionKer_iff.mp (le_refl _) (contractForm α z) hz_in_TYz hz'_mem
  -- Lift K ≤ D ⧸ Z to Ktilde ≤ D and apply Lemma 5.2 (five_quad_lift)
  let Ktilde : Submodule k D := K.comap Z.mkQ
  have hker : Z ≤ Ktilde := by
    intro u hu
    change Submodule.Quotient.mk u ∈ K
    rw [(Submodule.Quotient.mk_eq_zero Z).mpr hu]
    exact K.zero_mem
  have hpull : α.compLinearMap Z.mkQ = AlternatingMap.curryLeft τ x :=
    desc_pull_eq_of_le_contractionKer σ hσ (le_refl Z)
  have hiso_lift : IsIsotropic (AlternatingMap.curryLeft τ x) Ktilde := by
    rw [← hpull]
    exact (isIsotropic_compLinearMap_comap_of_surjective (Submodule.mkQ_surjective Z) α K).mpr hisoK
  let qmap : D →ₗ[k] ((D ⧸ Z) ⧸ K) := K.mkQ.comp Z.mkQ
  have hq_surj : Function.Surjective qmap :=
    (Submodule.mkQ_surjective K).comp (Submodule.mkQ_surjective Z)
  have hq_ker : LinearMap.ker qmap = Ktilde := by
    ext u
    simp only [LinearMap.mem_ker, qmap, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  have hDKtilde : Module.finrank k (D ⧸ Ktilde) = m + 2 := by
    have hrange : LinearMap.range qmap = ⊤ := LinearMap.range_eq_top.mpr hq_surj
    calc Module.finrank k (D ⧸ Ktilde)
        = Module.finrank k (D ⧸ LinearMap.ker qmap) :=
            (Submodule.quotEquivOfEq _ _ hq_ker.symm).finrank_eq
      _ = Module.finrank k (LinearMap.range qmap) := qmap.quotKerEquivRange.finrank_eq
      _ = Module.finrank k (⊤ : Submodule k ((D ⧸ Z) ⧸ K)) := by rw [hrange]
      _ = Module.finrank k ((D ⧸ Z) ⧸ K) := finrank_top k _
      _ = m + 2 := hDK
  have hk5 : 5 + Module.finrank k Z ≤ Module.finrank k Ktilde := by
    have := Submodule.finrank_quotient_add_finrank Ktilde
    change Module.finrank k Z ≤ 2 at hZ_le
    omega
  exact hnoiso (five_quad_lift h2 τ hτ heff hsmall x Ktilde hker hiso_lift hk5 hDKtilde)

/-! ### Step 4 (Case 2): Nonscalar operator decomposition into two volume forms -/

private def CommutesInSlots {V : Type*} [AddCommGroup V] [Module k V]
    {n : ℕ} (α : V [⋀^Fin (n + 1)]→ₗ[k] k) (L : Module.End k V) : Prop :=
  ∀ (i : Fin (n + 1)) (v : Fin (n + 1) → V),
    α (Function.update v 0 (L (v 0))) = α (Function.update v i (L (v i)))

private theorem commutesInSlots_of_slot_one {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} (α : V [⋀^Fin (m + 2)]→ₗ[k] k) (L : Module.End k V)
    (h01 : ∀ v : Fin (m + 2) → V,
      α (Function.update v 0 (L (v 0))) = α (Function.update v 1 (L (v 1)))) :
    CommutesInSlots α L := by
  intro i v
  by_cases hi0 : i = 0
  · subst hi0; rfl
  · by_cases hi1 : i = 1
    · subst hi1; exact h01 v
    · have h01_ne : (0 : Fin (m + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 i
      have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01_ne (Ne.symm hi0)
      have hσ1 : σ 1 = i := Equiv.swap_apply_left 1 i
      let w : Fin (m + 2) → V := v ∘ σ
      have hupd0 : Function.update w 0 (L (w 0)) = (Function.update v 0 (L (v 0))) ∘ σ := by
        ext j
        by_cases hj0 : j = 0
        · subst hj0; simp [w, hσ0]
        · have hσj0 : σ j ≠ 0 := fun h => hj0 (σ.injective (h.trans hσ0.symm))
          simp [w, Function.update_of_ne hj0, Function.update_of_ne hσj0]
      have hupd1 : Function.update w 1 (L (w 1)) = (Function.update v i (L (v i))) ∘ σ := by
        ext j
        by_cases hj1 : j = 1
        · subst hj1; simp [w, hσ1]
        · have hσji : σ j ≠ i := fun h => hj1 (σ.injective (h.trans hσ1.symm))
          simp [w, Function.update_of_ne hj1, Function.update_of_ne hσji]
      have hw := h01 w
      rw [hupd0, hupd1, α.map_perm, α.map_perm] at hw
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · simpa [Units.smul_def, hs] using hw
      · have hw' : - α (Function.update v 0 (L (v 0))) =
            - α (Function.update v i (L (v i))) := by
          simpa [Units.smul_def, hs] using hw
        exact neg_inj.mp hw'

private theorem commutesInSlots_of_curryLeft {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} (α β : V [⋀^Fin (m + 2)]→ₗ[k] k) (T : Module.End k V)
    (hβT : ∀ u : V, AlternatingMap.curryLeft β u = AlternatingMap.curryLeft α (T u)) :
    CommutesInSlots α T := by
  apply commutesInSlots_of_slot_one
  intro v
  let rest : Fin m → V := fun t => v t.succ.succ
  have hv_eq : v = Fin.cons (v 0) (Fin.cons (v 1) rest) := by
    ext j
    refine Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) j
  have hupd0 : Function.update v 0 (T (v 0)) = Fin.cons (T (v 0)) (Fin.cons (v 1) rest) := by
    ext j
    refine Fin.cases (by simp) (fun i => Fin.cases (by simp) (fun t => by simp [rest]) i) j
  have hupd1 : Function.update v 1 (T (v 1)) = Fin.cons (v 0) (Fin.cons (T (v 1)) rest) := by
    ext j
    refine Fin.cases (by simp) (fun i => Fin.cases (by simp) (fun t => ?_) i) j
    have ht1 : t.succ.succ ≠ (1 : Fin (m + 2)) := fun h =>
      Fin.succ_ne_zero t (Fin.succ_inj.mp h)
    simp [Function.update_of_ne ht1, rest]
  rw [hupd0, hupd1]
  have h1 : α (Fin.cons (T (v 0)) (Fin.cons (v 1) rest)) =
      β (Fin.cons (v 0) (Fin.cons (v 1) rest)) :=
    (congrFun (congrArg DFunLike.coe (hβT (v 0))) (Fin.cons (v 1) rest)).symm
  have h2 : β (Fin.cons (v 0) (Fin.cons (v 1) rest)) =
      - β (Fin.cons (v 1) (Fin.cons (v 0) rest)) :=
    congrFun (congrArg DFunLike.coe (curryLeft_swap β (v 0) (v 1))) rest
  have h3 : β (Fin.cons (v 1) (Fin.cons (v 0) rest)) =
      α (Fin.cons (T (v 1)) (Fin.cons (v 0) rest)) :=
    congrFun (congrArg DFunLike.coe (hβT (v 1))) (Fin.cons (v 0) rest)
  have h4 : α (Fin.cons (T (v 1)) (Fin.cons (v 0) rest)) =
      - α (Fin.cons (v 0) (Fin.cons (T (v 1)) rest)) :=
    congrFun (congrArg DFunLike.coe (curryLeft_swap α (T (v 1)) (v 0))) rest
  rw [h1, h2, h3, h4, neg_neg]

private theorem commutesInSlots_mul {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} (hm : 1 ≤ m) {α : V [⋀^Fin (m + 2)]→ₗ[k] k} {L M : Module.End k V}
    (hL : CommutesInSlots α L) (hM : CommutesInSlots α M) :
    CommutesInSlots α (L * M) := by
  intro i v
  by_cases hi0 : i = 0
  · subst hi0; rfl
  · let j : Fin (m + 2) := if i = 1 then ⟨2, by omega⟩ else 1
    have hj0 : j ≠ 0 := by
      by_cases hi1 : i = 1 <;> simp [j, hi1, Fin.ext_iff]
    have hji : j ≠ i := by
      by_cases hi1 : i = 1
      · subst hi1; simp [j, Fin.ext_iff]
      · simp [j, hi1]; exact fun h => hi1 h.symm
    let v₁ := Function.update v 0 (M (v 0))
    let v₂ := Function.update v j (L (v j))
    let v₃ := Function.update v i (M (v i))
    have e1 : Function.update v 0 ((L * M) (v 0)) = Function.update v₁ 0 (L (v₁ 0)) := by
      ext r; by_cases hr : r = 0
      · subst hr; simp [v₁]
      · simp [v₁, Function.update_of_ne hr]
    have e2 : Function.update v₁ j (L (v₁ j)) = Function.update v₂ 0 (M (v₂ 0)) := by
      ext r
      by_cases hr0 : r = 0
      · subst hr0; simp [v₁, v₂, Function.update_of_ne hj0.symm]
      · by_cases hrj : r = j
        · subst hrj; simp [v₁, v₂, Function.update_of_ne hj0]
        · simp [v₁, v₂, Function.update_of_ne hr0, Function.update_of_ne hrj]
    have e3 : Function.update v₂ i (M (v₂ i)) = Function.update v₃ j (L (v₃ j)) := by
      ext r
      by_cases hri : r = i
      · subst hri; simp [v₂, v₃, Function.update_of_ne hji.symm]
      · by_cases hrj : r = j
        · subst hrj; simp [v₂, v₃, Function.update_of_ne hji]
        · simp [v₂, v₃, Function.update_of_ne hri, Function.update_of_ne hrj]
    have e4 : Function.update v₃ i (L (v₃ i)) = Function.update v i ((L * M) (v i)) := by
      ext r; by_cases hri : r = i
      · subst hri; simp [v₃]
      · simp [v₃, Function.update_of_ne hri]
    rw [e1, hL j v₁, e2, hM i v₂, e3, ← hL j v₃, hL i v₃, e4]

private theorem commutesInSlots_aeval {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} (hm : 1 ≤ m) {α : V [⋀^Fin (m + 2)]→ₗ[k] k} {T : Module.End k V}
    (hT : CommutesInSlots α T) (p : Polynomial k) :
    CommutesInSlots α (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro i v
    have hself : ∀ r : Fin (m + 2), Function.update v r (v r) = v := fun r => by
      ext s; by_cases hs : s = r
      · subst hs; simp
      · simp [Function.update_of_ne hs]
    rw [Polynomial.aeval_C]
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      α.map_update_smul, hself]
  | add p q hp hq =>
    intro i v
    rw [map_add]
    change α (Function.update v 0 (Polynomial.aeval T p (v 0) + Polynomial.aeval T q (v 0))) =
      α (Function.update v i (Polynomial.aeval T p (v i) + Polynomial.aeval T q (v i)))
    rw [α.map_update_add, α.map_update_add, hp i v, hq i v]
  | monomial n a ih =>
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [hmul, map_mul, Polynomial.aeval_X]
    exact commutesInSlots_mul hm ih hT

private theorem commutesInSlots_idempotent_apply {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} {α : V [⋀^Fin (m + 2)]→ₗ[k] k} {P : Module.End k V}
    (hP : CommutesInSlots α P) (hidem : P * P = P) (v : Fin (m + 2) → V) :
    α (Function.update v 0 (P (v 0))) = α (P ∘ v) := by
  have aux : ∀ r : ℕ, 1 ≤ r → r ≤ m + 2 →
      α (fun j : Fin (m + 2) => if j.1 < r then P (v j) else v j) =
        α (Function.update v 0 (P (v 0))) := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro hr1 hrm
      rcases eq_or_lt_of_le hr1 with h0 | hr_pos
      · have hr0 : r = 0 := by omega
        subst hr0
        have heq : (fun j : Fin (m + 2) => if j.1 < 1 then P (v j) else v j) =
            Function.update v 0 (P (v 0)) := by
          ext j
          by_cases hj : j = 0
          · subst hj; simp
          · have hj_pos : ¬ (j.1 < 1) := by
              have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
              omega
            simp [hj_pos, Function.update_of_ne hj]
        rw [heq]
      · have hr_ge1 : 1 ≤ r := by omega
        let w : Fin (m + 2) → V := fun j => if j.1 < r then P (v j) else v j
        let idx : Fin (m + 2) := ⟨r, hrm⟩
        have hw0 : Function.update w 0 (P (w 0)) = w := by
          ext j
          by_cases hj : j = 0
          · subst hj
            have h0_lt : 0 < r := hr_ge1
            have hPP : P (P (v 0)) = P (v 0) := by
              have := LinearMap.congr_fun hidem (v 0)
              simpa using this
            change P (if 0 < r then P (v 0) else v 0) = if 0 < r then P (v 0) else v 0
            rw [if_pos h0_lt, hPP]
          · simp [Function.update_of_ne hj]
        have hw_idx : Function.update w idx (P (w idx)) =
            (fun j : Fin (m + 2) => if j.1 < r + 1 then P (v j) else v j) := by
          ext j
          by_cases hj : j = idx
          · subst hj
            have hnot : ¬ (idx.1 < r) := by dsimp [idx]; omega
            have hlt : idx.1 < r + 1 := by dsimp [idx]; omega
            simp [w, hnot, hlt]
          · have hne : j.1 ≠ r := fun h => hj (Fin.ext h)
            have hiff : (j.1 < r + 1) ↔ (j.1 < r) := by omega
            simp [w, Function.update_of_ne hj, hiff]
        rw [← hw_idx, ← hP idx w, hw0]
        exact ih hr_ge1 (by omega)
  have hfull := aux (m + 2) (by omega) le_rfl
  have hall : (fun j : Fin (m + 2) => if j.1 < m + 2 then P (v j) else v j) = P ∘ v := by
    ext j; simp [j.is_lt]
  rw [hall] at hfull
  exact hfull.symm

private theorem no_nilpotent_commute {U : Type*} [AddCommGroup U] [Module k U]
    [Module.Finite k U] {m : ℕ} (hm : 3 ≤ m)
    (αU : U [⋀^Fin (m + 2)]→ₗ[k] k) (heffU : IsEffective αU)
    (hnoisoU : ¬ ∃ Y : Submodule k U, IsIsotropic αU Y ∧ Module.finrank k Y = 3) :
    ∀ (d : ℕ) (S : Module.End k U), CommutesInSlots αU S → S ^ d = 0 → S = 0 := by
  have hsq : ∀ N : Module.End k U, CommutesInSlots αU N → N * N = 0 → N = 0 := by
    intro N hN hNN
    by_contra hN_ne
    have hex_x₀ : ∃ x₀ : U, N x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hN_ne (LinearMap.ext hall)
    obtain ⟨x₀, hx₀⟩ := hex_x₀
    have hiso_range : IsIsotropic αU (LinearMap.range N) := by
      rw [isIsotropic_iff_curryLeft₂]
      rintro u₁ ⟨x₁, rfl⟩ u₂ ⟨x₂, rfl⟩
      ext w
      let v : Fin (m + 2) → U := Fin.cons x₁ (Fin.cons (N x₂) w)
      have hupd0 : Function.update v 0 (N (v 0)) = Fin.cons (N x₁) (Fin.cons (N x₂) w) := by
        ext j; refine Fin.cases (by simp [v]) (fun i => by simp [v]) j
      have hupd1 : Function.update v 1 (N (v 1)) = Fin.cons x₁ (Fin.cons ((N * N) x₂) w) := by
        ext j
        refine Fin.cases (by simp [v]) (fun i => Fin.cases (by simp [v]) (fun t => ?_) i) j
        have ht1 : t.succ.succ ≠ (1 : Fin (m + 2)) := fun h =>
          Fin.succ_ne_zero t (Fin.succ_inj.mp h)
        simp [v, Function.update_of_ne ht1]
      change αU (Fin.cons (N x₁) (Fin.cons (N x₂) w)) = 0
      rw [← hupd0, hN 1 v, hupd1, hNN, LinearMap.zero_apply]
      exact αU.map_coord_zero (1 : Fin (m + 2)) rfl
    let η : U [⋀^Fin (m + 1)]→ₗ[k] k := AlternatingMap.curryLeft αU (N x₀)
    have hη_ne : η ≠ 0 := by
      intro h0
      have hmem : N x₀ ∈ contractionKer αU := (mem_contractionKer_iff_curryLeft αU (N x₀)).mpr h0
      rw [heffU, Submodule.mem_bot] at hmem
      exact hx₀ hmem
    have hker_le : LinearMap.ker N ≤ contractionKer η := by
      intro z hz
      rw [mem_contractionKer_iff_curryLeft]
      ext w
      let v : Fin (m + 2) → U := Fin.cons x₀ (Fin.cons z w)
      have hupd0 : Function.update v 0 (N (v 0)) = Fin.cons (N x₀) (Fin.cons z w) := by
        ext j; refine Fin.cases (by simp [v]) (fun i => by simp [v]) j
      have hupd1 : Function.update v 1 (N (v 1)) = Fin.cons x₀ (Fin.cons (N z) w) := by
        ext j
        refine Fin.cases (by simp [v]) (fun i => Fin.cases (by simp [v]) (fun t => ?_) i) j
        have ht1 : t.succ.succ ≠ (1 : Fin (m + 2)) := fun h =>
          Fin.succ_ne_zero t (Fin.succ_inj.mp h)
        simp [v, Function.update_of_ne ht1]
      change αU (Fin.cons (N x₀) (Fin.cons z w)) = 0
      rw [← hupd0, hN 1 v, hupd1, LinearMap.mem_ker.mp hz]
      exact αU.map_coord_zero (1 : Fin (m + 2)) rfl
    have hquot_ge : m + 1 ≤ Module.finrank k (U ⧸ LinearMap.ker N) := by
      by_contra hlt
      exact hη_ne (alternating_eq_zero_of_finrank_quotient_lt hker_le (by omega))
    have hrange_ge : 3 ≤ Module.finrank k (LinearMap.range N) := by
      have heq := N.quotKerEquivRange.finrank_eq
      omega
    obtain ⟨Y, hY_le, hY_dim⟩ := exists_submodule_finrank_eq (LinearMap.range N) hrange_ge
    exact hnoisoU ⟨Y, isIsotropic_mono hY_le hiso_range, hY_dim⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S hS hSd
    rcases d with _ | d'
    · rw [pow_zero] at hSd
      calc S = (1 : Module.End k U) * S := (one_mul S).symm
        _ = 0 * S := by rw [hSd]
        _ = 0 := zero_mul S
    · rcases d' with _ | d''
      · simpa using hSd
      · let N : Module.End k U := S ^ (d'' + 1)
        have hN_comm : CommutesInSlots αU N := by
          have haev : Polynomial.aeval S (Polynomial.X ^ (d'' + 1) : Polynomial k) = N := by
            simp [N]
          rw [← haev]
          exact commutesInSlots_aeval (by omega) hS _
        have hNN : N * N = 0 := by
          have hpow : (d'' + 1) + (d'' + 1) = (d'' + 2) + d'' := by omega
          calc N * N = S ^ ((d'' + 1) + (d'' + 1)) := (pow_add S _ _).symm
            _ = S ^ ((d'' + 2) + d'') := by rw [hpow]
            _ = S ^ (d'' + 2) * S ^ d'' := pow_add S _ _
            _ = 0 * S ^ d'' := by rw [hSd]
            _ = 0 := zero_mul _
        have hN0 : S ^ (d'' + 1) = 0 := hsq N hN_comm hNN
        exact ih (d'' + 1) (by omega) S hS hN0

private theorem coprime_split_commute [IsAlgClosed k]
    {U : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U]
    {m : ℕ} (hm : 3 ≤ m)
    (αU : U [⋀^Fin (m + 2)]→ₗ[k] k) (hαU : αU ≠ 0) (heffU : IsEffective αU)
    (hnoisoU : ¬ ∃ Y : Submodule k U, IsIsotropic αU Y ∧ Module.finrank k Y = 3)
    (L : Module.End k U) (hL : CommutesInSlots αU L) :
    (∃ c : k, L = c • (1 : Module.End k U)) ∨
    (∃ (P₁ P₂ : Module.End k U) (μ₁ : k),
      P₁ + P₂ = 1 ∧ P₁ * P₂ = 0 ∧ P₂ * P₁ = 0 ∧
      P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧
      CommutesInSlots αU P₁ ∧ CommutesInSlots αU P₂ ∧
      IsCompl (LinearMap.range P₁) (LinearMap.range P₂) ∧
      αU.compLinearMap P₁ ≠ 0 ∧ αU.compLinearMap P₂ ≠ 0 ∧
      m + 2 ≤ Module.finrank k (LinearMap.range P₁) ∧
      m + 2 ≤ Module.finrank k (LinearMap.range P₂) ∧
      (∀ x : U, L (P₁ x) = μ₁ • P₁ x) ∧
      (∀ x : U, P₁ (L x) = L (P₁ x)) ∧
      (∀ x : U, P₂ (L x) = L (P₂ x))) := by
  have hU_dim_ge : m + 2 ≤ Module.finrank k U := by
    by_contra hlt
    exact hαU (alternating_eq_zero_of_finrank_lt (by omega) αU)
  have hU_pos : 0 < Module.finrank k U := by omega
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hU_pos
  have : Nontrivial (Module.End k U) := by
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    exact ⟨⟨1, 0, fun h => hu (by simpa using LinearMap.congr_fun h u)⟩⟩
  have hint : IsIntegral k L := Algebra.IsIntegral.isIntegral L
  set mp := minpoly k L
  have hmp_monic : mp.Monic := minpoly.monic hint
  have hmp_ne : mp ≠ 0 := hmp_monic.ne_zero
  have hmp_pos : 0 < mp.natDegree := minpoly.natDegree_pos hint
  have hmp_deg : mp.degree ≠ 0 := (Polynomial.natDegree_pos_iff_degree_pos.mp hmp_pos).ne'
  obtain ⟨μ₁, hμ₁⟩ := IsAlgClosed.exists_root mp hmp_deg
  obtain ⟨q, hmp_eq, hndvd⟩ := mp.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hmp_ne μ₁
  set d₁ := mp.rootMultiplicity μ₁
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra hd0
    have hd_zero : d₁ = 0 := by omega
    rw [hd_zero, pow_zero, one_mul] at hmp_eq
    exact hndvd (hmp_eq ▸ Polynomial.dvd_iff_isRoot.mpr hμ₁)
  set p₁ : Polynomial k := (Polynomial.X - Polynomial.C μ₁) ^ d₁
  have hp₁_ne : p₁ ≠ 0 := pow_ne_zero d₁ (Polynomial.X_sub_C_ne_zero μ₁)
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hmp_eq ▸ hmp_ne)
  by_cases hq_deg0 : q.natDegree = 0
  · left
    have hq_monic : q.Monic := by
      have hp₁_monic : p₁.Monic := (Polynomial.monic_X_sub_C μ₁).pow d₁
      have hprod_monic : (p₁ * q).Monic := hmp_eq ▸ hmp_monic
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hp₁_monic.leadingCoeff, one_mul]
        at hprod_monic
      exact hprod_monic
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg0
    have haev0 : Polynomial.aeval L mp = 0 := minpoly.aeval k L
    rw [hmp_eq, hq_one, mul_one] at haev0
    let S : Module.End k U := L - μ₁ • (1 : Module.End k U)
    have hS_aev : Polynomial.aeval L (Polynomial.X - Polynomial.C μ₁) = S := by
      simp [S, Algebra.algebraMap_eq_smul_one]
    have hS_comm : CommutesInSlots αU S := by
      rw [← hS_aev]
      exact commutesInSlots_aeval (by omega) hL _
    have hSd : S ^ d₁ = 0 := by
      simpa [p₁, map_pow, hS_aev] using haev0
    have hS0 : S = 0 := no_nilpotent_commute hm αU heffU hnoisoU d₁ S hS_comm hSd
    exact ⟨μ₁, sub_eq_zero.mp hS0⟩
  · right
    have hq_eval_ne : q.eval μ₁ ≠ 0 := fun h0 =>
      hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
    obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := q) (a := μ₁)
    have hcop_base : IsCoprime (Polynomial.X - Polynomial.C μ₁) q := by
      refine ⟨- Polynomial.C (q.eval μ₁)⁻¹ * r, Polynomial.C (q.eval μ₁)⁻¹, ?_⟩
      have hsub : q - (Polynomial.X - Polynomial.C μ₁) * r = Polynomial.C (q.eval μ₁) := by
        have h1 : q = (Polynomial.X - Polynomial.C μ₁) * r + Polynomial.C (q.eval μ₁) :=
          sub_eq_iff_eq_add.mp hr
        conv_lhs => rw [h1]
        ring
      calc (- Polynomial.C (q.eval μ₁)⁻¹ * r) * (Polynomial.X - Polynomial.C μ₁) +
              Polynomial.C (q.eval μ₁)⁻¹ * q
          = Polynomial.C (q.eval μ₁)⁻¹ * (q - (Polynomial.X - Polynomial.C μ₁) * r) := by ring
        _ = Polynomial.C (q.eval μ₁)⁻¹ * Polynomial.C (q.eval μ₁) := by rw [hsub]
        _ = Polynomial.C ((q.eval μ₁)⁻¹ * q.eval μ₁) := by rw [Polynomial.C_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hq_eval_ne, Polynomial.C_1]
    have hcop : IsCoprime p₁ q := hcop_base.pow_left
    rcases hcop with ⟨a, b, hab⟩
    let P₁ : Module.End k U := Polynomial.aeval L (b * q)
    let P₂ : Module.End k U := Polynomial.aeval L (a * p₁)
    have haev_mp : Polynomial.aeval L mp = 0 := minpoly.aeval k L
    have hsum1 : P₁ + P₂ = 1 := by
      change Polynomial.aeval L (b * q) + Polynomial.aeval L (a * p₁) = 1
      rw [← map_add, add_comm (b * q), hab, map_one]
    have hP12 : P₁ * P₂ = 0 := by
      change Polynomial.aeval L (b * q) * Polynomial.aeval L (a * p₁) = 0
      rw [← map_mul, show (b * q) * (a * p₁) = (a * b) * (p₁ * q) by ring,
          ← hmp_eq, map_mul, haev_mp, mul_zero]
    have hP21 : P₂ * P₁ = 0 := by
      change Polynomial.aeval L (a * p₁) * Polynomial.aeval L (b * q) = 0
      rw [← map_mul, show (a * p₁) * (b * q) = (a * b) * (p₁ * q) by ring,
          ← hmp_eq, map_mul, haev_mp, mul_zero]
    have hP11 : P₁ * P₁ = P₁ := by
      calc P₁ * P₁ = P₁ * P₁ + P₁ * P₂ := by rw [hP12, add_zero]
        _ = P₁ * (P₁ + P₂) := (mul_add P₁ P₁ P₂).symm
        _ = P₁ := by rw [hsum1, mul_one]
    have hP22 : P₂ * P₂ = P₂ := by
      calc P₂ * P₂ = P₂ * P₁ + P₂ * P₂ := by rw [hP21, zero_add]
        _ = P₂ * (P₁ + P₂) := (mul_add P₂ P₁ P₂).symm
        _ = P₂ := by rw [hsum1, mul_one]
    have hP1_comm : CommutesInSlots αU P₁ := commutesInSlots_aeval (by omega) hL (b * q)
    have hP2_comm : CommutesInSlots αU P₂ := commutesInSlots_aeval (by omega) hL (a * p₁)
    have hmp_nat : mp.natDegree = p₁.natDegree + q.natDegree := by
      rw [hmp_eq, Polynomial.natDegree_mul hp₁_ne hq_ne]
    have hp₁_nat : p₁.natDegree = d₁ := by
      simp [p₁, Polynomial.natDegree_pow]
    have hP1_ne : P₁ ≠ 0 := by
      intro h0
      have hq_aev : Polynomial.aeval L q = 0 := by
        calc Polynomial.aeval L q = (P₁ + P₂) * Polynomial.aeval L q := by rw [hsum1, one_mul]
          _ = P₁ * Polynomial.aeval L q + P₂ * Polynomial.aeval L q := add_mul P₁ P₂ _
          _ = P₂ * Polynomial.aeval L q := by rw [h0, zero_mul, zero_add]
          _ = Polynomial.aeval L ((a * p₁) * q) := (map_mul (Polynomial.aeval L) (a * p₁) q).symm
          _ = Polynomial.aeval L (a * mp) := by rw [hmp_eq, mul_assoc]
          _ = 0 := by rw [map_mul, haev_mp, mul_zero]
      have hdeg := minpoly.degree_le_of_ne_zero k L hq_ne hq_aev
      change mp.degree ≤ q.degree at hdeg
      rw [Polynomial.degree_eq_natDegree hmp_ne, Polynomial.degree_eq_natDegree hq_ne] at hdeg
      have hdeg_le : mp.natDegree ≤ q.natDegree := WithBot.coe_le_coe.mp hdeg
      omega
    have hP2_ne : P₂ ≠ 0 := by
      intro h0
      have hp₁_aev : Polynomial.aeval L p₁ = 0 := by
        calc Polynomial.aeval L p₁ = (P₁ + P₂) * Polynomial.aeval L p₁ := by rw [hsum1, one_mul]
          _ = P₁ * Polynomial.aeval L p₁ + P₂ * Polynomial.aeval L p₁ := add_mul P₁ P₂ _
          _ = P₁ * Polynomial.aeval L p₁ := by rw [h0, zero_mul, add_zero]
          _ = Polynomial.aeval L ((b * q) * p₁) := (map_mul (Polynomial.aeval L) (b * q) p₁).symm
          _ = Polynomial.aeval L (b * mp) := by
                rw [hmp_eq, show (b * q) * p₁ = b * (p₁ * q) by ring]
          _ = 0 := by rw [map_mul, haev_mp, mul_zero]
      have hdeg := minpoly.degree_le_of_ne_zero k L hp₁_ne hp₁_aev
      change mp.degree ≤ p₁.degree at hdeg
      rw [Polynomial.degree_eq_natDegree hmp_ne, Polynomial.degree_eq_natDegree hp₁_ne] at hdeg
      have hdeg_le : mp.natDegree ≤ p₁.natDegree := WithBot.coe_le_coe.mp hdeg
      omega
    set E₁ := LinearMap.range P₁
    set E₂ := LinearMap.range P₂
    have hcompl : IsCompl E₁ E₂ := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff_inf_le]
        rintro x ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
        have hx1 : P₁ x = x := by
          rw [← hy₁]; exact LinearMap.congr_fun hP11 y₁
        have hx0 : P₁ x = 0 := by
          rw [← hy₂]; exact LinearMap.congr_fun hP12 y₂
        rw [Submodule.mem_bot, ← hx1, hx0]
      · rw [codisjoint_iff_le_sup]
        intro x _
        have hx : P₁ x + P₂ x = x := LinearMap.congr_fun hsum1 x
        rw [← hx]
        exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have hω1_ne : αU.compLinearMap P₁ ≠ 0 := by
      intro h0
      have hex : ∃ u : U, P₁ u ≠ 0 := by
        by_contra hall; push Not at hall; exact hP1_ne (LinearMap.ext hall)
      obtain ⟨u, hu⟩ := hex
      have hcur_ne : AlternatingMap.curryLeft αU (P₁ u) ≠ 0 := by
        intro hc0
        have hm1 : P₁ u ∈ contractionKer αU := (mem_contractionKer_iff_curryLeft αU _).mpr hc0
        rw [heffU, Submodule.mem_bot] at hm1
        exact hu hm1
      have hex_w : ∃ w : Fin (m + 1) → U, αU (Fin.cons (P₁ u) w) ≠ 0 := by
        by_contra hall; push Not at hall; exact hcur_ne (AlternatingMap.ext hall)
      obtain ⟨w, hw⟩ := hex_w
      let v : Fin (m + 2) → U := Fin.cons u w
      have hupd : Function.update v 0 (P₁ (v 0)) = Fin.cons (P₁ u) w := by
        ext j; refine Fin.cases (by simp [v]) (fun i => by simp [v]) j
      have hid := commutesInSlots_idempotent_apply hP1_comm hP11 v
      rw [hupd] at hid
      have hval0 : (αU.compLinearMap P₁) v = 0 := by rw [h0]; rfl
      exact hw (hid.trans hval0)
    have hω2_ne : αU.compLinearMap P₂ ≠ 0 := by
      intro h0
      have hex : ∃ u : U, P₂ u ≠ 0 := by
        by_contra hall; push Not at hall; exact hP2_ne (LinearMap.ext hall)
      obtain ⟨u, hu⟩ := hex
      have hcur_ne : AlternatingMap.curryLeft αU (P₂ u) ≠ 0 := by
        intro hc0
        have hm1 : P₂ u ∈ contractionKer αU := (mem_contractionKer_iff_curryLeft αU _).mpr hc0
        rw [heffU, Submodule.mem_bot] at hm1
        exact hu hm1
      have hex_w : ∃ w : Fin (m + 1) → U, αU (Fin.cons (P₂ u) w) ≠ 0 := by
        by_contra hall; push Not at hall; exact hcur_ne (AlternatingMap.ext hall)
      obtain ⟨w, hw⟩ := hex_w
      let v : Fin (m + 2) → U := Fin.cons u w
      have hupd : Function.update v 0 (P₂ (v 0)) = Fin.cons (P₂ u) w := by
        ext j; refine Fin.cases (by simp [v]) (fun i => by simp [v]) j
      have hid := commutesInSlots_idempotent_apply hP2_comm hP22 v
      rw [hupd] at hid
      have hval0 : (αU.compLinearMap P₂) v = 0 := by rw [h0]; rfl
      exact hw (hid.trans hval0)
    let α₁ : E₁ [⋀^Fin (m + 2)]→ₗ[k] k := αU.compLinearMap E₁.subtype
    let α₂ : E₂ [⋀^Fin (m + 2)]→ₗ[k] k := αU.compLinearMap E₂.subtype
    have hα₁_ne : α₁ ≠ 0 := by
      intro h0
      apply hω1_ne
      have hfac : αU.compLinearMap P₁ = α₁.compLinearMap P₁.rangeRestrict := by ext v; rfl
      rw [hfac, h0]; ext v; rfl
    have hα₂_ne : α₂ ≠ 0 := by
      intro h0
      apply hω2_ne
      have hfac : αU.compLinearMap P₂ = α₂.compLinearMap P₂.rangeRestrict := by ext v; rfl
      rw [hfac, h0]; ext v; rfl
    have hdimE₁ : m + 2 ≤ Module.finrank k E₁ := by
      by_contra hlt; exact hα₁_ne (alternating_eq_zero_of_finrank_lt (by omega) α₁)
    have hdimE₂ : m + 2 ≤ Module.finrank k E₂ := by
      by_contra hlt; exact hα₂_ne (alternating_eq_zero_of_finrank_lt (by omega) α₂)
    have hLP₁ : ∀ x : U, P₁ (L x) = L (P₁ x) := by
      intro x
      have hcomm_op : P₁ * L = L * P₁ := by
        calc P₁ * L = Polynomial.aeval L (b * q) * Polynomial.aeval L Polynomial.X := by
              rw [Polynomial.aeval_X]
          _ = Polynomial.aeval L ((b * q) * Polynomial.X) := (map_mul _ _ _).symm
          _ = Polynomial.aeval L (Polynomial.X * (b * q)) := by rw [mul_comm]
          _ = Polynomial.aeval L Polynomial.X * Polynomial.aeval L (b * q) := map_mul _ _ _
          _ = L * P₁ := by rw [Polynomial.aeval_X]
      exact LinearMap.congr_fun hcomm_op x
    have hLP₂ : ∀ x : U, P₂ (L x) = L (P₂ x) := by
      intro x
      have hcomm_op : P₂ * L = L * P₂ := by
        calc P₂ * L = Polynomial.aeval L (a * p₁) * Polynomial.aeval L Polynomial.X := by
              rw [Polynomial.aeval_X]
          _ = Polynomial.aeval L ((a * p₁) * Polynomial.X) := (map_mul _ _ _).symm
          _ = Polynomial.aeval L (Polynomial.X * (a * p₁)) := by rw [mul_comm]
          _ = Polynomial.aeval L Polynomial.X * Polynomial.aeval L (a * p₁) := map_mul _ _ _
          _ = L * P₂ := by rw [Polynomial.aeval_X]
      exact LinearMap.congr_fun hcomm_op x
    -- Prove L (P₁ x) = μ₁ • P₁ x via no_nilpotent_commute on (E₁, α₁)
    have hα_split : ∀ v : Fin (m + 2) → U,
        αU v = (αU.compLinearMap P₁) v + (αU.compLinearMap P₂) v := by
      intro v
      have hv0 : v = Function.update v 0 (P₁ (v 0) + P₂ (v 0)) := by
        ext j; by_cases hj : j = 0
        · subst hj; simp; exact (LinearMap.congr_fun hsum1 (v 0)).symm
        · simp [Function.update_of_ne hj]
      conv_lhs => rw [hv0]
      rw [αU.map_update_add,
          commutesInSlots_idempotent_apply hP1_comm hP11 v,
          commutesInSlots_idempotent_apply hP2_comm hP22 v]
      rfl
    have heff₁ : IsEffective α₁ := by
      rw [IsEffective, eq_bot_iff]
      rintro ⟨u, y, rfl⟩ hu
      rw [Submodule.mem_bot]
      apply Subtype.ext
      change P₁ y = 0
      have hmemU : P₁ y ∈ contractionKer αU := by
        rw [mem_contractionKer_iff_curryLeft]
        ext w
        change αU (Fin.cons (P₁ y) w) = 0
        rw [hα_split]
        have h1 : (αU.compLinearMap P₁) (Fin.cons (P₁ y) w) = 0 := by
          have hP1y : P₁ (P₁ y) = P₁ y := LinearMap.congr_fun hP11 y
          have hcur0 := (mem_contractionKer_iff_curryLeft α₁ ⟨P₁ y, ⟨y, rfl⟩⟩).mp hu
          have hval := congrFun (congrArg DFunLike.coe hcur0) (P₁.rangeRestrict ∘ w)
          have hcomp : E₁.subtype ∘ Fin.cons ⟨P₁ y, ⟨y, rfl⟩⟩ (P₁.rangeRestrict ∘ w) =
              P₁ ∘ Fin.cons (P₁ y) w := by
            funext j; refine Fin.cases hP1y.symm (fun _ => rfl) j
          change αU (E₁.subtype ∘ Fin.cons ⟨P₁ y, ⟨y, rfl⟩⟩ (P₁.rangeRestrict ∘ w)) = 0 at hval
          rw [hcomp] at hval
          exact hval
        have h2 : (αU.compLinearMap P₂) (Fin.cons (P₁ y) w) = 0 := by
          have hP21y : P₂ (P₁ y) = 0 := LinearMap.congr_fun hP21 y
          exact αU.map_coord_zero (0 : Fin (m + 2)) (by simp [hP21y])
        rw [h1, h2, add_zero]
      rwa [heffU, Submodule.mem_bot] at hmemU
    have hnoiso₁ : ¬ ∃ Y₁ : Submodule k E₁, IsIsotropic α₁ Y₁ ∧ Module.finrank k Y₁ = 3 := by
      rintro ⟨Y₁, hiso₁, hdim₁⟩
      let Y := Y₁.map E₁.subtype
      have hisoY : IsIsotropic αU Y := by
        rw [isIsotropic_iff_curryLeft₂]
        rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
        ext w
        change αU (Fin.cons u₁.1 (Fin.cons u₂.1 w)) = 0
        rw [hα_split]
        have h1 : (αU.compLinearMap P₁) (Fin.cons u₁.1 (Fin.cons u₂.1 w)) = 0 := by
          rcases u₁ with ⟨_, y₁, rfl⟩
          rcases u₂ with ⟨_, y₂, rfl⟩
          have hp11 : P₁ (P₁ y₁) = P₁ y₁ := LinearMap.congr_fun hP11 y₁
          have hp12 : P₁ (P₁ y₂) = P₁ y₂ := LinearMap.congr_fun hP11 y₂
          have hcur := (isIsotropic_iff_curryLeft₂ α₁ Y₁).mp hiso₁ _ hu₁ _ hu₂
          have hval := congrFun (congrArg DFunLike.coe hcur) (P₁.rangeRestrict ∘ w)
          have hcomp : E₁.subtype ∘ Fin.cons ⟨P₁ y₁, ⟨y₁, rfl⟩⟩
              (Fin.cons ⟨P₁ y₂, ⟨y₂, rfl⟩⟩ (P₁.rangeRestrict ∘ w)) =
              P₁ ∘ Fin.cons (P₁ y₁) (Fin.cons (P₁ y₂) w) := by
            funext j; refine Fin.cases hp11.symm (fun i => Fin.cases hp12.symm (fun _ => rfl) i) j
          change αU (E₁.subtype ∘ Fin.cons ⟨P₁ y₁, ⟨y₁, rfl⟩⟩
              (Fin.cons ⟨P₁ y₂, ⟨y₂, rfl⟩⟩ (P₁.rangeRestrict ∘ w))) = 0 at hval
          rw [hcomp] at hval
          exact hval
        have h2 : (αU.compLinearMap P₂) (Fin.cons u₁.1 (Fin.cons u₂.1 w)) = 0 := by
          rcases u₁ with ⟨_, y₁, rfl⟩
          have hp21 : P₂ (P₁ y₁) = 0 := LinearMap.congr_fun hP21 y₁
          exact αU.map_coord_zero (0 : Fin (m + 2)) (by simp [hp21])
        rw [h1, h2, add_zero]
      have hdimY : Module.finrank k Y = 3 := by
        let i1 : Y₁ →ₗ[k] Y :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj1 : Function.Injective i1 := fun a b h =>
          Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
        have hsurj1 : Function.Surjective i1 := by
          rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        rw [← hdim₁]
        exact le_antisymm
          (LinearMap.finrank_le_finrank_of_surjective hsurj1)
          (LinearMap.finrank_le_finrank_of_injective (f := i1) hinj1)
      exact hnoisoU ⟨Y, hisoY, hdimY⟩
    let L₁ : Module.End k E₁ :=
      { toFun := fun u => ⟨L u.1, by
          rcases u with ⟨_, y, rfl⟩
          exact ⟨L y, hLP₁ y⟩⟩
        map_add' := fun a b => Subtype.ext (map_add L a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul L c a.1) }
    have hL₁_comm : CommutesInSlots α₁ L₁ := by
      intro i v
      have hupd : ∀ j : Fin (m + 2),
          E₁.subtype ∘ Function.update v j (L₁ (v j)) =
            Function.update (E₁.subtype ∘ v) j (L ((E₁.subtype ∘ v) j)) := by
        intro j; ext r
        by_cases hr : r = j
        · subst hr; simp [L₁]
        · simp [Function.update_of_ne hr]
      change αU (E₁.subtype ∘ Function.update v 0 (L₁ (v 0))) =
        αU (E₁.subtype ∘ Function.update v i (L₁ (v i)))
      rw [hupd 0, hupd i]
      exact hL i (E₁.subtype ∘ v)
    let S₁ : Module.End k E₁ := L₁ - μ₁ • (1 : Module.End k E₁)
    have hS₁_comm : CommutesInSlots α₁ S₁ := by
      have haev : Polynomial.aeval L₁ (Polynomial.X - Polynomial.C μ₁) = S₁ := by
        simp [S₁, Algebra.algebraMap_eq_smul_one]
      rw [← haev]
      exact commutesInSlots_aeval (by omega) hL₁_comm _
    have hS₁_pow_val : ∀ (n : ℕ) (u : E₁),
        ((S₁ ^ n) u).1 = (((L - μ₁ • (1 : Module.End k U)) ^ n) u.1) := by
      intro n
      induction n with
      | zero => intro u; rfl
      | succ n ih =>
        intro u
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change L (((S₁ ^ n) u).1) - μ₁ • (((S₁ ^ n) u).1) = _
        rw [ih u]
        rfl
    have hS₁_d : S₁ ^ d₁ = 0 := by
      ext ⟨_, y, rfl⟩
      change ((S₁ ^ d₁) ⟨P₁ y, ⟨y, rfl⟩⟩).1 = 0
      rw [hS₁_pow_val]
      have haev_p₁ : ((L - μ₁ • (1 : Module.End k U)) ^ d₁) = Polynomial.aeval L p₁ := by
        simp [p₁, Algebra.algebraMap_eq_smul_one]
      rw [haev_p₁]
      change (Polynomial.aeval L p₁ * Polynomial.aeval L (b * q)) y = 0
      rw [← map_mul, show p₁ * (b * q) = b * (p₁ * q) by ring, ← hmp_eq,
          map_mul, haev_mp, mul_zero, LinearMap.zero_apply]
    have hS₁_zero : S₁ = 0 := no_nilpotent_commute hm α₁ heff₁ hnoiso₁ d₁ S₁ hS₁_comm hS₁_d
    have hL₁_eq : L₁ = μ₁ • (1 : Module.End k E₁) := sub_eq_zero.mp hS₁_zero
    have hLP₁_eigen : ∀ x : U, L (P₁ x) = μ₁ • P₁ x := by
      intro x
      have h1 := LinearMap.congr_fun hL₁_eq ⟨P₁ x, ⟨x, rfl⟩⟩
      exact congrArg (fun z => z.1) h1
    exact ⟨P₁, P₂, μ₁, hsum1, hP12, hP21, hP11, hP22, hP1_comm, hP2_comm, hcompl,
      hω1_ne, hω2_ne, hdimE₁, hdimE₂, hLP₁_eigen, hLP₁, hLP₂⟩

private theorem decompose_two_eigenvalues [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {D' : Type*} [AddCommGroup D'] [Module k D'] [Module.Finite k D']
    {m : ℕ} (hm : 3 ≤ m)
    (α β : D' [⋀^Fin (m + 2)]→ₗ[k] k) (hα : α ≠ 0) (heff : IsEffective α)
    (hsmall : Module.finrank k (SingleFormAlgebra α) < 2 ^ (m + 3))
    (hnoiso : ¬ ∃ Y : Submodule k D', IsIsotropic α Y ∧ Module.finrank k Y = 3)
    (T : Module.End k D') (hT_nonscalar : ∀ c : k, T ≠ c • (1 : Module.End k D'))
    (hβT : ∀ u : D', AlternatingMap.curryLeft β u = AlternatingMap.curryLeft α (T u)) :
    ∃ (ω₁' ω₂' : D' [⋀^Fin (m + 2)]→ₗ[k] k) (μ₁ μ₂ : k),
      IsVolumeForm ω₁' ∧ IsVolumeForm ω₂' ∧
      contractionKer ω₁' ⊓ contractionKer ω₂' = ⊥ ∧
      α = ω₁' + ω₂' ∧ β = μ₁ • ω₁' + μ₂ • ω₂' ∧ μ₁ ≠ μ₂ := by
  have hT_comm : CommutesInSlots α T := commutesInSlots_of_curryLeft α β T hβT
  have hD'_le : Module.finrank k D' ≤ 2 * (m + 2) :=
    finrank_effective_le_two_mul h2 α hα heff hsmall
  rcases coprime_split_commute hm α hα heff hnoiso T hT_comm with ⟨c, hc⟩ |
    ⟨P₁, P₂, μ₁, hsum1, hP12, hP21, hP11, hP22, hP1_comm, hP2_comm, hcompl,
     hω1_ne, hω2_ne, hdimE₁_ge, hdimE₂_ge, hLP₁_eigen, _, hLP₂⟩
  · exact absurd hc (hT_nonscalar c)
  · let E₁ := LinearMap.range P₁
    let E₂ := LinearMap.range P₂
    have hsum_dim := Submodule.finrank_add_eq_of_isCompl hcompl
    change Module.finrank k E₁ + Module.finrank k E₂ = Module.finrank k D' at hsum_dim
    change m + 2 ≤ Module.finrank k E₁ at hdimE₁_ge
    change m + 2 ≤ Module.finrank k E₂ at hdimE₂_ge
    have hdimE₁ : Module.finrank k E₁ = m + 2 := by omega
    have hdimE₂ : Module.finrank k E₂ = m + 2 := by omega
    let ω₁' : D' [⋀^Fin (m + 2)]→ₗ[k] k := α.compLinearMap P₁
    let ω₂' : D' [⋀^Fin (m + 2)]→ₗ[k] k := α.compLinearMap P₂
    change ω₁' ≠ 0 at hω1_ne
    change ω₂' ≠ 0 at hω2_ne
    have hα_eq : α = ω₁' + ω₂' := by
      ext v
      have hv0 : v = Function.update v 0 (P₁ (v 0) + P₂ (v 0)) := by
        ext j; by_cases hj : j = 0
        · subst hj; simp; exact (LinearMap.congr_fun hsum1 (v 0)).symm
        · simp [Function.update_of_ne hj]
      conv_lhs => rw [hv0]
      rw [α.map_update_add,
          commutesInSlots_idempotent_apply hP1_comm hP11 v,
          commutesInSlots_idempotent_apply hP2_comm hP22 v]
      rfl
    have hkerP₁_le : LinearMap.ker P₁ ≤ contractionKer ω₁' := by
      intro u hu
      rw [mem_contractionKer_iff_curryLeft]
      ext w
      exact α.map_coord_zero (0 : Fin (m + 2)) (by simp [LinearMap.mem_ker.mp hu])
    have hkerP₂_le : LinearMap.ker P₂ ≤ contractionKer ω₂' := by
      intro u hu
      rw [mem_contractionKer_iff_curryLeft]
      ext w
      exact α.map_coord_zero (0 : Fin (m + 2)) (by simp [LinearMap.mem_ker.mp hu])
    have hvol₁ : IsVolumeForm ω₁' := by
      rw [isVolumeForm_iff_finrank_effective_eq (by omega : 1 ≤ m + 2) ω₁' hω1_ne]
      have hge : m + 2 ≤ Module.finrank k (D' ⧸ contractionKer ω₁') := by
        by_contra hlt
        exact hω1_ne (alternating_eq_zero_of_finrank_quotient_lt (K := contractionKer ω₁')
          (le_refl _) (by omega))
      have hquotP₁ : Module.finrank k (D' ⧸ LinearMap.ker P₁) = m + 2 :=
        P₁.quotKerEquivRange.finrank_eq.trans hdimE₁
      have hle : Module.finrank k (D' ⧸ contractionKer ω₁') ≤
          Module.finrank k (D' ⧸ LinearMap.ker P₁) := by
        have h1 := Submodule.finrank_quotient_add_finrank (contractionKer ω₁')
        have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker P₁)
        have h3 := Submodule.finrank_mono hkerP₁_le
        omega
      omega
    have hvol₂ : IsVolumeForm ω₂' := by
      rw [isVolumeForm_iff_finrank_effective_eq (by omega : 1 ≤ m + 2) ω₂' hω2_ne]
      have hge : m + 2 ≤ Module.finrank k (D' ⧸ contractionKer ω₂') := by
        by_contra hlt
        exact hω2_ne (alternating_eq_zero_of_finrank_quotient_lt (K := contractionKer ω₂')
          (le_refl _) (by omega))
      have hquotP₂ : Module.finrank k (D' ⧸ LinearMap.ker P₂) = m + 2 :=
        P₂.quotKerEquivRange.finrank_eq.trans hdimE₂
      have hle : Module.finrank k (D' ⧸ contractionKer ω₂') ≤
          Module.finrank k (D' ⧸ LinearMap.ker P₂) := by
        have h1 := Submodule.finrank_quotient_add_finrank (contractionKer ω₂')
        have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker P₂)
        have h3 := Submodule.finrank_mono hkerP₂_le
        omega
      omega
    have hker_disj : contractionKer ω₁' ⊓ contractionKer ω₂' = ⊥ := by
      rw [eq_bot_iff]
      intro u ⟨hu1, hu2⟩
      have hu : u ∈ contractionKer α := by
        rw [hα_eq, mem_contractionKer_iff_curryLeft]
        have hc1 : AlternatingMap.curryLeft ω₁' u = 0 :=
          (mem_contractionKer_iff_curryLeft ω₁' u).mp hu1
        have hc2 : AlternatingMap.curryLeft ω₂' u = 0 :=
          (mem_contractionKer_iff_curryLeft ω₂' u).mp hu2
        ext w; change (ω₁'.curryLeft u) w + (ω₂'.curryLeft u) w = 0
        rw [hc1, hc2]; simp
      rwa [heff] at hu
    -- Apply coprime_split_commute on (E₂, α₂, T₂) to show T is scalar μ₂ on E₂
    let α₂ : E₂ [⋀^Fin (m + 2)]→ₗ[k] k := α.compLinearMap E₂.subtype
    have hα₂_ne : α₂ ≠ 0 := by
      intro h0
      apply hω2_ne
      have hfac : ω₂' = α₂.compLinearMap P₂.rangeRestrict := by ext v; rfl
      rw [hfac, h0]; ext v; rfl
    have heff₂ : IsEffective α₂ := by
      rw [IsEffective]
      by_contra hne_bot
      have hpos : 1 ≤ Module.finrank k (contractionKer α₂) := by
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have : Nontrivial (contractionKer α₂) :=
          ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg (fun z => z.1) h)⟩⟩
        exact Module.finrank_pos
      have hsum_k := Submodule.finrank_quotient_add_finrank (contractionKer α₂)
      exact hα₂_ne (alternating_eq_zero_of_finrank_quotient_lt (le_refl _) (by omega))
    have hnoiso₂ : ¬ ∃ Y₂ : Submodule k E₂, IsIsotropic α₂ Y₂ ∧ Module.finrank k Y₂ = 3 := by
      rintro ⟨Y₂, hiso₂, hdim₂⟩
      let Y := Y₂.map E₂.subtype
      have hisoY : IsIsotropic α Y := by
        rw [isIsotropic_iff_curryLeft₂]
        rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
        ext w
        change α (Fin.cons u₁.1 (Fin.cons u₂.1 w)) = 0
        rw [hα_eq]
        change ω₁' (Fin.cons u₁.1 (Fin.cons u₂.1 w)) + ω₂' (Fin.cons u₁.1 (Fin.cons u₂.1 w)) = 0
        have h1 : ω₁' (Fin.cons u₁.1 (Fin.cons u₂.1 w)) = 0 := by
          rcases u₁ with ⟨_, y₁, rfl⟩
          have hp12 : P₁ (P₂ y₁) = 0 := LinearMap.congr_fun hP12 y₁
          exact α.map_coord_zero (0 : Fin (m + 2)) (by simp [hp12])
        have h2 : ω₂' (Fin.cons u₁.1 (Fin.cons u₂.1 w)) = 0 := by
          rcases u₁ with ⟨_, y₁, rfl⟩
          rcases u₂ with ⟨_, y₂, rfl⟩
          have hp21 : P₂ (P₂ y₁) = P₂ y₁ := LinearMap.congr_fun hP22 y₁
          have hp22 : P₂ (P₂ y₂) = P₂ y₂ := LinearMap.congr_fun hP22 y₂
          have hcur := (isIsotropic_iff_curryLeft₂ α₂ Y₂).mp hiso₂ _ hu₁ _ hu₂
          have hval := congrFun (congrArg DFunLike.coe hcur) (P₂.rangeRestrict ∘ w)
          have hcomp : E₂.subtype ∘ Fin.cons ⟨P₂ y₁, ⟨y₁, rfl⟩⟩
              (Fin.cons ⟨P₂ y₂, ⟨y₂, rfl⟩⟩ (P₂.rangeRestrict ∘ w)) =
              P₂ ∘ Fin.cons (P₂ y₁) (Fin.cons (P₂ y₂) w) := by
            funext j; refine Fin.cases hp21.symm (fun i => Fin.cases hp22.symm (fun _ => rfl) i) j
          change α (E₂.subtype ∘ Fin.cons ⟨P₂ y₁, ⟨y₁, rfl⟩⟩
              (Fin.cons ⟨P₂ y₂, ⟨y₂, rfl⟩⟩ (P₂.rangeRestrict ∘ w))) = 0 at hval
          rw [hcomp] at hval
          exact hval
        rw [h1, h2, add_zero]
      have hdimY : Module.finrank k Y = 3 := by
        let i1 : Y₂ →ₗ[k] Y :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj1 : Function.Injective i1 := fun a b h =>
          Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
        have hsurj1 : Function.Surjective i1 := by
          rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        rw [← hdim₂]
        exact le_antisymm
          (LinearMap.finrank_le_finrank_of_surjective hsurj1)
          (LinearMap.finrank_le_finrank_of_injective (f := i1) hinj1)
      exact hnoiso ⟨Y, hisoY, hdimY⟩
    let T₂ : Module.End k E₂ :=
      { toFun := fun u => ⟨T u.1, by
          rcases u with ⟨_, y, rfl⟩
          exact ⟨T y, hLP₂ y⟩⟩
        map_add' := fun a b => Subtype.ext (map_add T a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul T c a.1) }
    have hT₂_comm : CommutesInSlots α₂ T₂ := by
      intro i v
      have hupd : ∀ j : Fin (m + 2),
          E₂.subtype ∘ Function.update v j (T₂ (v j)) =
            Function.update (E₂.subtype ∘ v) j (T ((E₂.subtype ∘ v) j)) := by
        intro j; ext r
        by_cases hr : r = j
        · subst hr; simp [T₂]
        · simp [Function.update_of_ne hr]
      change α (E₂.subtype ∘ Function.update v 0 (T₂ (v 0))) =
        α (E₂.subtype ∘ Function.update v i (T₂ (v i)))
      rw [hupd 0, hupd i]
      exact hT_comm i (E₂.subtype ∘ v)
    rcases coprime_split_commute hm α₂ hα₂_ne heff₂ hnoiso₂ T₂ hT₂_comm with ⟨μ₂, hT₂_eq⟩ |
      ⟨Q₁, Q₂, _, _, _, _, _, _, _, _, hcomplQ, _, _, hQ₁_ge, hQ₂_ge, _, _, _⟩
    · have hLP₂_eigen : ∀ x : D', T (P₂ x) = μ₂ • P₂ x := by
        intro x
        have h1 := LinearMap.congr_fun hT₂_eq ⟨P₂ x, ⟨x, rfl⟩⟩
        exact congrArg (fun z => z.1) h1
      have hβ_eq : β = μ₁ • ω₁' + μ₂ • ω₂' := by
        ext v
        have hv_cons : v = Fin.cons (v 0) (Matrix.vecTail v) := (Fin.cons_self_tail v).symm
        have h1 : β v = α (Fin.cons (T (v 0)) (Matrix.vecTail v)) := by
          conv_lhs => rw [hv_cons]
          exact congrFun (congrArg DFunLike.coe (hβT (v 0))) (Matrix.vecTail v)
        have hTv0 : T (v 0) = μ₁ • P₁ (v 0) + μ₂ • P₂ (v 0) := by
          have hv0_sum : v 0 = P₁ (v 0) + P₂ (v 0) :=
            (LinearMap.congr_fun hsum1 (v 0)).symm
          conv_lhs => rw [hv0_sum]
          rw [map_add, hLP₁_eigen, hLP₂_eigen]
        have hupd_sum : Fin.cons (T (v 0)) (Matrix.vecTail v) =
            Function.update v 0 (μ₁ • P₁ (v 0) + μ₂ • P₂ (v 0)) := by
          ext j; refine Fin.cases (by simp [hTv0]) (fun i => by simp [Matrix.vecTail]) j
        rw [h1, hupd_sum, α.map_update_add, α.map_update_smul, α.map_update_smul,
            commutesInSlots_idempotent_apply hP1_comm hP11 v,
            commutesInSlots_idempotent_apply hP2_comm hP22 v]
        rfl
      have hμ_ne : μ₁ ≠ μ₂ := by
        intro h_eq
        subst h_eq
        apply hT_nonscalar μ₁
        ext x
        have hx_sum : x = P₁ x + P₂ x := (LinearMap.congr_fun hsum1 x).symm
        conv_lhs => rw [hx_sum]
        rw [map_add, hLP₁_eigen, hLP₂_eigen, ← smul_add, ← hx_sum]
        rfl
      exact ⟨ω₁', ω₂', μ₁, μ₂, hvol₁, hvol₂, hker_disj, hα_eq, hβ_eq, hμ_ne⟩
    · exfalso
      have hsumQ := Submodule.finrank_add_eq_of_isCompl hcomplQ
      omega

/-! ### Step 6: Uniqueness of the two volume summands up to interchange -/

private theorem mem_ker_or_iff_three_le_finrank
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D]
    {m b : ℕ} (hm : 4 ≤ m) (hb : 6 ≤ b) (hdim : Module.finrank k D = (m + 2) + b)
    (τ ζ₁ ζ₂ : D [⋀^Fin (m + 2)]→ₗ[k] k)
    (hvol₁ : IsVolumeForm ζ₁) (hvol₂ : IsVolumeForm ζ₂)
    (hτ_eq : τ = ζ₁ + ζ₂)
    (hker_disj : contractionKer ζ₁ ⊓ contractionKer ζ₂ = ⊥)
    (v : D) :
    (v ∈ contractionKer ζ₁ ∨ v ∈ contractionKer ζ₂) ↔
      3 ≤ Module.finrank k (contractionKer (AlternatingMap.curryLeft τ v)) := by
  let M₁ := contractionKer ζ₁
  let M₂ := contractionKer ζ₂
  have hquot₁ : Module.finrank k (D ⧸ M₁) = m + 2 :=
    (isVolumeForm_iff_finrank_effective_eq (by omega) ζ₁ hvol₁.1).mp hvol₁
  have hquot₂ : Module.finrank k (D ⧸ M₂) = m + 2 :=
    (isVolumeForm_iff_finrank_effective_eq (by omega) ζ₂ hvol₂.1).mp hvol₂
  have hdimM₁ : Module.finrank k M₁ = b := by
    have := Submodule.finrank_quotient_add_finrank M₁; omega
  have hdimM₂ : Module.finrank k M₂ = b := by
    have := Submodule.finrank_quotient_add_finrank M₂; omega
  constructor
  · rintro (hv₁ | hv₂)
    · have hcur₁ : AlternatingMap.curryLeft ζ₁ v = 0 :=
        (mem_contractionKer_iff_curryLeft ζ₁ v).mp hv₁
      have hcurτ : AlternatingMap.curryLeft τ v = AlternatingMap.curryLeft ζ₂ v := by
        rw [hτ_eq]; ext w
        change (ζ₁.curryLeft v) w + (ζ₂.curryLeft v) w = (ζ₂.curryLeft v) w
        rw [hcur₁]; simp
      rw [hcurτ]
      have hle : M₂ ≤ contractionKer (AlternatingMap.curryLeft ζ₂ v) :=
        contractionKer_le_curryLeft ζ₂ v
      have hmono := Submodule.finrank_mono hle
      omega
    · have hcur₂ : AlternatingMap.curryLeft ζ₂ v = 0 :=
        (mem_contractionKer_iff_curryLeft ζ₂ v).mp hv₂
      have hcurτ : AlternatingMap.curryLeft τ v = AlternatingMap.curryLeft ζ₁ v := by
        rw [hτ_eq]; ext w
        change (ζ₁.curryLeft v) w + (ζ₂.curryLeft v) w = (ζ₁.curryLeft v) w
        rw [hcur₂]; simp
      rw [hcurτ]
      have hle : M₁ ≤ contractionKer (AlternatingMap.curryLeft ζ₁ v) :=
        contractionKer_le_curryLeft ζ₁ v
      have hmono := Submodule.finrank_mono hle
      omega
  · intro hge3
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hv₁, hv₂⟩
    have hdim_sup : Module.finrank k (M₁ ⊔ M₂ : Submodule k D) = 2 * b := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq M₁ M₂
      have hbot : (M₁ ⊓ M₂ : Submodule k D) = ⊥ := hker_disj
      rw [hbot, finrank_bot] at h1
      omega
    have hquot_sup_lt : Module.finrank k (D ⧸ (M₁ ⊔ M₂)) < m := by
      have h1 := Submodule.finrank_quotient_add_finrank (M₁ ⊔ M₂)
      have h2 := Submodule.finrank_le (M₁ ⊔ M₂)
      omega
    have hvol_ker_two : ∀ {ζ : D [⋀^Fin (m + 2)]→ₗ[k] k} (hvol : IsVolumeForm ζ)
        (hv : v ∉ contractionKer ζ) {u : D},
        AlternatingMap.curryLeft (AlternatingMap.curryLeft ζ v) u = 0 →
        u ∈ contractionKer ζ ⊔ Submodule.span k ({v} : Set D) := by
      intro ζ hvol hv u hcur0
      rcases hvol with ⟨hζ, φ, rfl⟩
      obtain ⟨hsurj, hker_pi⟩ := wedgeLinearForms_pi_surj_and_ker φ hζ
      let Lφ := LinearMap.pi φ
      have hLv_ne : Lφ v ≠ 0 := by
        intro h0
        apply hv
        rw [← hker_pi]
        exact h0
      by_contra hu_not
      have hLu_not : Lφ u ∉ Submodule.span k ({Lφ v} : Set (Fin (m + 2) → k)) := by
        intro hmem
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        apply hu_not
        have hdiff : u - c • v ∈ contractionKer (wedgeLinearForms φ) := by
          rw [← hker_pi, LinearMap.mem_ker, map_sub, map_smul, hc, sub_self]
        have hu_eq : u = (u - c • v) + c • v := by abel
        rw [hu_eq]
        exact Submodule.add_mem_sup hdiff (Submodule.smul_mem _ c (Submodule.subset_span rfl))
      have hli2 : LinearIndependent k ![Lφ v, Lφ u] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        by_cases hg1 : g 1 = 0
        · rw [hg1, zero_smul, add_zero] at hg
          have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hLv_ne
          intro i; fin_cases i <;> assumption
        · exfalso
          apply hLu_not
          rw [Submodule.mem_span_singleton]
          refine ⟨- (g 1)⁻¹ * g 0, ?_⟩
          have h1 : g 1 • Lφ u = - (g 0 • Lφ v) := eq_neg_of_add_eq_zero_right hg
          have h2 := congrArg ((g 1)⁻¹ • ·) h1
          rw [inv_smul_smul₀ hg1, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
          exact h2.symm
      let S₂ := Submodule.span k (Set.range ![Lφ v, Lφ u])
      have hS₂_dim : Module.finrank k S₂ = 2 := by
        rw [finrank_span_eq_card hli2, Fintype.card_fin]
      obtain ⟨Sc, hSc⟩ := Submodule.exists_isCompl S₂
      have hSc_dim : Module.finrank k Sc = m := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hSc
        rw [Module.finrank_fin_fun] at h1
        omega
      let bS₂ : Module.Basis (Fin 2) k S₂ := Module.Basis.span hli2
      let bSc : Module.Basis (Fin m) k Sc := Module.finBasisOfFinrankEq k Sc hSc_dim
      let bAll : Module.Basis (Fin (m + 2)) k (Fin (m + 2) → k) :=
        (basisOfIsCompl hSc bS₂ bSc).reindex (finCongr (by omega : 2 + m = m + 2))
      choose w hw using fun j : Fin m => hsurj (bSc j).1
      have hLw_eq : Lφ ∘ Fin.cons v (Fin.cons u w) = bAll := by
        funext r
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun t => ?_) i) r
        · simp only [Function.comp_apply, Fin.cons_zero, bAll, Module.Basis.reindex_apply,
            finCongr_symm, finCongr_apply]
          have hc0 : Fin.cast (by omega : m + 2 = 2 + m) 0 = Fin.castAdd m (0 : Fin 2) :=
            Fin.ext rfl
          rw [hc0, basisOfIsCompl_castAdd]
          change Lφ v = (Module.Basis.span hli2 0).1
          rw [Module.Basis.span_apply]; rfl
        · simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero, bAll,
            Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
          have hc1 : Fin.cast (by omega : m + 2 = 2 + m) (Fin.succ 0) =
              Fin.castAdd m (1 : Fin 2) := Fin.ext rfl
          rw [hc1, basisOfIsCompl_castAdd]
          change Lφ u = (Module.Basis.span hli2 1).1
          rw [Module.Basis.span_apply]; rfl
        · simp only [Function.comp_apply, Fin.cons_succ, bAll,
            Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
          have hct : Fin.cast (by omega : m + 2 = 2 + m) t.succ.succ = Fin.natAdd 2 t :=
            Fin.ext (by simp; omega)
          rw [hct, basisOfIsCompl_natAdd]
          exact hw t
      have hdet_ne : (wedgeLinearForms φ) (Fin.cons v (Fin.cons u w)) ≠ 0 := by
        change Matrix.detRowAlternating (Lφ ∘ Fin.cons v (Fin.cons u w)) ≠ 0
        rw [hLw_eq, ← Pi.basisFun_det]
        exact ((Pi.basisFun k (Fin (m + 2))).isUnit_det bAll).ne_zero
      have hdet_zero : (wedgeLinearForms φ) (Fin.cons v (Fin.cons u w)) = 0 :=
        congrFun (congrArg DFunLike.coe hcur0) w
      exact hdet_ne hdet_zero
    let P : Submodule k D :=
      (M₁ ⊔ Submodule.span k ({v} : Set D)) ⊓ (M₂ ⊔ Submodule.span k ({v} : Set D))
    have hker_le_P : contractionKer (AlternatingMap.curryLeft τ v) ≤ P := by
      intro u hu
      have hcurτ : AlternatingMap.curryLeft (AlternatingMap.curryLeft τ v) u = 0 :=
        (mem_contractionKer_iff_curryLeft _ u).mp hu
      let γ : D [⋀^Fin m]→ₗ[k] k := AlternatingMap.curryLeft (AlternatingMap.curryLeft ζ₁ v) u
      have hγ_neg : AlternatingMap.curryLeft (AlternatingMap.curryLeft ζ₂ v) u = - γ := by
        ext w
        have hsum0 : γ w + AlternatingMap.curryLeft (AlternatingMap.curryLeft ζ₂ v) u w = 0 := by
          have hw := congrFun (congrArg DFunLike.coe hcurτ) w
          simpa [hτ_eq, γ] using hw
        exact eq_neg_of_add_eq_zero_right hsum0
      have hM₁_γ : M₁ ≤ contractionKer γ :=
        le_trans (contractionKer_le_curryLeft ζ₁ v) (contractionKer_le_curryLeft _ u)
      have hM₂_γ : M₂ ≤ contractionKer γ := by
        intro z hz y
        have hz2 : z ∈ contractionKer (- γ) := by
          rw [← hγ_neg]
          exact le_trans (contractionKer_le_curryLeft ζ₂ v)
            (contractionKer_le_curryLeft _ u) hz
        have h0 := hz2 y
        have hneg_eval : formEval (- γ) (ExteriorAlgebra.ι k z * y) =
            - formEval γ (ExteriorAlgebra.ι k z * y) := by
          have : - γ = (-1 : k) • γ := by ext x; simp
          rw [this, formEval_smul, neg_one_mul]
        rw [hneg_eval, neg_eq_zero] at h0
        exact h0
      have hγ0 : γ = 0 :=
        alternating_eq_zero_of_finrank_quotient_lt (sup_le hM₁_γ hM₂_γ) hquot_sup_lt
      have hcur₂0 : AlternatingMap.curryLeft (AlternatingMap.curryLeft ζ₂ v) u = 0 := by
        rw [hγ_neg, hγ0, neg_zero]
      exact ⟨hvol_ker_two hvol₁ hv₁ hγ0, hvol_ker_two hvol₂ hv₂ hcur₂0⟩
    have hspan_v_le1 : Module.finrank k (Submodule.span k ({v} : Set D)) ≤ 1 := by
      by_cases hv0 : v = 0
      · subst hv0
        rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
        omega
      · rw [finrank_span_singleton hv0]
    have hP_le2 : Module.finrank k P ≤ 2 := by
      have hsup1_le : Module.finrank k (P ⊔ M₁ : Submodule k D) ≤ Module.finrank k M₁ + 1 := by
        have hle1 : P ⊔ M₁ ≤ M₁ ⊔ Submodule.span k ({v} : Set D) :=
          sup_le inf_le_left le_sup_left
        have h1 := Submodule.finrank_mono hle1
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq M₁ (Submodule.span k ({v} : Set D))
        omega
      have hPM1 := Submodule.finrank_sup_add_finrank_inf_eq P M₁
      let Q : Submodule k D := P ⊓ M₁
      have hQ_le_M2v : Q ≤ M₂ ⊔ Submodule.span k ({v} : Set D) :=
        le_trans inf_le_left inf_le_right
      have hsup2_le : Module.finrank k (Q ⊔ M₂ : Submodule k D) ≤ Module.finrank k M₂ + 1 := by
        have hle2 : Q ⊔ M₂ ≤ M₂ ⊔ Submodule.span k ({v} : Set D) :=
          sup_le hQ_le_M2v le_sup_left
        have h1 := Submodule.finrank_mono hle2
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq M₂ (Submodule.span k ({v} : Set D))
        omega
      have hQM2 := Submodule.finrank_sup_add_finrank_inf_eq Q M₂
      have hQ_inf_M2 : (Q ⊓ M₂ : Submodule k D) = ⊥ := by
        rw [eq_bot_iff]
        exact le_trans (inf_le_inf_right M₂ inf_le_right) hker_disj.le
      rw [hQ_inf_M2, finrank_bot] at hQM2
      change Module.finrank k (P ⊔ M₁ : Submodule k D) + Module.finrank k Q =
        Module.finrank k P + Module.finrank k M₁ at hPM1
      omega
    have hker_le2 := le_trans (Submodule.finrank_mono hker_le_P) hP_le2
    omega

private theorem submodule_le_or_le_of_subset_union {V : Type*} [AddCommGroup V] [Module k V]
    {L K₁ K₂ : Submodule k V} (h : ∀ v ∈ L, v ∈ K₁ ∨ v ∈ K₂) :
    L ≤ K₁ ∨ L ≤ K₂ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  have hex1 : ∃ x ∈ L, x ∉ K₁ := by
    by_contra hall; push Not at hall; exact h1 hall
  have hex2 : ∃ y ∈ L, y ∉ K₂ := by
    by_contra hall; push Not at hall; exact h2 hall
  obtain ⟨x, hxL, hx1⟩ := hex1
  obtain ⟨y, hyL, hy2⟩ := hex2
  have hx2 : x ∈ K₂ := (h x hxL).resolve_left hx1
  have hy1 : y ∈ K₁ := (h y hyL).resolve_right hy2
  rcases h (x + y) (L.add_mem hxL hyL) with hxy1 | hxy2
  · have : x ∈ K₁ := by simpa using K₁.sub_mem hxy1 hy1
    exact hx1 this
  · have : y ∈ K₂ := by simpa using K₂.sub_mem hxy2 hx2
    exact hy2 this

private theorem two_volumes_unique
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D]
    {m b : ℕ} (hm : 4 ≤ m) (hb : 6 ≤ b) (hdim : Module.finrank k D = (m + 2) + b)
    (τ ω₁ ω₂ : D [⋀^Fin (m + 2)]→ₗ[k] k) (heff : IsEffective τ)
    (hvol₁ : IsVolumeForm ω₁) (hvol₂ : IsVolumeForm ω₂)
    (hτ_eq : τ = ω₁ + ω₂)
    (hker_disj : contractionKer ω₁ ⊓ contractionKer ω₂ = ⊥)
    (η₁ η₂ : D [⋀^Fin (m + 2)]→ₗ[k] k)
    (hη₁ : IsVolumeForm η₁) (hη₂ : IsVolumeForm η₂) (hτ_η : τ = η₁ + η₂) :
    (η₁ = ω₁ ∧ η₂ = ω₂) ∨ (η₁ = ω₂ ∧ η₂ = ω₁) := by
  let K₁ := contractionKer ω₁
  let K₂ := contractionKer ω₂
  let L₁ := contractionKer η₁
  let L₂ := contractionKer η₂
  have hL_disj : (L₁ ⊓ L₂ : Submodule k D) = ⊥ := by
    rw [eq_bot_iff]
    intro u ⟨hu1, hu2⟩
    have huτ : u ∈ contractionKer τ := by
      rw [hτ_η, mem_contractionKer_iff_curryLeft]
      have hc1 := (mem_contractionKer_iff_curryLeft η₁ u).mp hu1
      have hc2 := (mem_contractionKer_iff_curryLeft η₂ u).mp hu2
      ext w; change (η₁.curryLeft u) w + (η₂.curryLeft u) w = 0
      rw [hc1, hc2]; simp
    rwa [heff] at huτ
  have hdimK₁ : Module.finrank k K₁ = b := by
    have hq : Module.finrank k (D ⧸ K₁) = m + 2 :=
      (isVolumeForm_iff_finrank_effective_eq (by omega) ω₁ hvol₁.1).mp hvol₁
    have := Submodule.finrank_quotient_add_finrank K₁; omega
  have hdimK₂ : Module.finrank k K₂ = b := by
    have hq : Module.finrank k (D ⧸ K₂) = m + 2 :=
      (isVolumeForm_iff_finrank_effective_eq (by omega) ω₂ hvol₂.1).mp hvol₂
    have := Submodule.finrank_quotient_add_finrank K₂; omega
  have hdimL₁ : Module.finrank k L₁ = b := by
    have hq : Module.finrank k (D ⧸ L₁) = m + 2 :=
      (isVolumeForm_iff_finrank_effective_eq (by omega) η₁ hη₁.1).mp hη₁
    have := Submodule.finrank_quotient_add_finrank L₁; omega
  have hdimL₂ : Module.finrank k L₂ = b := by
    have hq : Module.finrank k (D ⧸ L₂) = m + 2 :=
      (isVolumeForm_iff_finrank_effective_eq (by omega) η₂ hη₂.1).mp hη₂
    have := Submodule.finrank_quotient_add_finrank L₂; omega
  have hiff : ∀ v : D, (v ∈ L₁ ∨ v ∈ L₂) ↔ (v ∈ K₁ ∨ v ∈ K₂) := fun v =>
    (mem_ker_or_iff_three_le_finrank hm hb hdim τ η₁ η₂ hη₁ hη₂ hτ_η hL_disj v).trans
      (mem_ker_or_iff_three_le_finrank hm hb hdim τ ω₁ ω₂ hvol₁ hvol₂ hτ_eq hker_disj v).symm
  have hL₁_eq : L₁ = K₁ ∨ L₁ = K₂ := by
    rcases submodule_le_or_le_of_subset_union (fun v hv => (hiff v).mp (Or.inl hv)) with h1 | h2
    · exact Or.inl (Submodule.eq_of_le_of_finrank_eq h1 (by omega))
    · exact Or.inr (Submodule.eq_of_le_of_finrank_eq h2 (by omega))
  have hL₂_eq : L₂ = K₁ ∨ L₂ = K₂ := by
    rcases submodule_le_or_le_of_subset_union (fun v hv => (hiff v).mp (Or.inr hv)) with h1 | h2
    · exact Or.inl (Submodule.eq_of_le_of_finrank_eq h1 (by omega))
    · exact Or.inr (Submodule.eq_of_le_of_finrank_eq h2 (by omega))
  have hK₁_ne_bot : K₁ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdimK₁; omega
  have hK₂_ne_bot : K₂ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdimK₂; omega
  have hquot_K12_lt : Module.finrank k (D ⧸ (K₁ ⊔ K₂)) < m + 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
    have hbot : (K₁ ⊓ K₂ : Submodule k D) = ⊥ := hker_disj
    rw [hbot, finrank_bot] at h1
    have h2 := Submodule.finrank_quotient_add_finrank (K₁ ⊔ K₂)
    have h3 := Submodule.finrank_le (K₁ ⊔ K₂)
    omega
  have hker_sub : ∀ {α₁ α₂ : D [⋀^Fin (m + 2)]→ₗ[k] k},
      contractionKer α₁ ⊓ contractionKer α₂ ≤ contractionKer (α₁ - α₂) := by
    intro α₁ α₂ u ⟨hu1, hu2⟩
    rw [mem_contractionKer_iff_curryLeft]
    have hc1 := (mem_contractionKer_iff_curryLeft α₁ u).mp hu1
    have hc2 := (mem_contractionKer_iff_curryLeft α₂ u).mp hu2
    ext w; change (α₁.curryLeft u) w - (α₂.curryLeft u) w = 0
    rw [hc1, hc2]; simp
  rcases hL₁_eq with h11 | h12 <;> rcases hL₂_eq with h21 | h22
  · exfalso
    have hbot : K₁ = ⊥ := by
      calc K₁ = K₁ ⊓ K₁ := (inf_idem (a := K₁)).symm
        _ = L₁ ⊓ L₂ := by rw [h11, h21]
        _ = ⊥ := hL_disj
    exact hK₁_ne_bot hbot
  · left
    let δ := η₁ - ω₁
    have hδ2 : δ = ω₂ - η₂ := by
      ext v
      have hsum : ω₁ v + ω₂ v = η₁ v + η₂ v :=
        congrFun (congrArg DFunLike.coe (hτ_eq.symm.trans hτ_η)) v
      change η₁ v - ω₁ v = ω₂ v - η₂ v
      have hη1 : η₁ v = ω₁ v + ω₂ v - η₂ v := eq_sub_of_add_eq hsum.symm
      rw [hη1]; ring
    have hK₁_δ : K₁ ≤ contractionKer δ := by
      have : K₁ ≤ L₁ ⊓ K₁ := le_inf (by rw [h11]) (le_refl K₁)
      exact le_trans this hker_sub
    have hK₂_δ : K₂ ≤ contractionKer δ := by
      rw [hδ2]
      have : K₂ ≤ K₂ ⊓ L₂ := le_inf (le_refl K₂) (by rw [h22])
      exact le_trans this hker_sub
    have hδ0 : δ = 0 :=
      alternating_eq_zero_of_finrank_quotient_lt (sup_le hK₁_δ hK₂_δ) hquot_K12_lt
    refine ⟨sub_eq_zero.mp hδ0, ?_⟩
    exact (sub_eq_zero.mp (hδ2.symm.trans hδ0)).symm
  · right
    let δ := η₁ - ω₂
    have hδ2 : δ = ω₁ - η₂ := by
      ext v
      have hsum : ω₁ v + ω₂ v = η₁ v + η₂ v :=
        congrFun (congrArg DFunLike.coe (hτ_eq.symm.trans hτ_η)) v
      change η₁ v - ω₂ v = ω₁ v - η₂ v
      have hη1 : η₁ v = ω₁ v + ω₂ v - η₂ v := eq_sub_of_add_eq hsum.symm
      rw [hη1]; ring
    have hK₂_δ : K₂ ≤ contractionKer δ := by
      have : K₂ ≤ L₁ ⊓ K₂ := le_inf (by rw [h12]) (le_refl K₂)
      exact le_trans this hker_sub
    have hK₁_δ : K₁ ≤ contractionKer δ := by
      rw [hδ2]
      have : K₁ ≤ K₁ ⊓ L₂ := le_inf (le_refl K₁) (by rw [h21])
      exact le_trans this hker_sub
    have hδ0 : δ = 0 :=
      alternating_eq_zero_of_finrank_quotient_lt (sup_le hK₁_δ hK₂_δ) hquot_K12_lt
    refine ⟨sub_eq_zero.mp hδ0, ?_⟩
    exact (sub_eq_zero.mp (hδ2.symm.trans hδ0)).symm
  · exfalso
    have hbot : K₂ = ⊥ := by
      calc K₂ = K₂ ⊓ K₂ := (inf_idem (a := K₂)).symm
        _ = L₁ ⊓ L₂ := by rw [h12, h22]
        _ = ⊥ := hL_disj
    exact hK₂_ne_bot hbot

/-! ### Step 5: Lifting the two-volume decomposition from `D ⧸ Z` to `D` -/

private theorem formEval_add {V : Type*} [AddCommGroup V] [Module k V]
    {s : ℕ} (η₁ η₂ : V [⋀^Fin s]→ₗ[k] k) (z : ExteriorAlgebra k V) :
    formEval (η₁ + η₂) z = formEval η₁ z + formEval η₂ z := by
  have h : (fun i : ℕ => if hi : i = s then hi ▸ (η₁ + η₂) else 0) =
      (fun i : ℕ => if hi : i = s then hi ▸ η₁ else 0) +
      (fun i : ℕ => if hi : i = s then hi ▸ η₂ else 0) := by
    ext i v
    by_cases hi : i = s
    · subst hi; simp
    · simp [hi]
  dsimp only [formEval]
  rw [h, map_add]
  rfl

private theorem formEval_exteriorBasis_mul_right_eq_zero_of_mem_contractionKer
    {V : Type*} [AddCommGroup V] [Module k V] {n s : ℕ}
    (e : Module.Basis (Fin n) k V) (τ : V [⋀^Fin s]→ₗ[k] k)
    (I : Finset (Fin n)) {J : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ J) (hker : e j ∈ contractionKer τ) :
    formEval τ (e.ExteriorAlgebra I * e.ExteriorAlgebra J) = 0 := by
  by_cases hdisj : Disjoint I J
  · let pI : Set.powersetCard (Fin n) I.card := Set.powersetCard.ofCard rfl
    let pJ : Set.powersetCard (Fin n) J.card := Set.powersetCard.ofCard rfl
    have hmul := ExteriorAlgebra.basis_mul_of_disjoint e pI pJ hdisj
    change e.ExteriorAlgebra I * e.ExteriorAlgebra J = _ at hmul
    have hval : (Set.powersetCard.disjUnion (s := pI) (t := pJ) hdisj).val = I ∪ J := by
      simp [Set.powersetCard.disjUnion, pI, pJ]
    rw [hmul, hval, Units.smul_def, map_zsmul]
    have h0 := formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e τ
      (Finset.mem_union_right I hj) hker 1
    rw [mul_one] at h0
    rw [h0, smul_zero]
  · rw [exteriorBasis_mul_not_disjoint e hdisj, map_zero]

private theorem exists_adapted_basis_two_volumes
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {l b' : ℕ} (hl : 1 ≤ l) (_hb' : 1 ≤ b') (hdim : Module.finrank k V = l + b')
    (ω₁' ω₂' : V [⋀^Fin l]→ₗ[k] k)
    (hvol₁ : IsVolumeForm ω₁') (hvol₂ : IsVolumeForm ω₂')
    (hker_disj : contractionKer ω₁' ⊓ contractionKer ω₂' = ⊥) :
    b' ≤ l ∧
    ∃ e : Module.Basis (Fin (l + b')) k V,
      (∀ i : Fin (l + b'), i.1 < b' → e i ∈ contractionKer ω₂') ∧
      (∀ i : Fin (l + b'), b' ≤ i.1 ∧ i.1 < 2 * b' → e i ∈ contractionKer ω₁') ∧
      formEval ω₁' (e.ExteriorAlgebra
        (Finset.univ.filter (fun i : Fin (l + b') => i.1 < b') ∪
         Finset.univ.filter (fun i : Fin (l + b') => 2 * b' ≤ i.1))) ≠ 0 ∧
      formEval ω₂' (e.ExteriorAlgebra
        (Finset.univ.filter (fun i : Fin (l + b') => b' ≤ i.1 ∧ i.1 < 2 * b') ∪
         Finset.univ.filter (fun i : Fin (l + b') => 2 * b' ≤ i.1))) ≠ 0 := by
  let A_sub := contractionKer ω₂'
  let B_sub := contractionKer ω₁'
  have hquotA : Module.finrank k (V ⧸ A_sub) = l :=
    (isVolumeForm_iff_finrank_effective_eq hl ω₂' hvol₂.1).mp hvol₂
  have hquotB : Module.finrank k (V ⧸ B_sub) = l :=
    (isVolumeForm_iff_finrank_effective_eq hl ω₁' hvol₁.1).mp hvol₁
  have hdimA : Module.finrank k A_sub = b' := by
    have := Submodule.finrank_quotient_add_finrank A_sub; omega
  have hdimB : Module.finrank k B_sub = b' := by
    have := Submodule.finrank_quotient_add_finrank B_sub; omega
  have hAB_bot : (A_sub ⊓ B_sub : Submodule k V) = ⊥ := by
    rw [inf_comm]; exact hker_disj
  have hAB_disj : Disjoint A_sub B_sub := disjoint_iff.mpr hAB_bot
  have hdimAB : Module.finrank k (A_sub ⊔ B_sub : Submodule k V) = 2 * b' := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq A_sub B_sub
    rw [hAB_bot, finrank_bot] at h1
    omega
  have hb'_le : b' ≤ l := by
    have hle := Submodule.finrank_le (A_sub ⊔ B_sub)
    omega
  refine ⟨hb'_le, ?_⟩
  obtain ⟨C_sub, hC_compl⟩ := Submodule.exists_isCompl (A_sub ⊔ B_sub)
  have hdimC : Module.finrank k C_sub = l - b' := by
    have := Submodule.finrank_add_eq_of_isCompl hC_compl
    omega
  let bA : Module.Basis (Fin b') k A_sub := Module.finBasisOfFinrankEq k A_sub hdimA
  let bB : Module.Basis (Fin b') k B_sub := Module.finBasisOfFinrankEq k B_sub hdimB
  let bC : Module.Basis (Fin (l - b')) k C_sub := Module.finBasisOfFinrankEq k C_sub hdimC
  let A_in_AB : Submodule k (A_sub ⊔ B_sub : Submodule k V) :=
    A_sub.comap (A_sub ⊔ B_sub).subtype
  let B_in_AB : Submodule k (A_sub ⊔ B_sub : Submodule k V) :=
    B_sub.comap (A_sub ⊔ B_sub).subtype
  have hAB_compl : IsCompl A_in_AB B_in_AB := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨x, _⟩ ⟨hxA, hxB⟩
      exact Subtype.ext (hAB_disj.le_bot ⟨hxA, hxB⟩)
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, hx⟩ _
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      have ha' : (⟨a, Submodule.mem_sup_left ha⟩ : (A_sub ⊔ B_sub : Submodule k V)) ∈ A_in_AB := ha
      have hb' : (⟨b, Submodule.mem_sup_right hb⟩ : (A_sub ⊔ B_sub : Submodule k V)) ∈ B_in_AB := hb
      exact Submodule.add_mem_sup ha' hb'
  let bA' : Module.Basis (Fin b') k A_in_AB :=
    bA.map { toFun := fun x => ⟨⟨x.1, Submodule.mem_sup_left x.2⟩, x.2⟩
             invFun := fun y => ⟨y.1.1, y.2⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl }
  let bB' : Module.Basis (Fin b') k B_in_AB :=
    bB.map { toFun := fun x => ⟨⟨x.1, Submodule.mem_sup_right x.2⟩, x.2⟩
             invFun := fun y => ⟨y.1.1, y.2⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl
             map_smul' := fun _ _ => rfl }
  let bAB : Module.Basis (Fin (b' + b')) k (A_sub ⊔ B_sub : Submodule k V) :=
    basisOfIsCompl hAB_compl bA' bB'
  let e : Module.Basis (Fin (l + b')) k V :=
    (basisOfIsCompl hC_compl bAB bC).reindex
      (finCongr (by omega : (b' + b') + (l - b') = l + b'))
  have heA : ∀ i : Fin (l + b'), i.1 < b' → e i ∈ A_sub := by
    intro i hlt
    simp only [e, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
    let i0 : Fin b' := ⟨i.1, hlt⟩
    have h1 : Fin.cast (by omega : l + b' = (b' + b') + (l - b')) i =
        Fin.castAdd (l - b') (Fin.castAdd b' i0) := Fin.ext rfl
    rw [h1, basisOfIsCompl_castAdd, basisOfIsCompl_castAdd]
    exact (bA i0).2
  have heB : ∀ i : Fin (l + b'), b' ≤ i.1 ∧ i.1 < 2 * b' → e i ∈ B_sub := by
    intro i hbounds
    simp only [e, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
    let i0 : Fin b' := ⟨i.1 - b', by omega⟩
    have h1 : Fin.cast (by omega : l + b' = (b' + b') + (l - b')) i =
        Fin.castAdd (l - b') (Fin.natAdd b' i0) :=
      Fin.ext (by simp [i0]; omega)
    rw [h1, basisOfIsCompl_castAdd, basisOfIsCompl_natAdd]
    exact (bB i0).2
  let setA : Finset (Fin (l + b')) := Finset.univ.filter (fun i => i.1 < b')
  let setB : Finset (Fin (l + b')) := Finset.univ.filter (fun i => b' ≤ i.1 ∧ i.1 < 2 * b')
  let setC : Finset (Fin (l + b')) := Finset.univ.filter (fun i => 2 * b' ≤ i.1)
  have hAC_compl : setA ∪ setC = setBᶜ := by
    ext i; simp only [Finset.mem_union, Finset.mem_compl, setA, setB, setC, Finset.mem_filter,
      Finset.mem_univ, true_and]; omega
  have hBC_compl : setB ∪ setC = setAᶜ := by
    ext i; simp only [Finset.mem_union, Finset.mem_compl, setA, setB, setC, Finset.mem_filter,
      Finset.mem_univ, true_and]; omega
  have hsetA_card : setA.card = b' := by
    have hbij : setA.card = (Finset.univ : Finset (Fin b')).card := by
      symm
      refine Finset.card_bij (fun (j : Fin b') _ => (⟨j.1, by omega⟩ : Fin (l + b')))
        (fun j _ => by simp [setA, j.2])
        (fun j₁ _ j₂ _ h => Fin.ext (congrArg (Fin.val : Fin (l + b') → ℕ) h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsetB_card : setB.card = b' := by
    have hbij : setB.card = (Finset.univ : Finset (Fin b')).card := by
      symm
      refine Finset.card_bij (fun (j : Fin b') _ => (⟨b' + j.1, by omega⟩ : Fin (l + b')))
        (fun j _ => by simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun j₁ _ j₂ _ h => Fin.ext (by
          have := congrArg (Fin.val : Fin (l + b') → ℕ) h; dsimp at this; omega))
        (fun i hi => by
          have hb := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1 - b', by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hAC_card : (setA ∪ setC).card = l := by
    rw [hAC_compl, Finset.card_compl, Fintype.card_fin, hsetB_card]; omega
  have hBC_card : (setB ∪ setC).card = l := by
    rw [hBC_compl, Finset.card_compl, Fintype.card_fin, hsetA_card]; omega
  have hω₁_AC_ne : formEval ω₁' (e.ExteriorAlgebra (setA ∪ setC)) ≠ 0 := by
    intro h0
    obtain ⟨U₁, hU₁⟩ : ∃ U₁ : Finset (Fin (l + b')), formEval ω₁' (e.ExteriorAlgebra U₁) ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨f, hf⟩ := exists_basis_tuple_ne_zero e hvol₁.1
      have hfinj : Function.Injective f := fun a b h => by
        by_contra hne
        exact hf (ω₁'.map_eq_zero_of_eq (e ∘ f) (show e (f a) = e (f b) by rw [h]) hne)
      exact ((formEval_exteriorBasis_eq_apply_of_image e ω₁' f hfinj rfl).mpr hf)
        (hall (Finset.univ.image f))
    have hU₁_card : U₁.card = l := by
      by_contra hne; exact hU₁ (formEval_exteriorBasis_of_card_ne e ω₁' hne)
    have hU₁_disjB : Disjoint U₁ setB := by
      rw [Finset.disjoint_left]
      intro i hiU hiB
      have := formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e ω₁' hiU
        (heB i (Finset.mem_filter.mp hiB).2) 1
      rw [mul_one] at this
      exact hU₁ this
    have hU₁_sub : U₁ ⊆ setA ∪ setC := by
      rw [hAC_compl]; intro x hxU; rw [Finset.mem_compl]
      exact Finset.disjoint_left.mp hU₁_disjB hxU
    have hU₁_eq : U₁ = setA ∪ setC := Finset.eq_of_subset_of_card_le hU₁_sub (by omega)
    exact hU₁ (hU₁_eq ▸ h0)
  have hω₂_BC_ne : formEval ω₂' (e.ExteriorAlgebra (setB ∪ setC)) ≠ 0 := by
    intro h0
    obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Finset (Fin (l + b')), formEval ω₂' (e.ExteriorAlgebra U₂) ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨f, hf⟩ := exists_basis_tuple_ne_zero e hvol₂.1
      have hfinj : Function.Injective f := fun a b h => by
        by_contra hne
        exact hf (ω₂'.map_eq_zero_of_eq (e ∘ f) (show e (f a) = e (f b) by rw [h]) hne)
      exact ((formEval_exteriorBasis_eq_apply_of_image e ω₂' f hfinj rfl).mpr hf)
        (hall (Finset.univ.image f))
    have hU₂_card : U₂.card = l := by
      by_contra hne; exact hU₂ (formEval_exteriorBasis_of_card_ne e ω₂' hne)
    have hU₂_disjA : Disjoint U₂ setA := by
      rw [Finset.disjoint_left]
      intro i hiU hiA
      have := formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e ω₂' hiU
        (heA i (Finset.mem_filter.mp hiA).2) 1
      rw [mul_one] at this
      exact hU₂ this
    have hU₂_sub : U₂ ⊆ setB ∪ setC := by
      rw [hBC_compl]; intro x hxU; rw [Finset.mem_compl]
      exact Finset.disjoint_left.mp hU₂_disjA hxU
    have hU₂_eq : U₂ = setB ∪ setC := Finset.eq_of_subset_of_card_le hU₂_sub (by omega)
    exact hU₂ (hU₂_eq ▸ h0)
  exact ⟨e, heA, heB, hω₁_AC_ne, hω₂_BC_ne⟩

private theorem finrank_singleFormAlgebra_two_volumes_ge
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {l b' : ℕ} (hl : 1 ≤ l) (hb' : 2 ≤ b') (hdim : Module.finrank k V = l + b')
    (α ω₁' ω₂' : V [⋀^Fin l]→ₗ[k] k)
    (hvol₁ : IsVolumeForm ω₁') (hvol₂ : IsVolumeForm ω₂')
    (hker_disj : contractionKer ω₁' ⊓ contractionKer ω₂' = ⊥)
    (hα_eq : α = ω₁' + ω₂') :
    b' ≤ l ∧
    (2 ^ (b' + 1) - 2) * 2 ^ (l - b') ≤ Module.finrank k (SingleFormAlgebra α) := by
  have : Module.Finite k (ExteriorAlgebra k V) :=
    Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
  have : Module.Finite k (SingleFormAlgebra α) := Module.Finite.quotient _ _
  obtain ⟨hbl, e, heA, heB, hω₁_AC_ne, hω₂_BC_ne⟩ :=
    exists_adapted_basis_two_volumes hl (by omega) hdim ω₁' ω₂' hvol₁ hvol₂ hker_disj
  refine ⟨hbl, ?_⟩
  classical
  let setA : Finset (Fin (l + b')) := Finset.univ.filter (fun i => i.1 < b')
  let setB : Finset (Fin (l + b')) := Finset.univ.filter (fun i => b' ≤ i.1 ∧ i.1 < 2 * b')
  let setC : Finset (Fin (l + b')) := Finset.univ.filter (fun i => 2 * b' ≤ i.1)
  let embA : Fin b' ↪ Fin (l + b') :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (congrArg (Fin.val : Fin (l + b') → ℕ) h)⟩
  let embB : Fin b' ↪ Fin (l + b') :=
    ⟨fun i => ⟨b' + i.1, by omega⟩, fun i j h => Fin.ext (by
      have := congrArg (Fin.val : Fin (l + b') → ℕ) h; dsimp at this; omega)⟩
  let embC : Fin (l - b') ↪ Fin (l + b') :=
    ⟨fun i => ⟨2 * b' + i.1, by omega⟩, fun i j h => Fin.ext (by
      have := congrArg (Fin.val : Fin (l + b') → ℕ) h; dsimp at this; omega)⟩
  have hembA_val : ∀ i : Fin b', (embA i).1 = i.1 := fun _ => rfl
  have hembB_val : ∀ i : Fin b', (embB i).1 = b' + i.1 := fun _ => rfl
  have hembC_val : ∀ i : Fin (l - b'), (embC i).1 = 2 * b' + i.1 := fun _ => rfl
  have hmapA_univ : (Finset.univ : Finset (Fin b')).map embA = setA := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, setA, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact i.2
    · intro hx; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
  have hmapB_univ : (Finset.univ : Finset (Fin b')).map embB = setB := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, setB, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; rw [hembB_val]; omega
    · intro hx; exact ⟨⟨x.1 - b', by omega⟩, Fin.ext (by rw [hembB_val]; dsimp; omega)⟩
  have hmapC_univ : (Finset.univ : Finset (Fin (l - b'))).map embC = setC := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, setC, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; rw [hembC_val]; omega
    · intro hx; exact ⟨⟨x.1 - 2 * b', by omega⟩, Fin.ext (by rw [hembC_val]; dsimp; omega)⟩
  have hdisj_mapAC : ∀ (A : Finset (Fin b')) (C : Finset (Fin (l - b'))),
      Disjoint (A.map embA) (C.map embC) := by
    intro A C; rw [Finset.disjoint_left]
    intro x hxA hxC
    rcases Finset.mem_map.mp hxA with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hxC with ⟨c, _, heq⟩
    have hv := congrArg (Fin.val : Fin (l + b') → ℕ) heq
    rw [hembC_val, hembA_val] at hv; omega
  have hdisj_mapBC : ∀ (B : Finset (Fin b')) (C : Finset (Fin (l - b'))),
      Disjoint (B.map embB) (C.map embC) := by
    intro B C; rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_map.mp hxB with ⟨b, _, rfl⟩
    rcases Finset.mem_map.mp hxC with ⟨c, _, heq⟩
    have hv := congrArg (Fin.val : Fin (l + b') → ℕ) heq
    rw [hembC_val, hembB_val] at hv; omega
  have hdisj_mapAB : ∀ (A B : Finset (Fin b')), Disjoint (A.map embA) (B.map embB) := by
    intro A B; rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨b, _, heq⟩
    have hv := congrArg (Fin.val : Fin (l + b') → ℕ) heq
    rw [hembB_val, hembA_val] at hv; omega
  let PropSub := { B : Finset (Fin b') // B.Nonempty ∧ B ≠ Finset.univ }
  let Idx := (Finset (Fin b') × Finset (Fin (l - b'))) ⊕ (PropSub × Finset (Fin (l - b')))
  let setOfIdx : Idx → Finset (Fin (l + b'))
    | Sum.inl p => p.1.map embA ∪ p.2.map embC
    | Sum.inr p => p.1.1.map embB ∪ p.2.map embC
  let fam : Idx → SingleFormAlgebra α := fun x =>
    Submodule.Quotient.mk (e.ExteriorAlgebra (setOfIdx x))
  have hli : LinearIndependent k fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmemI : ∑ x : Idx, g x • e.ExteriorAlgebra (setOfIdx x) ∈
        formIdealSubmodule (Submodule.span k ({α} : Set _)) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
      exact hg
    -- Step 1: Kill Sum.inr (B₀, C₀) using J = B₀ᶜ.map embB ∪ C₀ᶜ.map embC
    have hginr : ∀ p₀ : PropSub × Finset (Fin (l - b')), g (Sum.inr p₀) = 0 := by
      rintro ⟨B₀, C₀⟩
      let J := B₀.1ᶜ.map embB ∪ C₀ᶜ.map embC
      have hBc_ne : B₀.1ᶜ.Nonempty := by
        by_contra hnot
        apply B₀.2.2
        apply Finset.eq_univ_of_forall
        intro i
        by_contra hi
        exact hnot ⟨i, Finset.mem_compl.mpr hi⟩
      obtain ⟨ib, hib⟩ := hBc_ne
      have hib_J : embB ib ∈ J := Finset.mem_union_left _ (Finset.mem_map_of_mem embB hib)
      have he_ib_B : e (embB ib) ∈ contractionKer ω₁' :=
        heB (embB ib) (by rw [hembB_val]; omega)
      have hJ_card : J.card = B₀.1ᶜ.card + C₀ᶜ.card := by
        rw [Finset.card_union_of_disjoint (hdisj_mapBC _ _), Finset.card_map, Finset.card_map]
      have hB₀_pos : 1 ≤ B₀.1.card := Finset.Nonempty.card_pos B₀.2.1
      have hB₀_sum : B₀.1.card + B₀.1ᶜ.card = b' := by simp
      have hC₀_sum : C₀.card + C₀ᶜ.card = l - b' := by simp
      have h0 := (mem_formIdealSubmodule_singleton α _).mp hmemI (e.ExteriorAlgebra J)
      rw [Finset.sum_mul, map_sum] at h0
      have hother : ∀ x ∈ (Finset.univ : Finset Idx), x ≠ Sum.inr (B₀, C₀) →
          formEval α ((g x • e.ExteriorAlgebra (setOfIdx x)) * e.ExteriorAlgebra J) = 0 := by
        intro x _ hne
        rw [smul_mul_assoc, map_smul, hα_eq, formEval_add,
            formEval_exteriorBasis_mul_right_eq_zero_of_mem_contractionKer e ω₁' _ hib_J he_ib_B,
            zero_add]
        rcases x with ⟨A, C⟩ | ⟨B, C⟩
        · dsimp only [setOfIdx]
          by_cases hAne : A.Nonempty
          · obtain ⟨ia, hia⟩ := hAne
            have hia_mem : embA ia ∈ A.map embA ∪ C.map embC :=
              Finset.mem_union_left _ (Finset.mem_map_of_mem embA hia)
            rw [formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e ω₂' hia_mem
                (heA (embA ia) ia.2), smul_zero]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.map_empty, Finset.empty_union]
            by_cases hdisj : Disjoint (C.map embC) J
            · have hC_sub : C ⊆ C₀ := by
                intro c hc
                by_contra hnc
                have hcJ : embC c ∈ J :=
                  Finset.mem_union_right _ (Finset.mem_map_of_mem embC (Finset.mem_compl.mpr hnc))
                exact Finset.disjoint_left.mp hdisj (Finset.mem_map_of_mem embC hc) hcJ
              have hC_le : C.card ≤ C₀.card := Finset.card_le_card hC_sub
              have hcard_lt : (C.map embC).card + J.card ≠ l := by
                rw [Finset.card_map, hJ_card]; omega
              rw [formEval_exteriorBasis_mul_of_card_ne e ω₂' hcard_lt, smul_zero]
            · rw [exteriorBasis_mul_not_disjoint e hdisj, map_zero, smul_zero]
        · dsimp only [setOfIdx]
          by_cases hdisj : Disjoint (B.1.map embB ∪ C.map embC) J
          · have hB_sub : B.1 ⊆ B₀.1 := by
              intro b hb
              by_contra hnb
              have hbJ : embB b ∈ J :=
                Finset.mem_union_left _ (Finset.mem_map_of_mem embB (Finset.mem_compl.mpr hnb))
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_union_left _ (Finset.mem_map_of_mem embB hb)) hbJ
            have hC_sub : C ⊆ C₀ := by
              intro c hc
              by_contra hnc
              have hcJ : embC c ∈ J :=
                Finset.mem_union_right _ (Finset.mem_map_of_mem embC (Finset.mem_compl.mpr hnc))
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_union_right _ (Finset.mem_map_of_mem embC hc)) hcJ
            have hne_pair : B.1 ≠ B₀.1 ∨ C ≠ C₀ := by
              by_contra hall; push Not at hall
              exact hne (congrArg Sum.inr (Prod.ext (Subtype.ext hall.1) hall.2))
            have hsum_lt : (B.1.map embB ∪ C.map embC).card + J.card ≠ l := by
              rw [Finset.card_union_of_disjoint (hdisj_mapBC _ _),
                  Finset.card_map, Finset.card_map, hJ_card]
              rcases hne_pair with hneB | hneC
              · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB_sub, hneB⟩)
                have := Finset.card_le_card hC_sub
                omega
              · have := Finset.card_le_card hB_sub
                have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC_sub, hneC⟩)
                omega
            rw [formEval_exteriorBasis_mul_of_card_ne e ω₂' hsum_lt, smul_zero]
          · rw [exteriorBasis_mul_not_disjoint e hdisj, map_zero, smul_zero]
      rw [Finset.sum_eq_single (Sum.inr (B₀, C₀)) hother
          (fun h => absurd (Finset.mem_univ _) h),
          smul_mul_assoc, map_smul, smul_eq_mul, hα_eq, formEval_add,
          formEval_exteriorBasis_mul_right_eq_zero_of_mem_contractionKer e ω₁' _ hib_J he_ib_B,
          zero_add] at h0
      have hdisj0 : Disjoint (B₀.1.map embB ∪ C₀.map embC) J := by
        simp only [J, Finset.disjoint_union_left, Finset.disjoint_union_right]
        refine ⟨⟨Finset.disjoint_map embB |>.mpr disjoint_compl_right, (hdisj_mapBC _ _).symm⟩,
                ⟨hdisj_mapBC _ _, Finset.disjoint_map embC |>.mpr disjoint_compl_right⟩⟩
      have hunion0 : (B₀.1.map embB ∪ C₀.map embC) ∪ J = setB ∪ setC := by
        have hB_u : B₀.1.map embB ∪ B₀.1ᶜ.map embB = setB := by
          rw [← Finset.map_union, Finset.union_compl, hmapB_univ]
        have hC_u : C₀.map embC ∪ C₀ᶜ.map embC = setC := by
          rw [← Finset.map_union, Finset.union_compl, hmapC_univ]
        calc (B₀.1.map embB ∪ C₀.map embC) ∪ (B₀.1ᶜ.map embB ∪ C₀ᶜ.map embC)
            = (B₀.1.map embB ∪ B₀.1ᶜ.map embB) ∪ (C₀.map embC ∪ C₀ᶜ.map embC) := by
                ext x; simp only [Finset.mem_union]
                exact ⟨fun h => h.elim (fun h1 => h1.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl))
                         (fun h2 => h2.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr)),
                       fun h => h.elim (fun h1 => h1.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl))
                         (fun h2 => h2.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr))⟩
          _ = setB ∪ setC := by rw [hB_u, hC_u]
      exact (mul_eq_zero.mp h0).resolve_right
        (formEval_exteriorBasis_mul_disjoint_ne_zero e ω₂' hdisj0 (hunion0 ▸ hω₂_BC_ne))
    -- Step 2: Kill Sum.inl (A₀, C₀) using J = A₀ᶜ.map embA ∪ C₀ᶜ.map embC
    have hginl : ∀ p₀ : Finset (Fin b') × Finset (Fin (l - b')), g (Sum.inl p₀) = 0 := by
      rintro ⟨A₀, C₀⟩
      let J := A₀ᶜ.map embA ∪ C₀ᶜ.map embC
      have hJ_card : J.card = A₀ᶜ.card + C₀ᶜ.card := by
        rw [Finset.card_union_of_disjoint (hdisj_mapAC _ _), Finset.card_map, Finset.card_map]
      have hA₀_sum : A₀.card + A₀ᶜ.card = b' := by simp
      have hC₀_sum : C₀.card + C₀ᶜ.card = l - b' := by simp
      have h0 := (mem_formIdealSubmodule_singleton α _).mp hmemI (e.ExteriorAlgebra J)
      rw [Finset.sum_mul, map_sum] at h0
      have hother : ∀ x ∈ (Finset.univ : Finset Idx), x ≠ Sum.inl (A₀, C₀) →
          formEval α ((g x • e.ExteriorAlgebra (setOfIdx x)) * e.ExteriorAlgebra J) = 0 := by
        intro x _ hne
        rcases x with ⟨A, C⟩ | pB
        · dsimp only [setOfIdx]
          rw [smul_mul_assoc, map_smul]
          by_cases hdisj : Disjoint (A.map embA ∪ C.map embC) J
          · have hA_sub : A ⊆ A₀ := by
              intro a ha
              by_contra hna
              have haJ : embA a ∈ J :=
                Finset.mem_union_left _ (Finset.mem_map_of_mem embA (Finset.mem_compl.mpr hna))
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_union_left _ (Finset.mem_map_of_mem embA ha)) haJ
            have hC_sub : C ⊆ C₀ := by
              intro c hc
              by_contra hnc
              have hcJ : embC c ∈ J :=
                Finset.mem_union_right _ (Finset.mem_map_of_mem embC (Finset.mem_compl.mpr hnc))
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_union_right _ (Finset.mem_map_of_mem embC hc)) hcJ
            have hne_pair : A ≠ A₀ ∨ C ≠ C₀ := by
              by_contra hall; push Not at hall
              exact hne (congrArg Sum.inl (Prod.ext hall.1 hall.2))
            have hsum_lt : (A.map embA ∪ C.map embC).card + J.card ≠ l := by
              rw [Finset.card_union_of_disjoint (hdisj_mapAC _ _),
                  Finset.card_map, Finset.card_map, hJ_card]
              rcases hne_pair with hneA | hneC
              · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, hneA⟩)
                have := Finset.card_le_card hC_sub
                omega
              · have := Finset.card_le_card hA_sub
                have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC_sub, hneC⟩)
                omega
            rw [formEval_exteriorBasis_mul_of_card_ne e α hsum_lt, smul_zero]
          · rw [exteriorBasis_mul_not_disjoint e hdisj, map_zero, smul_zero]
        · rw [hginr pB, zero_smul, zero_mul, map_zero]
      rw [Finset.sum_eq_single (Sum.inl (A₀, C₀)) hother
          (fun h => absurd (Finset.mem_univ _) h),
          smul_mul_assoc, map_smul, smul_eq_mul] at h0
      have hdisj0 : Disjoint (A₀.map embA ∪ C₀.map embC) J := by
        simp only [J, Finset.disjoint_union_left, Finset.disjoint_union_right]
        refine ⟨⟨Finset.disjoint_map embA |>.mpr disjoint_compl_right, (hdisj_mapAC _ _).symm⟩,
                ⟨hdisj_mapAC _ _, Finset.disjoint_map embC |>.mpr disjoint_compl_right⟩⟩
      have hunion0 : (A₀.map embA ∪ C₀.map embC) ∪ J = setA ∪ setC := by
        have hA_u : A₀.map embA ∪ A₀ᶜ.map embA = setA := by
          rw [← Finset.map_union, Finset.union_compl, hmapA_univ]
        have hC_u : C₀.map embC ∪ C₀ᶜ.map embC = setC := by
          rw [← Finset.map_union, Finset.union_compl, hmapC_univ]
        calc (A₀.map embA ∪ C₀.map embC) ∪ (A₀ᶜ.map embA ∪ C₀ᶜ.map embC)
            = (A₀.map embA ∪ A₀ᶜ.map embA) ∪ (C₀.map embC ∪ C₀ᶜ.map embC) := by
                ext x; simp only [Finset.mem_union]
                exact ⟨fun h => h.elim (fun h1 => h1.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl))
                         (fun h2 => h2.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr)),
                       fun h => h.elim (fun h1 => h1.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl))
                         (fun h2 => h2.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr))⟩
          _ = setA ∪ setC := by rw [hA_u, hC_u]
      have hω₂_AC0 : formEval ω₂' (e.ExteriorAlgebra (setA ∪ setC)) = 0 := by
        have h0_mem : (⟨0, by omega⟩ : Fin (l + b')) ∈ setA := by
          simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have h1 := formEval_exteriorBasis_mul_eq_zero_of_mem_contractionKer e ω₂'
          (Finset.mem_union_left setC h0_mem) (heA _ (by dsimp; omega)) 1
        rwa [mul_one] at h1
      have hα_AC_ne : formEval α (e.ExteriorAlgebra (setA ∪ setC)) ≠ 0 := by
        rw [hα_eq, formEval_add, hω₂_AC0, add_zero]
        exact hω₁_AC_ne
      exact (mul_eq_zero.mp h0).resolve_right
        (formEval_exteriorBasis_mul_disjoint_ne_zero e α hdisj0 (hunion0 ▸ hα_AC_ne))
    intro x
    rcases x with pA | pB
    · exact hginl pA
    · exact hginr pB
  have hcard_le := hli.fintype_card_le_finrank
  have hprop_card : Fintype.card PropSub = 2 ^ b' - 2 := by
    have hbij : Fintype.card PropSub =
        (((Finset.univ : Finset (Finset (Fin b'))).erase ∅).erase Finset.univ).card := by
      dsimp only [PropSub]
      rw [Fintype.card_subtype]
      congr 1
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [← Finset.ne_empty_iff_nonempty, and_comm]
    rw [hbij]
    have hne_eu : (Finset.univ : Finset (Fin b')) ≠ ∅ := by
      intro h
      exact Finset.notMem_empty (⟨0, by omega⟩ : Fin b') (h ▸ Finset.mem_univ _)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_eu, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hcard_u : (Finset.univ : Finset (Finset (Fin b'))).card = 2 ^ b' := by simp
    rw [hcard_u]
    omega
  have hidx_card : Fintype.card Idx = (2 ^ (b' + 1) - 2) * 2 ^ (l - b') := by
    dsimp only [Idx]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hprop_card]
    simp only [Fintype.card_finset, Fintype.card_fin]
    have hpow2 : 2 ≤ 2 ^ b' := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b' := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2b1 : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [pow_succ, mul_two]
    rw [ ← Nat.add_mul]
    congr 1
    omega
  omega

private theorem two_quadratic_relations_vanish
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D]
    {n b' : ℕ} (hb' : 5 ≤ b') (hbl : b' ≤ n + 3)
    (τ : D [⋀^Fin (n + 4)]→ₗ[k] k)
    (hsmall : Module.finrank k (SingleFormAlgebra τ) < 2 ^ (n + 5))
    (x : D)
    (hα_ge : (2 ^ (b' + 1) - 2) * 2 ^ (n + 3 - b') ≤
      Module.finrank k (SingleFormAlgebra (AlternatingMap.curryLeft τ x)))
    {a₁ b₁ a₂ b₂ : D}
    (hrel₁ : ExteriorAlgebra.ι k a₁ * ExteriorAlgebra.ι k b₁ ∈
      formIdealSubmodule (Submodule.span k ({AlternatingMap.curryLeft τ x} : Set _)))
    (hrel₂ : ExteriorAlgebra.ι k a₂ * ExteriorAlgebra.ι k b₂ ∈
      formIdealSubmodule (Submodule.span k ({AlternatingMap.curryLeft τ x} : Set _)))
    (w : Fin n → D) :
    τ (Fin.cons a₁ (Fin.cons b₁ (Fin.cons a₂ (Fin.cons b₂ w)))) = 0 := by
  have : Module.Finite k (ExteriorAlgebra k D) :=
    Module.Finite.of_basis (Module.finBasis k D).ExteriorAlgebra
  let α_D := AlternatingMap.curryLeft τ x
  let Tτ := Submodule.span k ({τ} : Set (D [⋀^Fin (n + 4)]→ₗ[k] k))
  let Tα := Submodule.span k ({α_D} : Set (D [⋀^Fin (n + 3)]→ₗ[k] k))
  have : Module.Finite k (FormAlgebra Tτ) := Module.Finite.quotient _ _
  let μ : FormAlgebra Tτ →ₗ[k] FormAlgebra Tτ := formAlgMulLeft Tτ x
  let f_mul : ExteriorAlgebra k D →ₗ[k] FormAlgebra Tτ := μ.comp (formIdealSubmodule Tτ).mkQ
  have hker_f : LinearMap.ker f_mul = formIdealSubmodule Tα := by
    ext u
    have happly : f_mul u = Submodule.Quotient.mk (ExteriorAlgebra.ι k x * u) := rfl
    rw [LinearMap.mem_ker, happly, Submodule.Quotient.mk_eq_zero,
        mem_formIdealSubmodule_singleton, mem_formIdealSubmodule_singleton]
    constructor
    · intro hu y; have h := hu y; rwa [mul_assoc, formEval_ι_mul] at h
    · intro hu y; rw [mul_assoc, formEval_ι_mul]; exact hu y
  have hrange_f : LinearMap.range f_mul = LinearMap.range μ := by
    rw [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top]
  have hdim_range : Module.finrank k (LinearMap.range μ) =
      Module.finrank k (SingleFormAlgebra α_D) := by
    rw [← hrange_f]
    calc Module.finrank k (LinearMap.range f_mul)
        = Module.finrank k (ExteriorAlgebra k D ⧸ LinearMap.ker f_mul) :=
            f_mul.quotKerEquivRange.finrank_eq.symm
      _ = Module.finrank k (SingleFormAlgebra α_D) :=
            (Submodule.quotEquivOfEq _ _ hker_f).finrank_eq
  have hrange_le_ker : LinearMap.range μ ≤ LinearMap.ker μ := by
    rintro _ ⟨q, rfl⟩
    rw [LinearMap.mem_ker]
    simpa using LinearMap.congr_fun (formAlgMulLeft_comp_self Tτ x) q
  let K_Q : Submodule k (FormAlgebra Tτ ⧸ LinearMap.range μ) :=
    (LinearMap.ker μ).map (LinearMap.range μ).mkQ
  let g_proj : LinearMap.ker μ →ₗ[k] K_Q :=
    { toFun := fun z => ⟨(LinearMap.range μ).mkQ z.1, ⟨z.1, z.2, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add (LinearMap.range μ).mkQ a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul (LinearMap.range μ).mkQ c a.1) }
  have hg_surj : LinearMap.range g_proj = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hg_ker_dim : Module.finrank k (LinearMap.ker g_proj) =
      Module.finrank k (LinearMap.range μ) := by
    let i1 : LinearMap.range μ →ₗ[k] LinearMap.ker g_proj :=
      { toFun := fun y =>
          ⟨⟨y.1, hrange_le_ker y.2⟩,
           Subtype.ext ((Submodule.Quotient.mk_eq_zero (LinearMap.range μ)).mpr y.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj1 : Function.Injective i1 := fun a b h =>
      Subtype.ext (congrArg (fun z => z.1.1) h)
    have hsurj1 : Function.Surjective i1 := by
      rintro ⟨⟨z, hz⟩, hker0⟩
      have hz_range : z ∈ LinearMap.range μ :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range μ)).mp (congrArg (fun u => u.1) hker0)
      exact ⟨⟨z, hz_range⟩, rfl⟩
    exact le_antisymm
      (LinearMap.finrank_le_finrank_of_surjective hsurj1)
      (LinearMap.finrank_le_finrank_of_injective (f := i1) hinj1)
  have hsum_μ := LinearMap.finrank_range_add_finrank_ker μ
  have hsum_g := LinearMap.finrank_range_add_finrank_ker g_proj
  rw [hg_surj, finrank_top, hg_ker_dim] at hsum_g
  have harith_2mul : 2 ^ (n + 5) ≤
      2 * ((2 ^ (b' + 1) - 2) * 2 ^ (n + 3 - b')) + 2 ^ n := by
    have hpow2 : 2 ≤ 2 ^ (b' + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (b' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 2 * ((2 ^ (b' + 1) - 2) * 2 ^ (n + 3 - b')) =
        (2 ^ (b' + 1) - 2) * 2 ^ (n + 4 - b') := by
      have hexp : n + 4 - b' = (n + 3 - b') + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [h1, Nat.sub_mul, ← Nat.pow_add, show (b' + 1) + (n + 4 - b') = n + 5 by omega]
    have h2 : 2 * 2 ^ (n + 4 - b') = 2 ^ (n + 5 - b') := by
      have hexp : n + 5 - b' = (n + 4 - b') + 1 := by omega
      rw [hexp, pow_succ, mul_comm]
    rw [h2]
    have hle_pow : 2 ^ (n + 5 - b') ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle_big : 2 ^ (n + 5 - b') ≤ 2 ^ (n + 5) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hKQ_lt : Module.finrank k K_Q < 2 ^ n := by
    change Module.finrank k (LinearMap.range μ) + Module.finrank k (LinearMap.ker μ) =
      Module.finrank k (SingleFormAlgebra τ) at hsum_μ
    change Module.finrank k (LinearMap.range μ) =
      Module.finrank k (SingleFormAlgebra (AlternatingMap.curryLeft τ x)) at hdim_range
    omega
  -- Kernel-killing on S = ι a₂ * ι b₂ across all 2^n subsets of Fin n
  classical
  let R : ExteriorAlgebra k D := ExteriorAlgebra.ι k a₁ * ExteriorAlgebra.ι k b₁
  let S : ExteriorAlgebra k D := ExteriorAlgebra.ι k a₂ * ExteriorAlgebra.ι k b₂
  let mw (U : Finset (Fin n)) : ExteriorAlgebra k D :=
    ExteriorAlgebra.ιMulti_family k U.card w (Set.powersetCard.ofCard rfl)
  have hSmw_ker : ∀ U : Finset (Fin n),
      (formIdealSubmodule Tτ).mkQ (S * mw U) ∈ LinearMap.ker μ := by
    intro U
    have hIα : S * mw U ∈ formIdealSubmodule Tα := formIdealSubmodule_mul_right Tα hrel₂ (mw U)
    rw [← hker_f, LinearMap.mem_ker] at hIα
    exact hIα
  let elem : Finset (Fin n) → K_Q := fun U =>
    ⟨(LinearMap.range μ).mkQ ((formIdealSubmodule Tτ).mkQ (S * mw U)),
     ⟨_, hSmw_ker U, rfl⟩⟩
  have hnot_li : ¬ LinearIndependent k elem := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_finset, Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hc_sum, U_ex, hc_ex⟩ := hnot_li
  let supp : Finset (Finset (Fin n)) := Finset.univ.filter (fun U => c U ≠ 0)
  have hsupp_ne : supp.Nonempty := ⟨U_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ex⟩⟩
  let cards := supp.image Finset.card
  obtain ⟨U₀, hU₀_supp, hU₀_min⟩ :=
    Finset.mem_image.mp (Finset.min'_mem cards (hsupp_ne.image Finset.card))
  have hcU₀ : c U₀ ≠ 0 := (Finset.mem_filter.mp hU₀_supp).2
  have hmin_card : ∀ U : Finset (Fin n), c U ≠ 0 → U₀.card ≤ U.card := by
    intro U hcU
    rw [hU₀_min]
    exact Finset.min'_le cards U.card
      (Finset.mem_image_of_mem Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcU⟩))
  have hsum_in_range :
      ∑ U : Finset (Fin n), c U • (formIdealSubmodule Tτ).mkQ (S * mw U) ∈ LinearMap.range μ := by
    have hval0 : (LinearMap.range μ).mkQ
        (∑ U : Finset (Fin n), c U • (formIdealSubmodule Tτ).mkQ (S * mw U)) = 0 := by
      have h1 := congrArg (fun z => z.1) hc_sum
      simpa [elem, map_sum, map_smul] using h1
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range μ)).mp hval0
  rcases hsum_in_range with ⟨q_t, hq_t⟩
  obtain ⟨t₀, rfl⟩ := Submodule.mkQ_surjective (formIdealSubmodule Tτ) q_t
  have hdiff_Iτ :
      (∑ U : Finset (Fin n), c U • (S * mw U)) - ExteriorAlgebra.ι k x * t₀ ∈
        formIdealSubmodule Tτ := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (formIdealSubmodule Tτ).mkQ
        ((∑ U : Finset (Fin n), c U • (S * mw U)) - ExteriorAlgebra.ι k x * t₀) = 0
    rw [map_sub, map_sum]
    simp only [map_smul]
    change (∑ U : Finset (Fin n), c U • (formIdealSubmodule Tτ).mkQ (S * mw U)) -
        μ ((formIdealSubmodule Tτ).mkQ t₀) = 0
    rw [hq_t, sub_self]
  -- Multiply on the right by mw U₀ᶜ
  have hright_Iτ := formIdealSubmodule_mul_right Tτ hdiff_Iτ (mw U₀ᶜ)
  rw [sub_mul, Finset.sum_mul] at hright_Iτ
  have hsum_collapse :
      ∑ U : Finset (Fin n), (c U • (S * mw U)) * mw U₀ᶜ =
        c U₀ • (S * (mw U₀ * mw U₀ᶜ)) := by
    calc ∑ U : Finset (Fin n), (c U • (S * mw U)) * mw U₀ᶜ
        = (c U₀ • (S * mw U₀)) * mw U₀ᶜ := by
            refine Finset.sum_eq_single U₀ ?_ (fun h => absurd (Finset.mem_univ U₀) h)
            intro U _ hne
            by_cases hcU : c U = 0
            · simp [hcU]
            · have hnot_disj : ¬ Disjoint U U₀ᶜ := by
                intro hdisj
                have hsub : U ⊆ U₀ := fun a ha => by
                  by_contra hna
                  exact Finset.disjoint_left.mp hdisj ha (Finset.mem_compl.mpr hna)
                have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
                have hle := hmin_card U hcU
                omega
              have hmul0 : mw U * mw U₀ᶜ = 0 :=
                ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint k w
                  (Set.powersetCard.ofCard rfl) (Set.powersetCard.ofCard rfl) hnot_disj
              rw [smul_mul_assoc, mul_assoc, hmul0, mul_zero, smul_zero]
      _ = c U₀ • (S * (mw U₀ * mw U₀ᶜ)) := by rw [smul_mul_assoc, mul_assoc]
  rw [hsum_collapse] at hright_Iτ
  -- Multiply on the left by R = ι a₁ * ι b₁ ∈ ⋀^2 D
  have hleft_Iτ := formIdealSubmodule_mul_left Tτ hright_Iτ R
  rw [mul_sub, mul_smul_comm] at hleft_Iτ
  have hR_deg2 : R ∈ ⋀[k]^2 D :=
    SetLike.GradedMul.mul_mem (ι_mem_exteriorPower_one a₁) (ι_mem_exteriorPower_one b₁)
  have hR_comm_x : R * ExteriorAlgebra.ι k x = ExteriorAlgebra.ι k x * R := by
    have hanti := ι_mul_mem_exteriorPower_anticomm x hR_deg2
    have h1 : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [hanti, h1, one_smul]
  have hRx_in_Iτ : R * ((ExteriorAlgebra.ι k x * t₀) * mw U₀ᶜ) ∈ formIdealSubmodule Tτ := by
    have reassoc : R * ((ExteriorAlgebra.ι k x * t₀) * mw U₀ᶜ) =
        ExteriorAlgebra.ι k x * (R * (t₀ * mw U₀ᶜ)) := by
      calc R * ((ExteriorAlgebra.ι k x * t₀) * mw U₀ᶜ)
          = (R * ExteriorAlgebra.ι k x) * (t₀ * mw U₀ᶜ) := by simp [mul_assoc]
        _ = (ExteriorAlgebra.ι k x * R) * (t₀ * mw U₀ᶜ) := by rw [hR_comm_x]
        _ = ExteriorAlgebra.ι k x * (R * (t₀ * mw U₀ᶜ)) := by simp [mul_assoc]
    rw [reassoc]
    have hRt_Iα : R * (t₀ * mw U₀ᶜ) ∈ formIdealSubmodule Tα :=
      formIdealSubmodule_mul_right Tα hrel₁ (t₀ * mw U₀ᶜ)
    rw [← hker_f, LinearMap.mem_ker] at hRt_Iα
    exact (Submodule.Quotient.mk_eq_zero _).mp hRt_Iα
  have hprod_in_Iτ : c U₀ • (R * (S * (mw U₀ * mw U₀ᶜ))) ∈ formIdealSubmodule Tτ := by
    simpa using (formIdealSubmodule Tτ).add_mem hleft_Iτ hRx_in_Iτ
  have heval0 : formEval τ ((c U₀ • (R * (S * (mw U₀ * mw U₀ᶜ)))) * 1) = 0 :=
    (mem_formIdealSubmodule_singleton τ _).mp hprod_in_Iτ 1
  rw [mul_one, map_smul, smul_eq_mul] at heval0
  have heval1 : formEval τ (R * (S * (mw U₀ * mw U₀ᶜ))) = 0 :=
    (mul_eq_zero.mp heval0).resolve_left hcU₀
  -- Unpack mw U₀ * mw U₀ᶜ = ± ιMulti k n (w ∘ σ)
  let pU₀ : Set.powersetCard (Fin n) U₀.card := Set.powersetCard.ofCard rfl
  let pU₀c : Set.powersetCard (Fin n) U₀ᶜ.card := Set.powersetCard.ofCard rfl
  have hdisj_u : Disjoint U₀ U₀ᶜ := disjoint_compl_right
  have hmul_u := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k w pU₀ pU₀c hdisj_u
  change mw U₀ * mw U₀ᶜ = _ at hmul_u
  rw [hmul_u, mul_smul_comm, mul_smul_comm, Units.smul_def, map_zsmul] at heval1
  have heval2 : formEval τ (R * (S * ExteriorAlgebra.ιMulti_family k (U₀.card + U₀ᶜ.card) w
      (Set.powersetCard.disjUnion (s := pU₀) (t := pU₀c) hdisj_u))) = 0 := by
    rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := pU₀) (t := pU₀c) hdisj_u).sign
      with hs | hs
    · simpa [hs] using heval1
    · simpa [hs] using heval1
  have hcard_sum : U₀.card + U₀ᶜ.card = n := by simp
  let γ : D [⋀^Fin n]→ₗ[k] k :=
    AlternatingMap.curryLeft
      (AlternatingMap.curryLeft
        (AlternatingMap.curryLeft (AlternatingMap.curryLeft τ a₁) b₁) a₂) b₂
  have hγ_eval : ∀ (m : ℕ) (hm : m = n) (P : Set.powersetCard (Fin n) m),
      formEval τ (R * (S * ExteriorAlgebra.ιMulti_family k m w P)) = 0 →
      γ w = 0 := by
    intro m hm P h0
    subst hm
    rw [ExteriorAlgebra.ιMulti_family] at h0
    have reassoc : R * (S * ExteriorAlgebra.ιMulti k m
        (w ∘ Set.powersetCard.ofFinEmbEquiv.symm P)) =
        ExteriorAlgebra.ι k a₁ * (ExteriorAlgebra.ι k b₁ *
          (ExteriorAlgebra.ι k a₂ * (ExteriorAlgebra.ι k b₂ *
            ExteriorAlgebra.ιMulti k m (w ∘ Set.powersetCard.ofFinEmbEquiv.symm P)))) := by
      simp [R, S, mul_assoc]
    rw [reassoc, formEval_ι_mul, formEval_ι_mul, formEval_ι_mul, formEval_ι_mul,
        formEval_ιMulti] at h0
    change γ (w ∘ Set.powersetCard.ofFinEmbEquiv.symm P) = 0 at h0
    let g_emb : Fin m → Fin m := Set.powersetCard.ofFinEmbEquiv.symm P
    have hg_bij : Function.Bijective g_emb :=
      (Fintype.bijective_iff_injective_and_card g_emb).mpr
        ⟨(Set.powersetCard.ofFinEmbEquiv.symm P).injective, rfl⟩
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g_emb hg_bij
    change γ (w ∘ σ) = 0 at h0
    rw [γ.map_perm] at h0
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [Units.smul_def, hs] using h0
    · simpa [Units.smul_def, hs] using h0
  exact hγ_eval (U₀.card + U₀ᶜ.card) hcard_sum _ heval2

private theorem curryLeft_wedgeLinearForms_cons_of_zero {V : Type*} [AddCommGroup V] [Module k V]
    {l : ℕ} (ψ : V →ₗ[k] k) (φ : Fin l → (V →ₗ[k] k)) (v₀ : V)
    (hφ0 : ∀ j : Fin l, φ j v₀ = 0) :
    AlternatingMap.curryLeft (wedgeLinearForms (Fin.cons ψ φ)) v₀ =
      (ψ v₀) • wedgeLinearForms φ := by
  ext w
  let M : Matrix (Fin (l + 1)) (Fin (l + 1)) k :=
    Matrix.of fun r col =>
      ((Fin.cons ψ φ : Fin (l + 1) → (V →ₗ[k] k)) col) ((Fin.cons v₀ w : Fin (l + 1) → V) r)
  change M.det = ψ v₀ * (wedgeLinearForms φ) w
  rw [Matrix.det_succ_row_zero]
  have hother : ∀ col ∈ (Finset.univ : Finset (Fin (l + 1))), col ≠ 0 →
      (-1 : k) ^ (col : ℕ) * M 0 col * (M.submatrix Fin.succ col.succAbove).det = 0 := by
    intro col _ hne
    refine Fin.cases (fun h => absurd rfl h) (fun j _ => ?_) col hne
    have hM0 : M 0 j.succ = φ j v₀ := rfl
    rw [hM0, hφ0 j, mul_zero, zero_mul]
  rw [Finset.sum_eq_single (0 : Fin (l + 1)) hother (fun h => absurd (Finset.mem_univ _) h)]
  have hsub : M.submatrix Fin.succ (0 : Fin (l + 1)).succAbove =
      Matrix.of fun r col => φ col (w r) := by
    ext r col; rfl
  simp only [Fin.val_zero, pow_zero, one_mul, hsub]
  rfl

private theorem wedgeLinearForms_cons_eq_zero_of_two_zero {V : Type*} [AddCommGroup V]
    [Module k V] {l : ℕ} (ψ : V →ₗ[k] k) (φ : Fin l → (V →ₗ[k] k))
    (v : Fin (l + 1) → V) {r₁ r₂ : Fin (l + 1)} (hr : r₁ ≠ r₂)
    (h1 : ∀ j : Fin l, φ j (v r₁) = 0) (h2 : ∀ j : Fin l, φ j (v r₂) = 0) :
    (wedgeLinearForms (Fin.cons ψ φ)) v = 0 := by
  let L : V →ₗ[k] (Fin (l + 1) → k) := LinearMap.pi (Fin.cons ψ φ : Fin (l + 1) → (V →ₗ[k] k))
  change Matrix.detRowAlternating (L ∘ v) = 0
  by_cases hψ1 : ψ (v r₁) = 0
  · have hLv1 : (L ∘ v) r₁ = 0 := by
      ext col
      refine Fin.cases (by simp [L, hψ1]) (fun j => by simp [L, h1 j]) col
    exact Matrix.detRowAlternating.map_coord_zero r₁ hLv1
  · have hprop : (L ∘ v) r₂ = (ψ (v r₂) * (ψ (v r₁))⁻¹) • (L ∘ v) r₁ := by
      ext col
      refine Fin.cases ?_ (fun j => by simp [L, h1 j, h2 j]) col
      simp only [Function.comp_apply, L, LinearMap.pi_apply, Fin.cons_zero,
        Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ hψ1, mul_one]
    have hupd : L ∘ v = Function.update (L ∘ v) r₂ ((ψ (v r₂) * (ψ (v r₁))⁻¹) • (L ∘ v) r₁) := by
      funext r
      by_cases hr2 : r = r₂
      · subst hr2; simp; exact hprop
      · simp [Function.update_of_ne hr2]
    rw [hupd, Matrix.detRowAlternating.map_update_smul]
    have heq_12 : Function.update (L ∘ v) r₂ ((L ∘ v) r₁) r₁ =
        Function.update (L ∘ v) r₂ ((L ∘ v) r₁) r₂ := by
      simp [Function.update_of_ne hr]
    rw [Matrix.detRowAlternating.map_eq_zero_of_eq _ heq_12 hr, smul_zero]

private theorem lift_two_volumes_from_quotient
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D]
    {n b' dZ : ℕ} (hb' : 5 ≤ b') (hdZ_pos : 1 ≤ dZ) (hdZ_le : dZ ≤ 2)
    (τ : D [⋀^Fin (n + 4)]→ₗ[k] k) (heff : IsEffective τ)
    (hsmall : Module.finrank k (SingleFormAlgebra τ) < 2 ^ (n + 5))
    (x : D)
    (hZ_dim : Module.finrank k (contractionKer (AlternatingMap.curryLeft τ x)) = dZ)
    (hZ_iso : IsIsotropic τ (contractionKer (AlternatingMap.curryLeft τ x)))
    (hD'_dim : Module.finrank k (D ⧸ contractionKer (AlternatingMap.curryLeft τ x)) =
      (n + 3) + b')
    (σ : (D ⧸ contractionKer (AlternatingMap.curryLeft τ x)) →ₗ[k] D)
    (hσ : (contractionKer (AlternatingMap.curryLeft τ x)).mkQ.comp σ = LinearMap.id)
    (bZ : Module.Basis (Fin dZ) k (contractionKer (AlternatingMap.curryLeft τ x)))
    (hbZ0 : (bZ ⟨0, hdZ_pos⟩).1 = x)
    (ω₁' ω₂' : (D ⧸ contractionKer (AlternatingMap.curryLeft τ x)) [⋀^Fin (n + 3)]→ₗ[k] k)
    (hvol₁' : IsVolumeForm ω₁') (hvol₂' : IsVolumeForm ω₂')
    (hker_disj' : contractionKer ω₁' ⊓ contractionKer ω₂' = ⊥)
    (hα_eq : (AlternatingMap.curryLeft τ x).compLinearMap σ = ω₁' + ω₂')
    (ψ₁₀ ψ₂₀ : D →ₗ[k] k)
    (hψ₁_σ : ∀ u', ψ₁₀ (σ u') = 0) (hψ₂_σ : ∀ u', ψ₂₀ (σ u') = 0)
    (hψ₁_x : ψ₁₀ x = 1) (hψ₂_x : ψ₂₀ x = 1)
    (hZ_curry : ∀ z ∈ contractionKer (AlternatingMap.curryLeft τ x),
      AlternatingMap.curryLeft τ z =
        ψ₁₀ z • ω₁'.compLinearMap (contractionKer (AlternatingMap.curryLeft τ x)).mkQ +
        ψ₂₀ z • ω₂'.compLinearMap (contractionKer (AlternatingMap.curryLeft τ x)).mkQ) :
    ∃ ω₁ ω₂ : D [⋀^Fin (n + 4)]→ₗ[k] k,
      IsVolumeForm ω₁ ∧ IsVolumeForm ω₂ ∧
      τ = ω₁ + ω₂ ∧
      contractionKer ω₁ ⊓ contractionKer ω₂ = ⊥ := by
  let Z := contractionKer (AlternatingMap.curryLeft τ x)
  let π := Z.mkQ
  have hπσ : ∀ u', π (σ u') = u' := fun u' => LinearMap.congr_fun hσ u'
  let l := n + 3
  have hl1 : 1 ≤ l := by omega
  obtain ⟨_, hdimAlg_α⟩ := descend_singleForm (AlternatingMap.curryLeft τ x) σ hσ
  obtain ⟨hbl, hα_ge⟩ := finrank_singleFormAlgebra_two_volumes_ge hl1 (by omega) hD'_dim
    ((AlternatingMap.curryLeft τ x).compLinearMap σ) ω₁' ω₂' hvol₁' hvol₂' hker_disj' hα_eq
  rw [hdimAlg_α] at hα_ge
  obtain ⟨_, e, heA, heB, hω₁_AC_ne, hω₂_BC_ne⟩ :=
    exists_adapted_basis_two_volumes hl1 (by omega) hD'_dim ω₁' ω₂' hvol₁' hvol₂' hker_disj'
  -- Build adapted basis E_D : Basis (Fin N) k D from bZ and σ(e)
  have hZ_compl : IsCompl Z (LinearMap.range σ) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      rintro w ⟨hwZ, u', rfl⟩
      have hπ0 : π (σ u') = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hwZ
      have hπ1 : π (σ u') = u' := hπσ u'
      rw [hπ1] at hπ0
      rw [hπ0, map_zero]; exact Submodule.zero_mem _
    · rw [codisjoint_iff_le_sup]
      intro w _
      have hwZ : w - σ (π w) ∈ Z := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change π (w - σ (π w)) = 0
        rw [map_sub, hπσ (π w), sub_self]
      have hw_eq : w = (w - σ (π w)) + σ (π w) := by abel
      rw [hw_eq]
      exact Submodule.add_mem_sup hwZ ⟨π w, rfl⟩
  let bSigma : Module.Basis (Fin (l + b')) k (LinearMap.range σ) :=
    e.map { toFun := fun u' => ⟨σ u', ⟨u', rfl⟩⟩
            invFun := fun w => π w.1
            left_inv := fun u' => hπσ u'
            right_inv := fun ⟨_, u', rfl⟩ =>
              Subtype.ext (congrArg σ (hπσ u'))
            map_add' := fun u₁ u₂ => Subtype.ext (map_add σ u₁ u₂)
            map_smul' := fun c u' => Subtype.ext (map_smul σ c u') }
  let N := dZ + (l + b')
  let E_D : Module.Basis (Fin N) k D := basisOfIsCompl hZ_compl bZ bSigma
  have hED_Z : ∀ idx : Fin N, (h : idx.1 < dZ) → E_D idx = (bZ ⟨idx.1, h⟩).1 := by
    intro idx h
    have hc : idx = Fin.castAdd (l + b') ⟨idx.1, h⟩ := Fin.ext rfl
    calc E_D idx = E_D (Fin.castAdd (l + b') ⟨idx.1, h⟩) := congrArg E_D hc
      _ = (bZ ⟨idx.1, h⟩).1 := by rw [basisOfIsCompl_castAdd]
  have hED_S : ∀ j : Fin (l + b'), E_D (Fin.natAdd dZ j) = σ (e j) := by
    intro j
    rw [basisOfIsCompl_natAdd]
    rfl
  have hED_S_val : ∀ (idx : Fin N) (h : dZ ≤ idx.1),
      E_D idx = σ (e ⟨idx.1 - dZ, by omega⟩) := by
    intro idx h
    have hc : idx = Fin.natAdd dZ ⟨idx.1 - dZ, by omega⟩ := Fin.ext (by dsimp; omega)
    calc E_D idx = E_D (Fin.natAdd dZ ⟨idx.1 - dZ, by omega⟩) := congrArg E_D hc
      _ = σ (e ⟨idx.1 - dZ, by omega⟩) := hED_S ⟨idx.1 - dZ, by omega⟩
  have hπ_ED_S : ∀ (idx : Fin N) (h : dZ ≤ idx.1),
      π (E_D idx) = e ⟨idx.1 - dZ, by omega⟩ := by
    intro idx h
    rw [hED_S_val idx h]
    exact LinearMap.congr_fun hσ _
  -- Canonical tuples for setA ∪ setC and setB ∪ setC in D' and D
  let acIdxD' : Fin l → Fin (l + b') := fun j =>
    if j.1 < b' then ⟨j.1, by omega⟩ else ⟨b' + j.1, by omega⟩
  let bcIdxD' : Fin l → Fin (l + b') := fun j => ⟨b' + j.1, by omega⟩
  have hac_inj : Function.Injective acIdxD' := by
    intro j₁ j₂ h
    have hv := congrArg (Fin.val : Fin (l + b') → ℕ) h
    by_cases h1 : j₁.1 < b' <;> by_cases h2 : j₂.1 < b' <;>
      simp [acIdxD', h1, h2] at hv <;> exact Fin.ext (by omega)
  have hbc_inj : Function.Injective bcIdxD' := by
    intro j₁ j₂ h
    have hv := congrArg (Fin.val : Fin (l + b') → ℕ) h
    dsimp [bcIdxD'] at hv
    exact Fin.ext (by omega)
  have hac_img : Finset.univ.image acIdxD' =
      Finset.univ.filter (fun i : Fin (l + b') => i.1 < b') ∪
      Finset.univ.filter (fun i : Fin (l + b') => 2 * b' ≤ i.1) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.1 < b'
      · left; simp [acIdxD', hj]
      · right; simp [acIdxD', hj]; omega
    · rintro (hi1 | hi2)
      · exact ⟨⟨i.1, by omega⟩, by simp [acIdxD', hi1]⟩
      · have hnot : ¬ ((i.1 - b') < b') := by omega
        exact ⟨⟨i.1 - b', by omega⟩, Fin.ext (by simp [acIdxD', hnot]; omega)⟩
  have hbc_img : Finset.univ.image bcIdxD' =
      Finset.univ.filter (fun i : Fin (l + b') => b' ≤ i.1 ∧ i.1 < 2 * b') ∪
      Finset.univ.filter (fun i : Fin (l + b') => 2 * b' ≤ i.1) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩; dsimp [bcIdxD']; omega
    · intro hi
      have hge : b' ≤ i.1 := by omega
      exact ⟨⟨i.1 - b', by omega⟩, Fin.ext (by dsimp [bcIdxD']; omega)⟩
  have hω₁_ac_ne : ω₁' (e ∘ acIdxD') ≠ 0 :=
    (formEval_exteriorBasis_eq_apply_of_image e ω₁' acIdxD' hac_inj hac_img).mp hω₁_AC_ne
  have hω₂_bc_ne : ω₂' (e ∘ bcIdxD') ≠ 0 :=
    (formEval_exteriorBasis_eq_apply_of_image e ω₂' bcIdxD' hbc_inj hbc_img).mp hω₂_BC_ne
  let acTupleD : Fin l → D := fun j => E_D (Fin.natAdd dZ (acIdxD' j))
  let bcTupleD : Fin l → D := fun j => E_D (Fin.natAdd dZ (bcIdxD' j))
  have hπ_acTuple : π ∘ acTupleD = e ∘ acIdxD' := by
    funext j; simp only [Function.comp_apply, acTupleD, hED_S]
    exact LinearMap.congr_fun hσ _
  have hπ_bcTuple : π ∘ bcTupleD = e ∘ bcIdxD' := by
    funext j; simp only [Function.comp_apply, bcTupleD, hED_S]
    exact LinearMap.congr_fun hσ _
  -- Decompose ω₁' = wedgeLinearForms φ₁', ω₂' = wedgeLinearForms φ₂'
  obtain ⟨hω₁'_ne, φ₁', hω₁'_eq⟩ := hvol₁'
  obtain ⟨hω₂'_ne, φ₂', hω₂'_eq⟩ := hvol₂'
  obtain ⟨_, hker_φ₁'⟩ := wedgeLinearForms_pi_surj_and_ker φ₁' (hω₁'_eq ▸ hω₁'_ne)
  obtain ⟨_, hker_φ₂'⟩ := wedgeLinearForms_pi_surj_and_ker φ₂' (hω₂'_eq ▸ hω₂'_ne)
  have hφ₁'_zero_of_ker : ∀ {u' : D ⧸ Z}, u' ∈ contractionKer ω₁' → ∀ j : Fin l, φ₁' j u' = 0 := by
    intro u' hu' j
    rw [hω₁'_eq, ← hker_φ₁', LinearMap.mem_ker] at hu'
    exact congrFun hu' j
  have hφ₂'_zero_of_ker : ∀ {u' : D ⧸ Z}, u' ∈ contractionKer ω₂' → ∀ j : Fin l, φ₂' j u' = 0 := by
    intro u' hu' j
    rw [hω₂'_eq, ← hker_φ₂', LinearMap.mem_ker] at hu'
    exact congrFun hu' j
  -- Define u_lin (supported on B-block of E_D) and v_lin (supported on A-block of E_D)
  classical
  let u_coeff : Fin N → k := fun idx =>
    if dZ + b' ≤ idx.1 ∧ idx.1 < dZ + 2 * b' then
      (ω₁' (e ∘ acIdxD'))⁻¹ * τ (Fin.cons (E_D idx) acTupleD)
    else 0
  let v_coeff : Fin N → k := fun idx =>
    if dZ ≤ idx.1 ∧ idx.1 < dZ + b' then
      (ω₂' (e ∘ bcIdxD'))⁻¹ * τ (Fin.cons (E_D idx) bcTupleD)
    else 0
  let u_lin : D →ₗ[k] k := E_D.constr k u_coeff
  let v_lin : D →ₗ[k] k := E_D.constr k v_coeff
  have hu_on_ED : ∀ idx : Fin N, u_lin (E_D idx) = u_coeff idx := E_D.constr_basis k u_coeff
  have hv_on_ED : ∀ idx : Fin N, v_lin (E_D idx) = v_coeff idx := E_D.constr_basis k v_coeff
  have hu_on_Z : ∀ z ∈ Z, u_lin z = 0 := by
    intro z hz
    have hrep := bZ.sum_repr ⟨z, hz⟩
    have hz_sum : z = ∑ i : Fin dZ, bZ.repr ⟨z, hz⟩ i • E_D (Fin.castAdd (l + b') i) := by
      have h1 := congrArg (fun u : Z => u.1) hrep
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      conv_lhs => rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [basisOfIsCompl_castAdd]
    rw [hz_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, hu_on_ED]
    have hnot : ¬ (dZ + b' ≤ (Fin.castAdd (l + b') i).1 ∧
        (Fin.castAdd (l + b') i).1 < dZ + 2 * b') := by
      simp only [Fin.val_castAdd]; omega
    dsimp only [u_coeff]
    rw [if_neg hnot, smul_zero]
  have hv_on_Z : ∀ z ∈ Z, v_lin z = 0 := by
    intro z hz
    have hrep := bZ.sum_repr ⟨z, hz⟩
    have hz_sum : z = ∑ i : Fin dZ, bZ.repr ⟨z, hz⟩ i • E_D (Fin.castAdd (l + b') i) := by
      have h1 := congrArg (fun u : Z => u.1) hrep
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      conv_lhs => rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [basisOfIsCompl_castAdd]
    rw [hz_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, hv_on_ED]
    have hnot : ¬ (dZ ≤ (Fin.castAdd (l + b') i).1 ∧
        (Fin.castAdd (l + b') i).1 < dZ + b') := by
      simp only [Fin.val_castAdd]; omega
    dsimp only [v_coeff]
    rw [if_neg hnot, smul_zero]
  let Φ₁ : Fin (l + 1) → (D →ₗ[k] k) := Fin.cons (ψ₁₀ + u_lin) (fun j => (φ₁' j).comp π)
  let Φ₂ : Fin (l + 1) → (D →ₗ[k] k) := Fin.cons (ψ₂₀ + v_lin) (fun j => (φ₂' j).comp π)
  let ω₁ : D [⋀^Fin (n + 4)]→ₗ[k] k := wedgeLinearForms Φ₁
  let ω₂ : D [⋀^Fin (n + 4)]→ₗ[k] k := wedgeLinearForms Φ₂
  have hpull_ω₁' : wedgeLinearForms (fun j : Fin l => (φ₁' j).comp π) =
      ω₁'.compLinearMap π := by
    rw [hω₁'_eq]; ext w; rfl
  have hpull_ω₂' : wedgeLinearForms (fun j : Fin l => (φ₂' j).comp π) =
      ω₂'.compLinearMap π := by
    rw [hω₂'_eq]; ext w; rfl
  have hcurry_Z_ω₁ : ∀ z ∈ Z,
      AlternatingMap.curryLeft ω₁ z = ψ₁₀ z • ω₁'.compLinearMap π := by
    intro z hz
    have hπz : π z = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hz
    rw [curryLeft_wedgeLinearForms_cons_of_zero (ψ₁₀ + u_lin) _ z
        (fun j => by simp [hπz]),
        LinearMap.add_apply, hu_on_Z z hz, add_zero, hpull_ω₁']
  have hcurry_Z_ω₂ : ∀ z ∈ Z,
      AlternatingMap.curryLeft ω₂ z = ψ₂₀ z • ω₂'.compLinearMap π := by
    intro z hz
    have hπz : π z = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hz
    rw [curryLeft_wedgeLinearForms_cons_of_zero (ψ₂₀ + v_lin) _ z
        (fun j => by simp [hπz]),
        LinearMap.add_apply, hv_on_Z z hz, add_zero, hpull_ω₂']
  -- Both ω₁ and ω₂ are nonzero volume forms (testing curryLeft at x ∈ Z)
  have hxZ : x ∈ Z := by
    rw [← hbZ0]; exact (bZ ⟨0, hdZ_pos⟩).2
  have hvol₁ : IsVolumeForm ω₁ := by
    refine ⟨?_, Φ₁, rfl⟩
    intro h0
    have hc := hcurry_Z_ω₁ x hxZ
    rw [h0, hψ₁_x, one_smul] at hc
    have hval := congrFun (congrArg DFunLike.coe hc.symm) acTupleD
    change ω₁' (π ∘ acTupleD) = 0 at hval
    rw [hπ_acTuple] at hval
    exact hω₁_ac_ne hval
  have hvol₂ : IsVolumeForm ω₂ := by
    refine ⟨?_, Φ₂, rfl⟩
    intro h0
    have hc := hcurry_Z_ω₂ x hxZ
    rw [h0, hψ₂_x, one_smul] at hc
    have hval := congrFun (congrArg DFunLike.coe hc.symm) bcTupleD
    change ω₂' (π ∘ bcTupleD) = 0 at hval
    rw [hπ_bcTuple] at hval
    exact hω₂_bc_ne hval
  -- Quadratic relation membership: for a in A-block and b in B-block, ι a * ι b ∈ I(curryLeft τ x)
  have hpull_α : ((AlternatingMap.curryLeft τ x).compLinearMap σ).compLinearMap π =
      AlternatingMap.curryLeft τ x :=
    desc_pull_eq_of_le_contractionKer σ hσ (le_refl Z)
  have hquad_AB : ∀ (ia ib : Fin N),
      (dZ ≤ ia.1 ∧ ia.1 < dZ + b') →
      (dZ + b' ≤ ib.1 ∧ ib.1 < dZ + 2 * b') →
      ExteriorAlgebra.ι k (E_D ia) * ExteriorAlgebra.ι k (E_D ib) ∈
        formIdealSubmodule (Submodule.span k ({AlternatingMap.curryLeft τ x} : Set _)) := by
    intro ia ib hia hib
    rw [mem_formIdealSubmodule_singleton]
    intro y
    rw [← hpull_α, hα_eq]
    change formEval ((ω₁' + ω₂').compLinearMap π)
      (ExteriorAlgebra.ι k (E_D ia) * ExteriorAlgebra.ι k (E_D ib) * y) = 0
    rw [formEval_compLinearMap, formEval_add, map_mul (ExteriorAlgebra.map π),
        map_mul (ExteriorAlgebra.map π), ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
    have hπa_A : π (E_D ia) ∈ contractionKer ω₂' := by
      rw [hπ_ED_S ia hia.1]; exact heA _ (by dsimp; omega)
    have hπb_B : π (E_D ib) ∈ contractionKer ω₁' := by
      rw [hπ_ED_S ib (by omega)]; exact heB _ (by dsimp; omega)
    have h2 : formEval ω₂' (ExteriorAlgebra.ι k (π (E_D ia)) *
        ExteriorAlgebra.ι k (π (E_D ib)) * ExteriorAlgebra.map π y) = 0 := by
      rw [mul_assoc]; exact hπa_A _
    have h1 : formEval ω₁' (ExteriorAlgebra.ι k (π (E_D ia)) *
        ExteriorAlgebra.ι k (π (E_D ib)) * ExteriorAlgebra.map π y) = 0 := by
      have hanti := ι_mul_mem_exteriorPower_anticomm (π (E_D ia))
        (ι_mem_exteriorPower_one (k := k) (π (E_D ib)))
      rw [hanti, pow_one, neg_zsmul, one_zsmul, neg_mul, map_neg, mul_assoc, hπb_B _, neg_zero]
    rw [h1, h2, add_zero]
  -- Prove τ = ω₁ + ω₂ by evaluating τ - (ω₁ + ω₂) on injective basis tuples E_D ∘ f
  have hτ_eq : τ = ω₁ + ω₂ := by
    suffices hδ0 : τ - (ω₁ + ω₂) = 0 from sub_eq_zero.mp hδ0
    by_contra hne
    obtain ⟨f, hf⟩ := exists_basis_tuple_ne_zero E_D hne
    have hfinj : Function.Injective f := fun r₁ r₂ hr => by
      by_contra hne_r
      exact hf ((τ - (ω₁ + ω₂)).map_eq_zero_of_eq (E_D ∘ f)
        (show E_D (f r₁) = E_D (f r₂) by rw [hr]) hne_r)
    apply hf
    change τ (E_D ∘ f) - (ω₁ (E_D ∘ f) + ω₂ (E_D ∘ f)) = 0
    suffices heq : τ (E_D ∘ f) = ω₁ (E_D ∘ f) + ω₂ (E_D ∘ f) by rw [heq, sub_self]
    let v : Fin (l + 1) → D := E_D ∘ f
    let SZ : Finset (Fin (l + 1)) := Finset.univ.filter (fun r => (f r).1 < dZ)
    let SA : Finset (Fin (l + 1)) :=
      Finset.univ.filter (fun r => dZ ≤ (f r).1 ∧ (f r).1 < dZ + b')
    let SB : Finset (Fin (l + 1)) :=
      Finset.univ.filter (fun r => dZ + b' ≤ (f r).1 ∧ (f r).1 < dZ + 2 * b')
    let SC : Finset (Fin (l + 1)) :=
      Finset.univ.filter (fun r => dZ + 2 * b' ≤ (f r).1)
    have hdisj_ZA : Disjoint SZ SA := by rw [Finset.disjoint_filter]; intro r _ _ _; omega
    have hdisj_ZB : Disjoint SZ SB := by rw [Finset.disjoint_filter]; intro r _ _ _; omega
    have hdisj_ZC : Disjoint SZ SC := by rw [Finset.disjoint_filter]; intro r _ _ _; omega
    have hdisj_AB : Disjoint SA SB := by rw [Finset.disjoint_filter]; intro r _ _ _; omega
    have hdisj_AC : Disjoint SA SC := by rw [Finset.disjoint_filter]; intro r _ _ _; omega
    have hdisj_BC : Disjoint SB SC := by rw [Finset.disjoint_filter]; intro r _ _ _; omega
    have hunion_all : SZ ∪ SA ∪ SB ∪ SC = Finset.univ := by
      ext r; simp only [Finset.mem_union, SZ, SA, SB, SC, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]; omega
    have hsum_cards : SZ.card + SA.card + SB.card + SC.card = l + 1 := by
      have h1 : (SZ ∪ SA ∪ SB ∪ SC).card = l + 1 := by
        rw [hunion_all, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint
            (Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr ⟨hdisj_ZC, hdisj_AC⟩, hdisj_BC⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ZB, hdisj_AB⟩),
          Finset.card_union_of_disjoint hdisj_ZA] at h1
      exact h1
    have hSA_le : SA.card ≤ b' := by
      let toA : { r // r ∈ SA } → Fin b' := fun r =>
        ⟨(f r.1).1 - dZ, by have := (Finset.mem_filter.mp r.2).2; omega⟩
      have hle : (SA.attach.image toA).card ≤ (Finset.univ : Finset (Fin b')).card :=
        Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have himg : (SA.attach.image toA).card = SA.attach.card := by
        refine Finset.card_image_of_injOn fun r₁ _ r₂ _ h => ?_
        have b1 := (Finset.mem_filter.mp r₁.2).2
        have b2 := (Finset.mem_filter.mp r₂.2).2
        have hv := congrArg (Fin.val : Fin b' → ℕ) h; dsimp [toA] at hv
        exact Subtype.ext (hfinj (Fin.ext (by omega)))
      rw [himg, Finset.card_attach] at hle
      exact hle
    have hSB_le : SB.card ≤ b' := by
      let toB : { r // r ∈ SB } → Fin b' := fun r =>
        ⟨(f r.1).1 - (dZ + b'), by have := (Finset.mem_filter.mp r.2).2; omega⟩
      have hle : (SB.attach.image toB).card ≤ (Finset.univ : Finset (Fin b')).card :=
        Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have himg : (SB.attach.image toB).card = SB.attach.card := by
        refine Finset.card_image_of_injOn fun r₁ _ r₂ _ h => ?_
        have b1 := (Finset.mem_filter.mp r₁.2).2
        have b2 := (Finset.mem_filter.mp r₂.2).2
        have hv := congrArg (Fin.val : Fin b' → ℕ) h; dsimp [toB] at hv
        exact Subtype.ext (hfinj (Fin.ext (by omega)))
      rw [himg, Finset.card_attach] at hle
      exact hle
    have hSC_le : SC.card ≤ l - b' := by
      let toC : { r // r ∈ SC } → Fin (l - b') := fun r =>
        ⟨(f r.1).1 - (dZ + 2 * b'), by
          have hge : dZ + 2 * b' ≤ (f r.1).1 := (Finset.mem_filter.mp r.2).2
          have hlt : (f r.1).1 < dZ + (l + b') := (f r.1).2
          omega⟩
      have hle : (SC.attach.image toC).card ≤ (Finset.univ : Finset (Fin (l - b'))).card :=
        Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have himg : (SC.attach.image toC).card = SC.attach.card := by
        refine Finset.card_image_of_injOn fun r₁ _ r₂ _ h => ?_
        have b1 : dZ + 2 * b' ≤ (f r₁.1).1 := (Finset.mem_filter.mp r₁.2).2
        have b2 : dZ + 2 * b' ≤ (f r₂.1).1 := (Finset.mem_filter.mp r₂.2).2
        have hv := congrArg (Fin.val : Fin (l - b') → ℕ) h; dsimp [toC] at hv
        exact Subtype.ext (hfinj (Fin.ext (by omega)))
      rw [himg, Finset.card_attach] at hle
      exact hle
    -- Split by SZ.card: ≥ 2, = 1, or = 0
    by_cases hSZ2 : 2 ≤ SZ.card
    · obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < SZ.card)
      have hz₁ : v r₁ ∈ Z := by
        rw [show v r₁ = E_D (f r₁) from rfl, hED_Z (f r₁) (Finset.mem_filter.mp hr₁).2]
        exact (bZ _).2
      have hz₂ : v r₂ ∈ Z := by
        rw [show v r₂ = E_D (f r₂) from rfl, hED_Z (f r₂) (Finset.mem_filter.mp hr₂).2]
        exact (bZ _).2
      have hπ1 : π (v r₁) = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hz₁
      have hπ2 : π (v r₂) = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hz₂
      have hω₁0 : ω₁ v = 0 :=
        wedgeLinearForms_cons_eq_zero_of_two_zero (ψ₁₀ + u_lin) _ v hr12
          (fun j => by simp [hπ1]) (fun j => by simp [hπ2])
      have hω₂0 : ω₂ v = 0 :=
        wedgeLinearForms_cons_eq_zero_of_two_zero (ψ₂₀ + v_lin) _ v hr12
          (fun j => by simp [hπ1]) (fun j => by simp [hπ2])
      obtain ⟨s₂, hs₂⟩ := Fin.exists_succAbove_eq hr12.symm
      have hτ0 : τ v = 0 := by
        rw [alternating_apply_eq_cons_succAbove τ v r₁]
        change (-1 : k) ^ (r₁ : ℕ) * (AlternatingMap.curryLeft τ (v r₁)) (v ∘ r₁.succAbove) = 0
        rw [alternating_apply_eq_cons_succAbove (AlternatingMap.curryLeft τ (v r₁))
            (v ∘ r₁.succAbove) s₂]
        have hvs₂ : (v ∘ r₁.succAbove) s₂ = v r₂ := by simp [hs₂]
        have hcur0 : AlternatingMap.curryLeft (AlternatingMap.curryLeft τ (v r₁)) (v r₂) = 0 :=
          (isIsotropic_iff_curryLeft₂ τ Z).mp hZ_iso (v r₁) hz₁ (v r₂) hz₂
        change (-1 : k) ^ (r₁ : ℕ) * ((-1 : k) ^ (s₂ : ℕ) *
          (AlternatingMap.curryLeft (AlternatingMap.curryLeft τ (v r₁))
            ((v ∘ r₁.succAbove) s₂)) ((v ∘ r₁.succAbove) ∘ s₂.succAbove)) = 0
        rw [hvs₂, hcur0]
        simp
      rw [hτ0, hω₁0, hω₂0, add_zero]
    · by_cases hSZ1 : SZ.card = 1
      · obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hSZ1
        have hr₀ : r₀ ∈ SZ := hr₀_eq ▸ Finset.mem_singleton_self r₀
        have hz₀ : v r₀ ∈ Z := by
          rw [show v r₀ = E_D (f r₀) from rfl, hED_Z (f r₀) (Finset.mem_filter.mp hr₀).2]
          exact (bZ _).2
        rw [alternating_apply_eq_cons_succAbove τ v r₀,
            alternating_apply_eq_cons_succAbove ω₁ v r₀,
            alternating_apply_eq_cons_succAbove ω₂ v r₀]
        change (-1 : k) ^ (r₀ : ℕ) * (AlternatingMap.curryLeft τ (v r₀)) (v ∘ r₀.succAbove) =
          (-1 : k) ^ (r₀ : ℕ) * (AlternatingMap.curryLeft ω₁ (v r₀)) (v ∘ r₀.succAbove) +
          (-1 : k) ^ (r₀ : ℕ) * (AlternatingMap.curryLeft ω₂ (v r₀)) (v ∘ r₀.succAbove)
        rw [hZ_curry (v r₀) hz₀, hcurry_Z_ω₁ (v r₀) hz₀, hcurry_Z_ω₂ (v r₀) hz₀]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      · -- Case SZ.card = 0
        have hSZ0 : SZ.card = 0 := by omega
        have hSA_pos : 1 ≤ SA.card := by omega
        have hSB_pos : 1 ≤ SB.card := by omega
        by_cases hAB2 : 2 ≤ SA.card ∧ 2 ≤ SB.card
        · obtain ⟨ra1, hra1, ra2, hra2, hra12⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < SA.card)
          obtain ⟨rb1, hrb1, rb2, hrb2, hrb12⟩ :=
            Finset.one_lt_card.mp (by omega : 1 < SB.card)
          have hπ_b1 : π (v rb1) ∈ contractionKer ω₁' := by
            have hb := (Finset.mem_filter.mp hrb1).2
            rw [show v rb1 = E_D (f rb1) from rfl, hπ_ED_S (f rb1) (by omega)]
            exact heB _ (by dsimp; omega)
          have hπ_b2 : π (v rb2) ∈ contractionKer ω₁' := by
            have hb := (Finset.mem_filter.mp hrb2).2
            rw [show v rb2 = E_D (f rb2) from rfl, hπ_ED_S (f rb2) (by omega)]
            exact heB _ (by dsimp; omega)
          have hπ_a1 : π (v ra1) ∈ contractionKer ω₂' := by
            have ha := (Finset.mem_filter.mp hra1).2
            rw [show v ra1 = E_D (f ra1) from rfl, hπ_ED_S (f ra1) ha.1]
            exact heA _ (by dsimp; omega)
          have hπ_a2 : π (v ra2) ∈ contractionKer ω₂' := by
            have ha := (Finset.mem_filter.mp hra2).2
            rw [show v ra2 = E_D (f ra2) from rfl, hπ_ED_S (f ra2) ha.1]
            exact heA _ (by dsimp; omega)
          have hω₁0 : ω₁ v = 0 :=
            wedgeLinearForms_cons_eq_zero_of_two_zero (ψ₁₀ + u_lin) _ v hrb12
              (fun j => hφ₁'_zero_of_ker hπ_b1 j) (fun j => hφ₁'_zero_of_ker hπ_b2 j)
          have hω₂0 : ω₂ v = 0 :=
            wedgeLinearForms_cons_eq_zero_of_two_zero (ψ₂₀ + v_lin) _ v hra12
              (fun j => hφ₂'_zero_of_ker hπ_a1 j) (fun j => hφ₂'_zero_of_ker hπ_a2 j)
          -- Pull ra1, rb1, ra2, rb2 to the front of τ v
          have hab11 : rb1 ≠ ra1 := fun h => Finset.disjoint_left.mp hdisj_AB hra1 (h ▸ hrb1)
          have hab21 : rb2 ≠ ra1 := fun h => Finset.disjoint_left.mp hdisj_AB hra1 (h ▸ hrb2)
          have hab12 : ra2 ≠ rb1 := fun h => Finset.disjoint_left.mp hdisj_AB (h ▸ hra2) hrb1
          have hab22 : rb2 ≠ ra2 := fun h => Finset.disjoint_left.mp hdisj_AB hra2 (h ▸ hrb2)
          obtain ⟨sb1, hsb1⟩ := Fin.exists_succAbove_eq hab11
          obtain ⟨sa2, hsa2⟩ := Fin.exists_succAbove_eq hra12.symm
          obtain ⟨sb2, hsb2⟩ := Fin.exists_succAbove_eq hab21
          have hsa2_ne_sb1 : sa2 ≠ sb1 := fun h =>
            hab12 (by rw [← hsa2, ← hsb1, h])
          have hsb2_ne_sb1 : sb2 ≠ sb1 := fun h =>
            hrb12.symm (by rw [← hsb2, ← hsb1, h])
          obtain ⟨ta2, hta2⟩ := Fin.exists_succAbove_eq hsa2_ne_sb1
          obtain ⟨tb2, htb2⟩ := Fin.exists_succAbove_eq hsb2_ne_sb1
          have htb2_ne_ta2 : tb2 ≠ ta2 := fun h =>
            hab22 (by rw [← hsb2, ← hsa2, ← htb2, ← hta2, h])
          obtain ⟨qb2, hqb2⟩ := Fin.exists_succAbove_eq htb2_ne_ta2
          let v₁ := v ∘ ra1.succAbove
          let v₂ := v₁ ∘ sb1.succAbove
          let v₃ := v₂ ∘ ta2.succAbove
          let w_rest : Fin n → D := v₃ ∘ qb2.succAbove
          have hv1_b1 : v₁ sb1 = v rb1 := by simp [v₁, hsb1]
          have hv2_a2 : v₂ ta2 = v ra2 := by simp [v₂, v₁, hta2, hsa2]
          have hv3_b2 : v₃ qb2 = v rb2 := by simp [v₃, v₂, v₁, hqb2, htb2, hsb2]
          have hτ0 : τ v = 0 := by
            rw [alternating_apply_eq_cons_succAbove τ v ra1]
            change (-1 : k) ^ (ra1 : ℕ) * (AlternatingMap.curryLeft τ (v ra1)) v₁ = 0
            rw [alternating_apply_eq_cons_succAbove (AlternatingMap.curryLeft τ (v ra1)) v₁ sb1,
                hv1_b1]
            change (-1 : k) ^ (ra1 : ℕ) * ((-1 : k) ^ (sb1 : ℕ) *
              (AlternatingMap.curryLeft (AlternatingMap.curryLeft τ (v ra1)) (v rb1)) v₂) = 0
            rw [alternating_apply_eq_cons_succAbove _ v₂ ta2, hv2_a2]
            change (-1 : k) ^ (ra1 : ℕ) * ((-1 : k) ^ (sb1 : ℕ) *
              ((-1 : k) ^ (ta2 : ℕ) *
                (AlternatingMap.curryLeft
                  (AlternatingMap.curryLeft (AlternatingMap.curryLeft τ (v ra1)) (v rb1))
                  (v ra2)) v₃)) = 0
            rw [alternating_apply_eq_cons_succAbove _ v₃ qb2, hv3_b2]
            have hrel_1 := hquad_AB (f ra1) (f rb1)
              (Finset.mem_filter.mp hra1).2 (Finset.mem_filter.mp hrb1).2
            have hrel_2 := hquad_AB (f ra2) (f rb2)
              (Finset.mem_filter.mp hra2).2 (Finset.mem_filter.mp hrb2).2
            have hvan := two_quadratic_relations_vanish hb' hbl τ hsmall x hα_ge
              hrel_1 hrel_2 w_rest
            change (-1 : k) ^ (ra1 : ℕ) * ((-1 : k) ^ (sb1 : ℕ) *
              ((-1 : k) ^ (ta2 : ℕ) * ((-1 : k) ^ (qb2 : ℕ) *
                τ (Fin.cons (v ra1) (Fin.cons (v rb1)
                  (Fin.cons (v ra2) (Fin.cons (v rb2) w_rest))))))) = 0
            dsimp only [v, Function.comp_apply]
            rw [hvan]
            simp
          rw [hτ0, hω₁0, hω₂0, add_zero]
        · by_cases hSB1 : SB.card = 1
          · -- Subcase SB.card = 1, SA.card = b' ≥ 5, SC.card = l - b'
            have hSA_eq : SA.card = b' := by omega
            obtain ⟨ra1, hra1, ra2, hra2, hra12⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < SA.card)
            have hπ_a1 : π (v ra1) ∈ contractionKer ω₂' := by
              have ha := (Finset.mem_filter.mp hra1).2
              rw [show v ra1 = E_D (f ra1) from rfl, hπ_ED_S (f ra1) ha.1]
              exact heA _ (by dsimp; omega)
            have hπ_a2 : π (v ra2) ∈ contractionKer ω₂' := by
              have ha := (Finset.mem_filter.mp hra2).2
              rw [show v ra2 = E_D (f ra2) from rfl, hπ_ED_S (f ra2) ha.1]
              exact heA _ (by dsimp; omega)
            have hω₂0 : ω₂ v = 0 :=
              wedgeLinearForms_cons_eq_zero_of_two_zero (ψ₂₀ + v_lin) _ v hra12
                (fun j => hφ₂'_zero_of_ker hπ_a1 j) (fun j => hφ₂'_zero_of_ker hπ_a2 j)
            obtain ⟨rb, hrb_eq⟩ := Finset.card_eq_one.mp hSB1
            have hrb : rb ∈ SB := hrb_eq ▸ Finset.mem_singleton_self rb
            have hrb_bounds := (Finset.mem_filter.mp hrb).2
            have hπ_rb : π (v rb) ∈ contractionKer ω₁' := by
              rw [show v rb = E_D (f rb) from rfl, hπ_ED_S (f rb) (by omega)]
              exact heB _ (by dsimp; omega)
            -- Every s : Fin l has rb.succAbove s in SA ∪ SC
            have hsucc_AC : ∀ s : Fin l,
                ((f (rb.succAbove s)).1 - dZ < b') ∨ (2 * b' ≤ (f (rb.succAbove s)).1 - dZ) := by
              intro s
              have hne_rb : rb.succAbove s ≠ rb := Fin.succAbove_ne rb s
              have hnotB : rb.succAbove s ∉ SB := fun h =>
                hne_rb (Finset.mem_singleton.mp (hrb_eq ▸ h))
              have hnotZ : rb.succAbove s ∉ SZ := fun h => by
                have := Finset.card_pos.mpr ⟨_, h⟩; omega
              simp only [SB, SZ, Finset.mem_filter, Finset.mem_univ, true_and] at hnotB hnotZ
              omega
            have hsucc_ge_dZ : ∀ s : Fin l, dZ ≤ (f (rb.succAbove s)).1 := by
              intro s
              have hnotZ : rb.succAbove s ∉ SZ := fun h => by
                have := Finset.card_pos.mpr ⟨_, h⟩; omega
              simp only [SZ, Finset.mem_filter, Finset.mem_univ, true_and] at hnotZ
              omega
            let g_ac : Fin l → Fin l := fun s =>
              if h : (f (rb.succAbove s)).1 - dZ < b' then
                ⟨(f (rb.succAbove s)).1 - dZ, by omega⟩
              else
                ⟨(f (rb.succAbove s)).1 - dZ - b', by
                  have hlt : (f (rb.succAbove s)).1 < dZ + (l + b') := (f (rb.succAbove s)).2
                  omega⟩
            have hg_ac_spec : ∀ s : Fin l,
                Fin.natAdd dZ (acIdxD' (g_ac s)) = f (rb.succAbove s) := by
              intro s
              have hge := hsucc_ge_dZ s
              rcases hsucc_AC s with hlt | hge2
              · apply Fin.ext
                have hlt_l : (f (rb.succAbove s)).1 - dZ < b' := hlt
                simp [g_ac, hlt_l, acIdxD']
                omega
              · apply Fin.ext
                have hnot1 : ¬ ((f (rb.succAbove s)).1 - dZ < b') := by omega
                have hnot2 : ¬ ((f (rb.succAbove s)).1 - dZ - b' < b') := by omega
                simp [g_ac, hnot1, acIdxD', hnot2]
                omega
            have hg_ac_inj : Function.Injective g_ac := fun s₁ s₂ h => by
              have h1 := hg_ac_spec s₁
              have h2 := hg_ac_spec s₂
              rw [h] at h1
              exact Fin.succAbove_right_injective (hfinj (h1.symm.trans h2))
            let σ_ac : Equiv.Perm (Fin l) := Equiv.ofBijective g_ac
              ((Fintype.bijective_iff_injective_and_card g_ac).mpr ⟨hg_ac_inj, rfl⟩)
            have hv_succ_eq : v ∘ rb.succAbove = acTupleD ∘ σ_ac := by
              funext s
              change E_D (f (rb.succAbove s)) = E_D (Fin.natAdd dZ (acIdxD' (g_ac s)))
              rw [hg_ac_spec]
            have hψ₁_rb : ψ₁₀ (v rb) = 0 := by
              rw [show v rb = E_D (f rb) from rfl, hED_S_val (f rb) (by omega)]
              exact hψ₁_σ _
            have hu_rb : u_lin (v rb) =
                (ω₁' (e ∘ acIdxD'))⁻¹ * τ (Fin.cons (v rb) acTupleD) := by
              change u_lin (E_D (f rb)) = _
              rw [hu_on_ED]
              simp [u_coeff, hrb_bounds, v]
            have hcur_ω₁_rb : AlternatingMap.curryLeft ω₁ (v rb) =
                u_lin (v rb) • ω₁'.compLinearMap π := by
              rw [curryLeft_wedgeLinearForms_cons_of_zero (ψ₁₀ + u_lin) _ (v rb)
                  (fun j => hφ₁'_zero_of_ker hπ_rb j),
                  LinearMap.add_apply, hψ₁_rb, zero_add, hpull_ω₁']
            rw [hω₂0, add_zero,
                alternating_apply_eq_cons_succAbove τ v rb,
                alternating_apply_eq_cons_succAbove ω₁ v rb]
            change (-1 : k) ^ (rb : ℕ) * (AlternatingMap.curryLeft τ (v rb)) (v ∘ rb.succAbove) =
              (-1 : k) ^ (rb : ℕ) * (AlternatingMap.curryLeft ω₁ (v rb)) (v ∘ rb.succAbove)
            rw [hv_succ_eq, hcur_ω₁_rb,
                (AlternatingMap.curryLeft τ (v rb)).map_perm acTupleD σ_ac,
                smul_apply, smul_eq_mul,
                (ω₁'.compLinearMap π).map_perm acTupleD σ_ac]
            have hω₁'_ac_val : (ω₁'.compLinearMap π) acTupleD = ω₁' (e ∘ acIdxD') := by
              change ω₁' (π ∘ acTupleD) = ω₁' (e ∘ acIdxD')
              rw [hπ_acTuple]
            rw [hω₁'_ac_val, hu_rb]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ_ac) with hs | hs
            · rw [hs, one_smul, one_smul]
              change (-1 : k) ^ (rb : ℕ) * τ (Fin.cons (v rb) acTupleD) =
                (-1 : k) ^ (rb : ℕ) * ((ω₁' (e ∘ acIdxD'))⁻¹ *
                  τ (Fin.cons (v rb) acTupleD) * ω₁' (e ∘ acIdxD'))
              rw [mul_comm ((ω₁' (e ∘ acIdxD'))⁻¹ * _), ← mul_assoc (ω₁' (e ∘ acIdxD')),
                  mul_inv_cancel₀ hω₁_ac_ne, one_mul]
            · have hneg_smul : ∀ (z : k), (-1 : ℤˣ) • z = -z := fun z => by
                rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
              rw [hs, hneg_smul, hneg_smul]
              congr 1
              change - τ (Fin.cons (v rb) acTupleD) =
                (ω₁' (e ∘ acIdxD'))⁻¹ * τ (Fin.cons (v rb) acTupleD) * (- ω₁' (e ∘ acIdxD'))
              rw [mul_neg]
              congr 1
              rw [mul_comm ((ω₁' (e ∘ acIdxD'))⁻¹ * _), ← mul_assoc (ω₁' (e ∘ acIdxD')),
                  mul_inv_cancel₀ hω₁_ac_ne, one_mul]
          · -- Subcase SA.card = 1, SB.card = b' ≥ 5, SC.card = l - b'
            have hSA1 : SA.card = 1 := by omega
            have hSB_eq : SB.card = b' := by omega
            obtain ⟨rb1, hrb1, rb2, hrb2, hrb12⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < SB.card)
            have hπ_b1 : π (v rb1) ∈ contractionKer ω₁' := by
              have hb := (Finset.mem_filter.mp hrb1).2
              rw [show v rb1 = E_D (f rb1) from rfl, hπ_ED_S (f rb1) (by omega)]
              exact heB _ (by dsimp; omega)
            have hπ_b2 : π (v rb2) ∈ contractionKer ω₁' := by
              have hb := (Finset.mem_filter.mp hrb2).2
              rw [show v rb2 = E_D (f rb2) from rfl, hπ_ED_S (f rb2) (by omega)]
              exact heB _ (by dsimp; omega)
            have hω₁0 : ω₁ v = 0 :=
              wedgeLinearForms_cons_eq_zero_of_two_zero (ψ₁₀ + u_lin) _ v hrb12
                (fun j => hφ₁'_zero_of_ker hπ_b1 j) (fun j => hφ₁'_zero_of_ker hπ_b2 j)
            obtain ⟨ra, hra_eq⟩ := Finset.card_eq_one.mp hSA1
            have hra : ra ∈ SA := hra_eq ▸ Finset.mem_singleton_self ra
            have hra_bounds := (Finset.mem_filter.mp hra).2
            have hπ_ra : π (v ra) ∈ contractionKer ω₂' := by
              rw [show v ra = E_D (f ra) from rfl, hπ_ED_S (f ra) hra_bounds.1]
              exact heA _ (by dsimp; omega)
            have hsucc_BC : ∀ s : Fin l, dZ + b' ≤ (f (ra.succAbove s)).1 := by
              intro s
              have hne_ra : ra.succAbove s ≠ ra := Fin.succAbove_ne ra s
              have hnotA : ra.succAbove s ∉ SA := fun h =>
                hne_ra (Finset.mem_singleton.mp (hra_eq ▸ h))
              have hnotZ : ra.succAbove s ∉ SZ := fun h => by
                have := Finset.card_pos.mpr ⟨_, h⟩; omega
              simp only [SA, SZ, Finset.mem_filter, Finset.mem_univ, true_and] at hnotA hnotZ
              omega
            let g_bc : Fin l → Fin l := fun s =>
              ⟨(f (ra.succAbove s)).1 - (dZ + b'), by
                have := (f (ra.succAbove s)).2
                have := hsucc_BC s
                omega⟩
            have hg_bc_spec : ∀ s : Fin l,
                Fin.natAdd dZ (bcIdxD' (g_bc s)) = f (ra.succAbove s) := by
              intro s
              have hge := hsucc_BC s
              apply Fin.ext
              dsimp [g_bc, bcIdxD']
              omega
            have hg_bc_inj : Function.Injective g_bc := fun s₁ s₂ h => by
              have h1 := hg_bc_spec s₁
              have h2 := hg_bc_spec s₂
              rw [h] at h1
              exact Fin.succAbove_right_injective (hfinj (h1.symm.trans h2))
            let σ_bc : Equiv.Perm (Fin l) := Equiv.ofBijective g_bc
              ((Fintype.bijective_iff_injective_and_card g_bc).mpr ⟨hg_bc_inj, rfl⟩)
            have hv_succ_eq : v ∘ ra.succAbove = bcTupleD ∘ σ_bc := by
              funext s
              change E_D (f (ra.succAbove s)) = E_D (Fin.natAdd dZ (bcIdxD' (g_bc s)))
              rw [hg_bc_spec]
            have hψ₂_ra : ψ₂₀ (v ra) = 0 := by
              rw [show v ra = E_D (f ra) from rfl, hED_S_val (f ra) hra_bounds.1]
              exact hψ₂_σ _
            have hv_ra : v_lin (v ra) =
                (ω₂' (e ∘ bcIdxD'))⁻¹ * τ (Fin.cons (v ra) bcTupleD) := by
              change v_lin (E_D (f ra)) = _
              rw [hv_on_ED]
              simp [v_coeff, hra_bounds, v]
            have hcur_ω₂_ra : AlternatingMap.curryLeft ω₂ (v ra) =
                v_lin (v ra) • ω₂'.compLinearMap π := by
              rw [curryLeft_wedgeLinearForms_cons_of_zero (ψ₂₀ + v_lin) _ (v ra)
                  (fun j => hφ₂'_zero_of_ker hπ_ra j),
                  LinearMap.add_apply, hψ₂_ra, zero_add, hpull_ω₂']
            rw [hω₁0, zero_add,
                alternating_apply_eq_cons_succAbove τ v ra,
                alternating_apply_eq_cons_succAbove ω₂ v ra]
            change (-1 : k) ^ (ra : ℕ) * (AlternatingMap.curryLeft τ (v ra)) (v ∘ ra.succAbove) =
              (-1 : k) ^ (ra : ℕ) * (AlternatingMap.curryLeft ω₂ (v ra)) (v ∘ ra.succAbove)
            rw [hv_succ_eq, hcur_ω₂_ra,
                (AlternatingMap.curryLeft τ (v ra)).map_perm bcTupleD σ_bc,
                smul_apply, smul_eq_mul,
                (ω₂'.compLinearMap π).map_perm bcTupleD σ_bc]
            have hω₂'_bc_val : (ω₂'.compLinearMap π) bcTupleD = ω₂' (e ∘ bcIdxD') := by
              change ω₂' (π ∘ bcTupleD) = ω₂' (e ∘ bcIdxD')
              rw [hπ_bcTuple]
            rw [hω₂'_bc_val, hv_ra]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ_bc) with hs | hs
            · rw [hs, one_smul, one_smul]
              change (-1 : k) ^ (ra : ℕ) * τ (Fin.cons (v ra) bcTupleD) =
                (-1 : k) ^ (ra : ℕ) * ((ω₂' (e ∘ bcIdxD'))⁻¹ *
                  τ (Fin.cons (v ra) bcTupleD) * ω₂' (e ∘ bcIdxD'))
              rw [mul_comm ((ω₂' (e ∘ bcIdxD'))⁻¹ * _), ← mul_assoc (ω₂' (e ∘ bcIdxD')),
                  mul_inv_cancel₀ hω₂_bc_ne, one_mul]
            · have hneg_smul : ∀ (z : k), (-1 : ℤˣ) • z = -z := fun z => by
                rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
              rw [hs, hneg_smul, hneg_smul]
              congr 1
              change - τ (Fin.cons (v ra) bcTupleD) =
                (ω₂' (e ∘ bcIdxD'))⁻¹ * τ (Fin.cons (v ra) bcTupleD) * (- ω₂' (e ∘ bcIdxD'))
              rw [mul_neg]
              congr 1
              rw [mul_comm ((ω₂' (e ∘ bcIdxD'))⁻¹ * _), ← mul_assoc (ω₂' (e ∘ bcIdxD')),
                  mul_inv_cancel₀ hω₂_bc_ne, one_mul]
  have hker_disj : contractionKer ω₁ ⊓ contractionKer ω₂ = ⊥ := by
    rw [eq_bot_iff]
    intro u ⟨hu1, hu2⟩
    have huτ : u ∈ contractionKer τ := by
      rw [hτ_eq, mem_contractionKer_iff_curryLeft]
      have hc1 := (mem_contractionKer_iff_curryLeft ω₁ u).mp hu1
      have hc2 := (mem_contractionKer_iff_curryLeft ω₂ u).mp hu2
      ext w; change (ω₁.curryLeft u) w + (ω₂.curryLeft u) w = 0
      rw [hc1, hc2]; simp
    rwa [heff] at huτ
  exact ⟨ω₁, ω₂, hvol₁, hvol₂, hτ_eq, hker_disj⟩

end Helpers

/-- **Theorem 6.1 (`volf:classify:main`).** Over an algebraically closed field of char ≠ 2,
a nonzero effective alternating `s`-form `τ` on `D` with `dim M(τ) < 2^(s + 1)`,
`dim D = s + b` (`b ≥ 6`), and no isotropic 3-space decomposes uniquely (up to order) as the
sum of two volume forms with trivially intersecting contraction kernels. -/
theorem classify_two_volumes {k : Type*} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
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
        (η₁ = ω₁ ∧ η₂ = ω₂) ∨ (η₁ = ω₂ ∧ η₂ = ω₁) := by
  induction s using Nat.strong_induction_on generalizing D b with
  | ind s ih =>
    -- Step 1: 6 ≤ s, so s = n + 4 with 2 ≤ n
    have hD_le : Module.finrank k D ≤ 2 * s :=
      finrank_effective_le_two_mul h2 τ hτ heff hsmall
    have hs6 : 6 ≤ s := by omega
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 4 := ⟨s - 4, by omega⟩
    have hn2 : 2 ≤ n := by omega
    -- Step 2: Contract at maximal rank x ≠ 0
    let B : D →ₗ[k] (D →ₗ[k] (D [⋀^Fin (n + 2)]→ₗ[k] k)) :=
      { toFun := fun y => contractForm (contractForm τ y)
        map_add' := fun y₁ y₂ => by rw [map_add]; ext v w; simp [contractForm]
        map_smul' := fun c y => by rw [map_smul]; ext v w; simp [contractForm] }
    obtain ⟨x, hmax⟩ := exists_max_rank B
    have hx_ne : x ≠ 0 := by
      intro hx0
      subst hx0
      have hB0 : Module.finrank k (LinearMap.range (B 0)) = 0 := by
        rw [map_zero, LinearMap.range_zero, finrank_bot]
      apply hτ
      ext v
      have hBy_dim : Module.finrank k (LinearMap.range (B (v 0))) = 0 := by
        have := hmax (v 0); omega
      have hker_dim : Module.finrank k (LinearMap.ker (B (v 0))) = Module.finrank k D := by
        have hsum := LinearMap.finrank_range_add_finrank_ker (B (v 0))
        omega
      have hker_top : LinearMap.ker (B (v 0)) = ⊤ := Submodule.eq_top_of_finrank_eq hker_dim
      have hBv01 : B (v 0) (v 1) = 0 :=
        LinearMap.mem_ker.mp (hker_top.symm ▸ Submodule.mem_top)
      let rest : Fin (n + 2) → D := fun j => v j.succ.succ
      have hv_eq : v = Fin.cons (v 0) (Fin.cons (v 1) rest) := by
        ext j
        refine Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) j
      rw [hv_eq]
      exact congrFun (congrArg DFunLike.coe hBv01) rest
    let Z := contractionKer (AlternatingMap.curryLeft τ x)
    have hkerBx : LinearMap.ker (B x) = Z := ker_contractForm (AlternatingMap.curryLeft τ x)
    have hxZ : x ∈ Z := by
      rw [← hkerBx, LinearMap.mem_ker]
      exact curryLeft_self τ x
    have hZ_pos : 1 ≤ Module.finrank k Z := by
      have : Nontrivial Z := ⟨⟨⟨x, hxZ⟩, 0, fun h => hx_ne (congrArg (fun z => z.1) h)⟩⟩
      exact Module.finrank_pos
    have hZ_iso : IsIsotropic τ Z := by
      rw [isIsotropic_iff_curryLeft₂]
      intro z₁ hz₁ z₂ hz₂
      ext w
      let u := w 0
      let rest := Matrix.vecTail w
      have hw_eq : w = Fin.cons u rest := (Fin.cons_self_tail w).symm
      rw [hw_eq]
      change AlternatingMap.curryLeft (B z₁ z₂) u rest = 0
      have hcur_neg : ∀ {m' : ℕ} (η : D [⋀^Fin (m' + 1)]→ₗ[k] k) (z : D),
          AlternatingMap.curryLeft (-η) z = - AlternatingMap.curryLeft η z :=
        fun _ _ => by ext; rfl
      have hswap_3 : AlternatingMap.curryLeft (B z₁ z₂) u =
          - AlternatingMap.curryLeft (B u z₂) z₁ := by
        change AlternatingMap.curryLeft
            (AlternatingMap.curryLeft (AlternatingMap.curryLeft τ z₁) z₂) u = _
        rw [curryLeft_swap (AlternatingMap.curryLeft τ z₁) z₂ u,
            curryLeft_swap τ z₁ u, hcur_neg, neg_neg,
            curryLeft_swap (AlternatingMap.curryLeft τ u) z₁ z₂]
        rfl
      rw [hswap_3]
      have hz₂_ker : z₂ ∈ LinearMap.ker (B x) := hkerBx.symm ▸ hz₂
      obtain ⟨w_u, hw_u⟩ := first_variation_range B x hmax u hz₂_ker
      rw [← hw_u]
      have hswap_x : AlternatingMap.curryLeft (B x w_u) z₁ =
          - AlternatingMap.curryLeft (B x z₁) w_u :=
        curryLeft_swap (AlternatingMap.curryLeft τ x) w_u z₁
      have hBxz₁ : B x z₁ = 0 := LinearMap.mem_ker.mp (hkerBx.symm ▸ hz₁)
      rw [hswap_x, hBxz₁]
      simp
    have hZ_le2 : Module.finrank k Z ≤ 2 := by
      by_contra hgt
      obtain ⟨Y, hY_le, hY_dim⟩ := exists_submodule_finrank_eq Z (by omega : 3 ≤ Module.finrank k Z)
      exact hnoiso ⟨Y, isIsotropic_mono hY_le hZ_iso, hY_dim⟩
    -- Descend α_D = curryLeft τ x to D' = D ⧸ Z
    let π := Z.mkQ
    obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (Submodule.range_mkQ Z)
    have hπσ : ∀ u', π (σ u') = u' := fun u' => LinearMap.congr_fun hσ u'
    let α_D := AlternatingMap.curryLeft τ x
    let α : (D ⧸ Z) [⋀^Fin (n + 3)]→ₗ[k] k := α_D.compLinearMap σ
    have hα_D_ne : α_D ≠ 0 := by
      intro h0
      have hmem : x ∈ contractionKer τ := (mem_contractionKer_iff_curryLeft τ x).mpr h0
      rw [heff, Submodule.mem_bot] at hmem
      exact hx_ne hmem
    have hpull_α : α.compLinearMap π = α_D :=
      desc_pull_eq_of_le_contractionKer σ hσ (le_refl Z)
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0] at hpull_α; exact hα_D_ne hpull_α.symm
    obtain ⟨heff_α, hdimAlg_α⟩ := descend_singleForm α_D σ hσ
    change Module.finrank k (SingleFormAlgebra α) =
      Module.finrank k (SingleFormAlgebra α_D) at hdimAlg_α
    have hsmall_α : Module.finrank k (SingleFormAlgebra α) < 2 ^ (n + 4) := by
      let Tτ := Submodule.span k ({τ} : Set (D [⋀^Fin (n + 4)]→ₗ[k] k))
      have hmap : Tτ.map (contractAt x) = Submodule.span k ({α_D} : Set _) := by
        rw [Submodule.map_span, Set.image_singleton]; rfl
      have h2mul := two_mul_finrank_contraction_le Tτ x
      rw [hmap] at h2mul
      change 2 * Module.finrank k (SingleFormAlgebra α_D) ≤
        Module.finrank k (SingleFormAlgebra τ) at h2mul
      have hpow : 2 ^ ((n + 4) + 1) = 2 * 2 ^ (n + 4) := by
        rw [pow_succ]; ring
      omega
    -- Step 3: α has no isotropic 3-space on D ⧸ Z
    have hnoiso_α : ¬ ∃ Y : Submodule k (D ⧸ Z), IsIsotropic α Y ∧ Module.finrank k Y = 3 :=
      no_isotropic_three_on_quotient (m := n + 1) h2 (by omega) hb
        (by simpa [Nat.add_assoc] using hdim) τ hτ heff
        (by simpa using hsmall) hnoiso x hZ_le2 σ hσ
    -- Projection qZ : D →ₗ[k] Z along range σ
    let qZ : D →ₗ[k] Z :=
      { toFun := fun w => ⟨w - σ (π w), by
          rw [← Submodule.Quotient.mk_eq_zero]
          change π (w - σ (π w)) = 0
          rw [map_sub, hπσ (π w), sub_self]⟩
        map_add' := fun w₁ w₂ => Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun c w => Subtype.ext (by simp [map_smul, smul_sub]) }
    have hqZ_on_Z : ∀ z : Z, qZ z.1 = z := by
      rintro ⟨z, hz⟩
      apply Subtype.ext
      have hπ0 : π z = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hz
      simp [qZ, hπ0]
    have hqZ_on_σ : ∀ u' : D ⧸ Z, qZ (σ u') = 0 := by
      intro u'
      apply Subtype.ext
      change σ u' - σ (π (σ u')) = 0
      rw [hπσ u', sub_self]
    have hxZ_ne : (⟨x, hxZ⟩ : Z) ≠ 0 := fun h => hx_ne (congrArg (fun z => z.1) h)
    have hli_x : LinearIndependent k ![(⟨x, hxZ⟩ : Z)] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : g 0 • (⟨x, hxZ⟩ : Z) = 0 := by simpa using hg
      have h0 : g 0 = 0 := (smul_eq_zero.mp hg0).resolve_right hxZ_ne
      intro i; fin_cases i; exact h0
    -- Step 4 & Step 5: Split on finrank k Z = 1 vs finrank k Z = 2
    have hZ_cases : Module.finrank k Z = 1 ∨ Module.finrank k Z = 2 := by omega
    rcases hZ_cases with hZ1 | hZ2
    · -- Case 1: finrank k Z = 1, apply IH on D ⧸ Z with b' = b ≥ 6
      have hD'_dim : Module.finrank k (D ⧸ Z) = (n + 3) + b := by
        have := Submodule.finrank_quotient_add_finrank Z; omega
      obtain ⟨ω₁', ω₂', hvol₁', hvol₂', hα_eq, hker_disj', _⟩ :=
        ih (n + 3) (by omega) hb hD'_dim α hα_ne heff_α hsmall_α hnoiso_α
      let bZ : Module.Basis (Fin 1) k Z := Module.Basis.mk hli_x (by
        have hspan_dim : Module.finrank k (Submodule.span k (Set.range ![(⟨x, hxZ⟩ : Z)])) =
            Module.finrank k Z := by
          rw [finrank_span_eq_card hli_x, Fintype.card_fin, hZ1]
        exact (Submodule.eq_top_of_finrank_eq hspan_dim).ge)
      have hbZ0 : (bZ ⟨0, by omega⟩).1 = x := by
        change (bZ 0).1 = x
        rw [Module.Basis.mk_apply]
        rfl
      let x_star : D →ₗ[k] k := (bZ.coord 0).comp qZ
      have hx_star_σ : ∀ u', x_star (σ u') = 0 := fun u' => by simp [x_star, hqZ_on_σ]
      have hx_star_x : x_star x = 1 := by
        have hq : qZ x = bZ 0 := by
          rw [hqZ_on_Z ⟨x, hxZ⟩]
          apply Subtype.ext; exact hbZ0.symm
        simp [x_star, hq]
      have hZ_curry : ∀ z ∈ Z,
          AlternatingMap.curryLeft τ z =
            x_star z • ω₁'.compLinearMap π + x_star z • ω₂'.compLinearMap π := by
        intro z hz
        have hrep := bZ.sum_repr ⟨z, hz⟩
        rw [Fin.sum_univ_one] at hrep
        have hz_eq : z = (x_star z) • x := by
          have h1 := congrArg (fun u : Z => u.1) hrep.symm
          have hcoord : bZ.repr ⟨z, hz⟩ 0 = x_star z := by
            simp [x_star, hqZ_on_Z ⟨z, hz⟩]
          have hb0 : (bZ 0).1 = x := hbZ0
          rw [Submodule.coe_smul, hcoord, hb0] at h1
          exact h1
        conv_lhs => rw [hz_eq]
        change contractForm τ ((x_star z) • x) = _
        rw [map_smul]
        change (x_star z) • α_D = _
        rw [← hpull_α, hα_eq, ← smul_add]
        rfl
      obtain ⟨ω₁, ω₂, hvol₁, hvol₂, hτ_eq, hker_disj⟩ :=
        lift_two_volumes_from_quotient (by omega : 5 ≤ b) (by omega) (by omega)
          τ heff (by simpa using hsmall) x hZ1 hZ_iso hD'_dim σ hσ bZ hbZ0
          ω₁' ω₂' hvol₁' hvol₂' hker_disj' hα_eq x_star x_star
          hx_star_σ hx_star_σ hx_star_x hx_star_x hZ_curry
      refine ⟨ω₁, ω₂, hvol₁, hvol₂, hτ_eq, hker_disj, ?_⟩
      intro η₁ η₂ hη₁ hη₂ hτ_η
      exact two_volumes_unique (m := n + 2) (by omega) hb hdim
        τ ω₁ ω₂ heff hvol₁ hvol₂ hτ_eq hker_disj η₁ η₂ hη₁ hη₂ hτ_η
    · -- Case 2: finrank k Z = 2, decompose via nonscalar operator T on D ⧸ Z
      have hD'_dim : Module.finrank k (D ⧸ Z) = (n + 3) + (b - 1) := by
        have := Submodule.finrank_quotient_add_finrank Z; omega
      let Sx : Submodule k Z := Submodule.span k (Set.range ![(⟨x, hxZ⟩ : Z)])
      have hSx_dim : Module.finrank k Sx = 1 := by
        rw [finrank_span_eq_card hli_x, Fintype.card_fin]
      obtain ⟨Sy, hSy_compl⟩ := Submodule.exists_isCompl Sx
      have hSy_dim : Module.finrank k Sy = 1 := by
        have := Submodule.finrank_add_eq_of_isCompl hSy_compl; omega
      let bSx : Module.Basis (Fin 1) k Sx := Module.Basis.span hli_x
      let bSy : Module.Basis (Fin 1) k Sy := Module.finBasisOfFinrankEq k Sy hSy_dim
      let bZ : Module.Basis (Fin 2) k Z :=
        (basisOfIsCompl hSy_compl bSx bSy).reindex (finCongr (rfl : 1 + 1 = 2))
      have hbZ0 : (bZ ⟨0, by omega⟩).1 = x := by
        simp only [bZ, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
        have hc0 : Fin.cast (rfl : 2 = 1 + 1) ⟨0, by omega⟩ = Fin.castAdd 1 (0 : Fin 1) :=
          Fin.ext rfl
        rw [hc0, basisOfIsCompl_castAdd]
        change (Module.Basis.span hli_x 0).1.1 = x
        rw [Module.Basis.span_apply]; rfl
      let y : D := (bZ 1).1
      have hyZ : y ∈ Z := (bZ 1).2
      let β_D := AlternatingMap.curryLeft τ y
      have hZ_ker_β : Z ≤ contractionKer β_D := by
        intro z hz
        rw [mem_contractionKer_iff_curryLeft]
        exact (isIsotropic_iff_curryLeft₂ τ Z).mp hZ_iso y hyZ z hz
      let β : (D ⧸ Z) [⋀^Fin (n + 3)]→ₗ[k] k := β_D.compLinearMap σ
      have hpull_β : β.compLinearMap π = β_D :=
        desc_pull_eq_of_le_contractionKer σ hσ hZ_ker_β
      -- Construct unique operator T : Module.End k (D ⧸ Z) with curryLeft β u' = curryLeft α (T u')
      have hinj_cα : Function.Injective (contractForm α) := by
        rw [← LinearMap.ker_eq_bot, ker_contractForm]; exact heff_α
      have hex_T : ∀ u' : D ⧸ Z, ∃ v' : D ⧸ Z,
          AlternatingMap.curryLeft β u' = AlternatingMap.curryLeft α v' := by
        intro u'
        have hy_ker : y ∈ LinearMap.ker (B x) := hkerBx.symm ▸ hyZ
        obtain ⟨w, hw⟩ := first_variation_range B x hmax (σ u') hy_ker
        refine ⟨π (- w), ?_⟩
        ext rest
        have h1 : B x (- w) (σ ∘ rest) = - B (σ u') y (σ ∘ rest) := by
          rw [map_neg, hw]; rfl
        have hswap_uy : - B (σ u') y (σ ∘ rest) = AlternatingMap.curryLeft β_D (σ u') (σ ∘ rest) := by
          have hsw := congrFun (congrArg DFunLike.coe (curryLeft_swap τ (σ u') y)) (σ ∘ rest)
          change B (σ u') y (σ ∘ rest) = - AlternatingMap.curryLeft β_D (σ u') (σ ∘ rest) at hsw
          rw [hsw, neg_neg]
        have h_lhs : B x (- w) (σ ∘ rest) = AlternatingMap.curryLeft α (π (- w)) rest := by
          change α_D (Fin.cons (- w) (σ ∘ rest)) = α (Fin.cons (π (- w)) rest)
          rw [← hpull_α]
          change α (π ∘ Fin.cons (- w) (σ ∘ rest)) = α (Fin.cons (π (- w)) rest)
          congr 1; funext j
          refine Fin.cases rfl (fun i => LinearMap.congr_fun hσ (rest i)) j
        have h_rhs : AlternatingMap.curryLeft β_D (σ u') (σ ∘ rest) =
            AlternatingMap.curryLeft β u' rest := by
          change β_D (Fin.cons (σ u') (σ ∘ rest)) = β (Fin.cons u' rest)
          rw [← hpull_β]
          change β (π ∘ Fin.cons (σ u') (σ ∘ rest)) = β (Fin.cons u' rest)
          congr 1; funext j
          refine Fin.cases (LinearMap.congr_fun hσ u')
            (fun i => LinearMap.congr_fun hσ (rest i)) j
        rw [← h_rhs, ← hswap_uy, ← h1, h_lhs]
      have hspec_c : ∀ u' : D ⧸ Z, contractForm α (hex_T u').choose = contractForm β u' :=
        fun u' => (hex_T u').choose_spec.symm
      let T : Module.End k (D ⧸ Z) :=
        { toFun := fun u' => (hex_T u').choose
          map_add' := fun u₁ u₂ => hinj_cα (by
            rw [hspec_c (u₁ + u₂), map_add (contractForm β), ← hspec_c u₁, ← hspec_c u₂,
                ← map_add (contractForm α)])
          map_smul' := fun c u' => hinj_cα (by
            rw [hspec_c (c • u'), map_smul (contractForm β), ← hspec_c u',
                ← map_smul (contractForm α)]
            rfl) }
      have hβT : ∀ u' : D ⧸ Z, AlternatingMap.curryLeft β u' = AlternatingMap.curryLeft α (T u') :=
        fun u' => (hex_T u').choose_spec
      have hT_nonscalar : ∀ c : k, T ≠ c • (1 : Module.End k (D ⧸ Z)) := by
        intro c hc
        have hβ_cα : β = c • α := by
          ext v
          have hv_cons : v = Fin.cons (v 0) (Matrix.vecTail v) := (Fin.cons_self_tail v).symm
          conv_lhs => rw [hv_cons]
          change AlternatingMap.curryLeft β (v 0) (Matrix.vecTail v) = (c • α) v
          rw [hβT (v 0), hc]
          change contractForm α (c • v 0) (Matrix.vecTail v) = _
          rw [map_smul]
          change c * α (Fin.cons (v 0) (Matrix.vecTail v)) = c * α v
          rw [← hv_cons]
        have hβD_cαD : β_D = c • α_D := by
          rw [← hpull_β, ← hpull_α, hβ_cα]; ext v; rfl
        have hyx_ker : y - c • x ∈ contractionKer τ := by
          rw [mem_contractionKer_iff_curryLeft]
          change contractForm τ (y - c • x) = 0
          rw [map_sub, map_smul]
          change β_D - c • α_D = 0
          rw [hβD_cαD, sub_self]
        rw [heff, Submodule.mem_bot] at hyx_ker
        have hy_eq : (bZ 1 : Z) = c • bZ 0 := by
          apply Subtype.ext
          rw [Submodule.coe_smul]
          have hb0 : (bZ 0).1 = x := hbZ0
          rw [hb0]
          exact sub_eq_zero.mp hyx_ker
        have hli_bZ := Fintype.linearIndependent_iff.mp bZ.linearIndependent ![-c, 1] (by
          rw [Fin.sum_univ_two]
          simp [hy_eq])
        have h10 : (1 : k) = 0 := hli_bZ 1
        exact one_ne_zero h10
      obtain ⟨ω₁', ω₂', μ₁, μ₂, hvol₁', hvol₂', hker_disj', hα_eq, hβ_eq, _⟩ :=
        decompose_two_eigenvalues (m := n + 1) h2 (by omega) α β hα_ne heff_α hsmall_α
          hnoiso_α T hT_nonscalar hβT
      let x_star : D →ₗ[k] k := (bZ.coord 0).comp qZ
      let y_star : D →ₗ[k] k := (bZ.coord 1).comp qZ
      let ψ₁₀ : D →ₗ[k] k := x_star + μ₁ • y_star
      let ψ₂₀ : D →ₗ[k] k := x_star + μ₂ • y_star
      have hψ₁_σ : ∀ u', ψ₁₀ (σ u') = 0 := fun u' => by simp [ψ₁₀, x_star, y_star, hqZ_on_σ]
      have hψ₂_σ : ∀ u', ψ₂₀ (σ u') = 0 := fun u' => by simp [ψ₂₀, x_star, y_star, hqZ_on_σ]
      have hqZ_x : qZ x = bZ 0 := by
        rw [hqZ_on_Z ⟨x, hxZ⟩]; apply Subtype.ext; exact hbZ0.symm
      have hψ₁_x : ψ₁₀ x = 1 := by simp [ψ₁₀, x_star, y_star, hqZ_x]
      have hψ₂_x : ψ₂₀ x = 1 := by simp [ψ₂₀, x_star, y_star, hqZ_x]
      have hZ_curry : ∀ z ∈ Z,
          AlternatingMap.curryLeft τ z =
            ψ₁₀ z • ω₁'.compLinearMap π + ψ₂₀ z • ω₂'.compLinearMap π := by
        intro z hz
        have hrep := bZ.sum_repr ⟨z, hz⟩
        rw [Fin.sum_univ_two] at hrep
        have hz_eq : z = (x_star z) • x + (y_star z) • y := by
          have h1 := congrArg (fun u : Z => u.1) hrep.symm
          have hc0 : bZ.repr ⟨z, hz⟩ 0 = x_star z := by simp [x_star, hqZ_on_Z ⟨z, hz⟩]
          have hc1 : bZ.repr ⟨z, hz⟩ 1 = y_star z := by simp [y_star, hqZ_on_Z ⟨z, hz⟩]
          have hb0 : (bZ 0).1 = x := hbZ0
          simpa [hc0, hc1, hb0, y] using h1
        conv_lhs => rw [hz_eq]
        change contractForm τ ((x_star z) • x + (y_star z) • y) = _
        rw [map_add, map_smul, map_smul]
        change (x_star z) • α_D + (y_star z) • β_D = _
        rw [← hpull_α, ← hpull_β, hα_eq, hβ_eq]
        ext w
        simp only [ψ₁₀, ψ₂₀, LinearMap.add_apply, LinearMap.smul_apply,
          add_apply, smul_apply,
          AlternatingMap.compLinearMap_apply, smul_eq_mul]
        ring
      obtain ⟨ω₁, ω₂, hvol₁, hvol₂, hτ_eq, hker_disj⟩ :=
        lift_two_volumes_from_quotient (by omega : 5 ≤ b - 1) (by omega) (by omega)
          τ heff (by simpa using hsmall) x hZ2 hZ_iso hD'_dim σ hσ bZ hbZ0
          ω₁' ω₂' hvol₁' hvol₂' hker_disj' hα_eq ψ₁₀ ψ₂₀
          hψ₁_σ hψ₂_σ hψ₁_x hψ₂_x hZ_curry
      refine ⟨ω₁, ω₂, hvol₁, hvol₂, hτ_eq, hker_disj, ?_⟩
      intro η₁ η₂ hη₁ hη₂ hτ_η
      exact two_volumes_unique (m := n + 2) (by omega) hb hdim
        τ ω₁ ω₂ heff hvol₁ hvol₂ hτ_eq hker_disj η₁ η₂ hη₁ hη₂ hτ_η

end CarlssonTopLength
