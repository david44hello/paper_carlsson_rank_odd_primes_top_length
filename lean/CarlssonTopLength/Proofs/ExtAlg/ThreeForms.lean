-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.ExtAlg.Core
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

namespace CarlssonTopLength.ThreeForms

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

theorem curryLeft_swap {V : Type*} [AddCommGroup V] [Module k V]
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

theorem curryLeft_self {V : Type*} [AddCommGroup V] [Module k V]
    {m : ℕ} (τ : V [⋀^Fin (m + 2)]→ₗ[k] k) (u : V) :
    AlternatingMap.curryLeft (AlternatingMap.curryLeft τ u) u = 0 := by
  ext w
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  exact τ.map_eq_zero_of_eq (Fin.cons u (Fin.cons u w)) (i := 0) (j := 1) rfl h01

theorem isIsotropic_iff_curryLeft₂ {V : Type*} [AddCommGroup V] [Module k V]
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
noncomputable def contractForm {V : Type*} [AddCommGroup V] [Module k V]
    {s : ℕ} (τ : V [⋀^Fin (s + 1)]→ₗ[k] k) :
    V →ₗ[k] (V [⋀^Fin s]→ₗ[k] k) where
  toFun v := AlternatingMap.curryLeft τ v
  map_add' u v := by ext w; simp
  map_smul' c v := by ext w; simp

theorem ker_contractForm {V : Type*} [AddCommGroup V] [Module k V]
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

theorem descend_singleForm {V : Type*} [AddCommGroup V] [Module k V]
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
theorem two_mul_finrank_isotropic_contraction_le {V : Type*} [AddCommGroup V]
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
theorem first_variation_range [Infinite k]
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
theorem exists_max_rank {V E : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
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
theorem finrank_quotient_commonContractionKer_eq_of_three_forms [Infinite k]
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

end Helpers

end CarlssonTopLength.ThreeForms
