-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

@[expose] public section

namespace CarlssonTopLength

/-!
# Core Properties of Exterior Quotient Algebras `FormAlgebra` and `SingleFormAlgebra`

Shared algebraic foundations used across Lemma 5.1, Lemma 5.2, Theorem 6.1, and Theorem 9.1.
-/

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- `formEval τ` evaluates `ιMulti s v` to `τ v`. -/
theorem formEval_ιMulti {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k) (v : Fin s → V) :
    formEval τ (ExteriorAlgebra.ιMulti k s v) = τ v := by
  simp [formEval]

/-- `formEval τ` vanishes on `ιMulti i v` whenever `i ≠ s`. -/
theorem formEval_ιMulti_of_ne {s i : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k) (h : i ≠ s) (v : Fin i → V) :
    formEval τ (ExteriorAlgebra.ιMulti k i v) = 0 := by
  simp [formEval, h]

/-- `formEval τ` vanishes on all of `⋀[k]^i V` when `i ≠ s`. -/
theorem formEval_eq_zero_of_mem_exteriorPower_ne {s i : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k)
    (h : i ≠ s) {x : ExteriorAlgebra k V} (hx : x ∈ ⋀[k]^i V) :
    formEval τ x = 0 := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k i] at hx
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
    (fun c a _ ha => by simp [ha]) hx
  rintro _ ⟨v, rfl⟩
  exact formEval_ιMulti_of_ne τ h v

/-- Left multiplication by `ι k x` inside `formEval τ` is contraction `curryLeft τ x`. -/
theorem formEval_ι_mul {s : ℕ} (τ : V [⋀^Fin (s + 1)]→ₗ[k] k) (x : V) (z : ExteriorAlgebra k V) :
    formEval τ (ExteriorAlgebra.ι k x * z) = formEval (AlternatingMap.curryLeft τ x) z := by
  simp only [formEval, ExteriorAlgebra.liftAlternating_ι_mul]
  congr 1
  ext i v
  by_cases hi : i = s
  · subst hi; simp
  · simp [hi]

/-- `formEval` of the zero alternating form is the zero linear map. -/
theorem formEval_zero {s : ℕ} :
    formEval (0 : V [⋀^Fin s]→ₗ[k] k) = 0 := by
  have h0 : (fun i : ℕ => if h : i = s then h ▸ (0 : V [⋀^Fin s]→ₗ[k] k) else 0) = 0 := by
    ext i v
    by_cases hi : i = s
    · subst hi; simp
    · simp [hi]
  simp only [formEval, h0, map_zero]

/-- `ι k v` anticommutes with any element of `⋀[k]^n V` with sign `(-1)^n`. -/
theorem ι_mul_mem_exteriorPower_anticomm {n : ℕ} (v : V) {x : ExteriorAlgebra k V}
    (hx : x ∈ ⋀[k]^n V) :
    ExteriorAlgebra.ι k v * x = ((-1 : ℤ) ^ n) • (x * ExteriorAlgebra.ι k v) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k n] at hx
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [mul_add, add_mul, smul_add, ha, hb])
    (fun c a _ ha => by rw [mul_smul_comm, smul_mul_assoc, smul_comm, ha]) hx
  rintro _ ⟨w, rfl⟩
  have h := ExteriorAlgebra.ι_mul_ιMulti_anticomm (R := k) v w
  simpa [Units.smul_def] using h

/-- `formIdealSubmodule T` is closed under right multiplication in `ExteriorAlgebra k V`. -/
theorem formIdealSubmodule_mul_right {s : ℕ} (T : Submodule k (V [⋀^Fin s]→ₗ[k] k))
    {x : ExteriorAlgebra k V} (hx : x ∈ formIdealSubmodule T) (z : ExteriorAlgebra k V) :
    x * z ∈ formIdealSubmodule T := by
  intro y τ hτ
  rw [mul_assoc]
  exact hx (z * y) τ hτ

/-- `formIdealSubmodule T` is homogeneous: every graded component of `x ∈ I(T)` lies in `I(T)`. -/
theorem formIdealSubmodule_homogeneous {s : ℕ} (T : Submodule k (V [⋀^Fin s]→ₗ[k] k))
    {x : ExteriorAlgebra k V} (hx : x ∈ formIdealSubmodule T) (n : ℕ) :
    ((DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x n : ⋀[k]^n V) : ExteriorAlgebra k V) ∈
      formIdealSubmodule T := by
  classical
  intro y τ hτ
  have hy_sum := DirectSum.sum_support_decompose (fun i : ℕ => ⋀[k]^i V) y
  rw [← hy_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  set yj : ExteriorAlgebra k V := (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) y j).1
  have hyj_mem : yj ∈ ⋀[k]^j V := (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) y j).2
  by_cases hnj : n + j = s
  · have hxy := hx yj τ hτ
    have hx_sum := DirectSum.sum_support_decompose (fun i : ℕ => ⋀[k]^i V) x
    rw [← hx_sum, Finset.sum_mul, map_sum] at hxy
    have hother : ∀ i ∈ (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x).support,
        i ≠ n →
        formEval τ (((DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x i).1) * yj) = 0 := by
      intro i _ hin
      apply formEval_eq_zero_of_mem_exteriorPower_ne τ (i := i + j) (by omega)
      exact SetLike.GradedMul.mul_mem (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x i).2 hyj_mem
    by_cases hn_mem : n ∈ (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x).support
    · rw [Finset.sum_eq_single n (fun i hi hin => hother i hi hin) (fun h => absurd hn_mem h)] at hxy
      exact hxy
    · have hzero : DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x n = 0 :=
        DFinsupp.notMem_support_iff.mp hn_mem
      simp [hzero]
  · exact formEval_eq_zero_of_mem_exteriorPower_ne τ (i := n + j) hnj
      (SetLike.GradedMul.mul_mem (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x n).2 hyj_mem)

/-- `formIdealSubmodule T` is closed under left multiplication in `ExteriorAlgebra k V`. -/
theorem formIdealSubmodule_mul_left {s : ℕ} (T : Submodule k (V [⋀^Fin s]→ₗ[k] k))
    {x : ExteriorAlgebra k V} (hx : x ∈ formIdealSubmodule T) (z : ExteriorAlgebra k V) :
    z * x ∈ formIdealSubmodule T := by
  classical
  induction z using ExteriorAlgebra.induction generalizing x with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (formIdealSubmodule T).smul_mem r hx
  | ι v =>
    have hx_sum := DirectSum.sum_support_decompose (fun i : ℕ => ⋀[k]^i V) x
    rw [← hx_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro n _
    have hxn_mem : (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x n).1 ∈
        formIdealSubmodule T := formIdealSubmodule_homogeneous T hx n
    rw [ι_mul_mem_exteriorPower_anticomm v (DirectSum.decompose (fun i : ℕ => ⋀[k]^i V) x n).2]
    have hmul := formIdealSubmodule_mul_right T hxn_mem (ExteriorAlgebra.ι k v)
    intro y τ hτ
    rw [smul_mul_assoc, map_zsmul, hmul y τ hτ, smul_zero]
  | mul a b iha ihb =>
    rw [mul_assoc]
    exact iha (ihb hx)
  | add a b iha ihb =>
    rw [add_mul]
    exact (formIdealSubmodule T).add_mem (iha hx) (ihb hx)

/-- For `s + 1`, `v ∈ contractionKer τ` iff `AlternatingMap.curryLeft τ v = 0`. -/
theorem mem_contractionKer_iff_curryLeft {s : ℕ} (τ : V [⋀^Fin (s + 1)]→ₗ[k] k) (v : V) :
    v ∈ contractionKer τ ↔ AlternatingMap.curryLeft τ v = 0 := by
  constructor
  · intro hv
    ext w
    have h := hv (ExteriorAlgebra.ιMulti k s w)
    rw [formEval_ι_mul, formEval_ιMulti] at h
    exact h
  · intro h y
    rw [formEval_ι_mul, h, formEval_zero]
    rfl

/-- Contraction by a fixed vector `x : V` as a `k`-linear map on alternating `(s + 1)`-forms. -/
noncomputable def contractAt {s : ℕ} (x : V) :
    (V [⋀^Fin (s + 1)]→ₗ[k] k) →ₗ[k] (V [⋀^Fin s]→ₗ[k] k) where
  toFun τ := AlternatingMap.curryLeft τ x
  map_add' τ₁ τ₂ := by ext v; rfl
  map_smul' c τ := by ext v; rfl

/-- Left multiplication by `ι k x` induces an endomorphism of `FormAlgebra T` squaring to zero. -/
noncomputable def formAlgMulLeft {s : ℕ} (T : Submodule k (V [⋀^Fin s]→ₗ[k] k)) (x : V) :
    FormAlgebra T →ₗ[k] FormAlgebra T :=
  Submodule.mapQ (formIdealSubmodule T) (formIdealSubmodule T)
    (LinearMap.mulLeft k (ExteriorAlgebra.ι k x))
    (fun _ hu => formIdealSubmodule_mul_left T hu (ExteriorAlgebra.ι k x))

/-- `formAlgMulLeft T x` squares to zero because `ι k x * ι k x = 0`. -/
theorem formAlgMulLeft_comp_self {s : ℕ} (T : Submodule k (V [⋀^Fin s]→ₗ[k] k)) (x : V) :
    (formAlgMulLeft T x).comp (formAlgMulLeft T x) = 0 := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ u =>
    change Submodule.Quotient.mk (ExteriorAlgebra.ι k x * (ExteriorAlgebra.ι k x * u)) = 0
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, Submodule.Quotient.mk_zero]

/-- Contraction algebra dimension bound: for any subspace `T` of alternating `(s + 1)`-forms
and any `x : V`, the algebra of the contracted subspace `T.map (contractAt x)` has dimension
at most half of `dim FormAlgebra T`. -/
theorem two_mul_finrank_contraction_le [Module.Finite k V]
    {s : ℕ} (T : Submodule k (V [⋀^Fin (s + 1)]→ₗ[k] k)) (x : V) :
    2 * Module.finrank k (FormAlgebra (T.map (contractAt x))) ≤
      Module.finrank k (FormAlgebra T) := by
  have : Module.Finite k (ExteriorAlgebra k V) := by
    let b := Module.finBasis k V
    exact Module.Finite.of_basis b.ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  let f : ExteriorAlgebra k V →ₗ[k] FormAlgebra T :=
    (formAlgMulLeft T x).comp (formIdealSubmodule T).mkQ
  have hker : LinearMap.ker f = formIdealSubmodule (T.map (contractAt x)) := by
    ext u
    have happly : f u = Submodule.Quotient.mk (ExteriorAlgebra.ι k x * u) := rfl
    rw [LinearMap.mem_ker, happly, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hu y η hη
      rcases hη with ⟨τ, hτ, rfl⟩
      have h := hu y τ hτ
      rw [mul_assoc, formEval_ι_mul] at h
      exact h
    · intro hu y τ hτ
      rw [mul_assoc, formEval_ι_mul]
      exact hu y (contractAt x τ) ⟨τ, hτ, rfl⟩
  have heq : Module.finrank k (FormAlgebra (T.map (contractAt x))) =
      Module.finrank k (LinearMap.range f) := by
    calc Module.finrank k (FormAlgebra (T.map (contractAt x)))
        = Module.finrank k (ExteriorAlgebra k V ⧸ LinearMap.ker f) :=
            LinearEquiv.finrank_eq (Submodule.quotEquivOfEq _ _ hker.symm)
      _ = Module.finrank k (LinearMap.range f) :=
            LinearEquiv.finrank_eq (f.quotKerEquivRange)
  have hrange_eq : LinearMap.range f = LinearMap.range (formAlgMulLeft T x) := by
    rw [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top]
  have hle_ker : LinearMap.range (formAlgMulLeft T x) ≤ LinearMap.ker (formAlgMulLeft T x) := by
    rintro _ ⟨q, rfl⟩
    rw [LinearMap.mem_ker]
    have h0 := LinearMap.congr_fun (formAlgMulLeft_comp_self T x) q
    simpa using h0
  have h1 : Module.finrank k (LinearMap.range (formAlgMulLeft T x)) ≤
      Module.finrank k (LinearMap.ker (formAlgMulLeft T x)) :=
    Submodule.finrank_mono hle_ker
  have h2 := LinearMap.finrank_range_add_finrank_ker (formAlgMulLeft T x)
  rw [heq, hrange_eq]
  omega

/-- An alternating `s`-form vanishes on any tuple containing an element of `contractionKer τ`. -/
theorem apply_eq_zero_of_mem_contractionKer {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k)
    (v : Fin s → V) (j : Fin s) (hj : v j ∈ contractionKer τ) :
    τ v = 0 := by
  cases s with
  | zero => exact j.elim0
  | succ m =>
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    have hperm := τ.map_perm v σ
    have h0 : τ (v ∘ σ) = 0 := by
      have hcur : AlternatingMap.curryLeft τ (v j) = 0 :=
        (mem_contractionKer_iff_curryLeft τ (v j)).mp hj
      have hcons : v ∘ σ = Fin.cons (v j) (Matrix.vecTail (v ∘ σ)) := by
        ext i
        refine Fin.cases ?_ (fun r => rfl) i
        simp [σ]
      rw [hcons]
      exact congrFun (congrArg DFunLike.coe hcur) (Matrix.vecTail (v ∘ σ))
    rw [h0] at hperm
    have hu : ((Equiv.Perm.sign σ : ℤ) : k) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have : ((Equiv.Perm.sign σ : ℤ) : k) * τ v = 0 := by
      simpa [Units.smul_def, zsmul_eq_mul] using hperm.symm
    exact (mul_eq_zero.mp this).resolve_left hu

/-- If two tuples agree modulo `contractionKer τ`, then `τ` takes the same value on them. -/
theorem apply_eq_of_sub_mem_contractionKer {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k)
    (u v : Fin s → V) (h : ∀ i, u i - v i ∈ contractionKer τ) :
    τ u = τ v := by
  have aux : ∀ n : ℕ, n ≤ s →
      τ (fun i => if i.1 < n then u i else v i) = τ v := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      let idx : Fin s := ⟨n, hn⟩
      let w : Fin s → V := fun i => if i.1 < n then u i else v i
      have hupd1 : (fun i : Fin s => if i.1 < n + 1 then u i else v i) =
          Function.update w idx (v idx + (u idx - v idx)) := by
        ext i
        by_cases hi : i = idx
        · subst hi; simp [idx]
        · have hne : i.1 ≠ n := fun heq => hi (Fin.ext heq)
          have hiff : i.1 < n + 1 ↔ i.1 < n := by omega
          simp [w, Function.update_of_ne hi, hiff]
      have hupd2 : w = Function.update w idx (v idx) := by
        ext i
        by_cases hi : i = idx
        · subst hi; simp [w, idx]
        · simp [Function.update_of_ne hi]
      rw [hupd1, τ.map_update_add, ← hupd2, ih (Nat.le_of_succ_le hn)]
      have hz : τ (Function.update w idx (u idx - v idx)) = 0 := by
        apply apply_eq_zero_of_mem_contractionKer τ _ idx
        simpa using h idx
      rw [hz, add_zero]
  have hfull := aux s le_rfl
  simpa [Fin.is_lt] using hfull

/-- Helper: `LinearMap.pi φ` is surjective and has kernel `contractionKer (wedgeLinearForms φ)`
whenever `wedgeLinearForms φ ≠ 0`. -/
theorem wedgeLinearForms_pi_surj_and_ker {s : ℕ} (φ : Fin s → (V →ₗ[k] k))
    (hne : wedgeLinearForms φ ≠ 0) :
    Function.Surjective (LinearMap.pi φ) ∧
      LinearMap.ker (LinearMap.pi φ) = contractionKer (wedgeLinearForms φ) := by
  let L : V →ₗ[k] (Fin s → k) := LinearMap.pi φ
  have hsurj : Function.Surjective L := by
    have hex : ∃ w : Fin s → V, wedgeLinearForms φ w ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (AlternatingMap.ext h)
    obtain ⟨w, hw⟩ := hex
    have hdet : IsUnit ((Pi.basisFun k (Fin s)).det (L ∘ w)) := by
      rw [Pi.basisFun_det]
      exact isUnit_iff_ne_zero.mpr hw
    have hspan := ((Pi.basisFun k (Fin s)).is_basis_iff_det (v := L ∘ w)).mpr hdet |>.2
    intro y
    have hy : y ∈ Submodule.span k (Set.range (L ∘ w)) := by rw [hspan]; trivial
    have hle : Submodule.span k (Set.range (L ∘ w)) ≤ LinearMap.range L := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨w i, rfl⟩
    exact hle hy
  refine ⟨hsurj, ?_⟩
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    cases s with
    | zero =>
      intro y
      have h0 : ∀ n, ∀ w : Fin n → V,
          formEval (wedgeLinearForms φ) (ExteriorAlgebra.ι k v * ExteriorAlgebra.ιMulti k n w) = 0 := by
        intro n w
        have hmul : ExteriorAlgebra.ι k v * ExteriorAlgebra.ιMulti k n w =
            ExteriorAlgebra.ιMulti k (n + 1) (Fin.cons v w) := by
          rw [ExteriorAlgebra.ιMulti_succ_apply]; rfl
        rw [hmul]
        exact formEval_ιMulti_of_ne _ (Nat.succ_ne_zero n) _
      have hy_top : y ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
      rw [← ExteriorAlgebra.ιMulti_span k] at hy_top
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hy_top
      rintro _ ⟨⟨n, w⟩, rfl⟩
      exact h0 n w
    | succ m =>
      rw [mem_contractionKer_iff_curryLeft]
      ext w
      change Matrix.detRowAlternating (L ∘ Fin.cons v w) = 0
      exact Matrix.detRowAlternating.map_coord_zero (0 : Fin (m + 1)) (by simpa [L] using hv)
  · intro hv
    by_contra hLv
    cases s with
    | zero => exact hLv (Subsingleton.elim _ _)
    | succ m =>
      have hex : ∃ b : Module.Basis (Fin (m + 1)) k (Fin (m + 1) → k), b 0 = L v := by
        let K1 : Submodule k (Fin (m + 1) → k) := Submodule.span k {L v}
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl K1
        have hK1_dim : Module.finrank k K1 = 1 := finrank_span_singleton hLv
        have hC_dim : Module.finrank k C = m := by
          have hsum := Submodule.finrank_add_eq_of_isCompl hC
          simp only [Module.finrank_fin_fun] at hsum
          omega
        let bC : Module.Basis (Fin m) k C := Module.finBasisOfFinrankEq k C hC_dim
        let f : (Fin (m + 1) → k) := L v
        let vec : Fin (m + 1) → (Fin (m + 1) → k) := Fin.cons f (fun i => (bC i).1)
        have hli : LinearIndependent k vec := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_succ] at hg
          have hmem1 : g 0 • f ∈ K1 := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          have hmem2 : ∑ i : Fin m, g i.succ • (bC i).1 ∈ C :=
            Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bC i).2
          have h12 : g 0 • f = -(∑ i : Fin m, g i.succ • (bC i).1) := eq_neg_of_add_eq_zero_left hg
          have hzero1 : g 0 • f = 0 := by
            have hmemC : g 0 • f ∈ C := by rw [h12]; exact Submodule.neg_mem _ hmem2
            exact hC.disjoint.le_bot ⟨hmem1, hmemC⟩
          have hg0 : g 0 = 0 := (smul_eq_zero.mp hzero1).resolve_right hLv
          have hzero2 : ∑ i : Fin m, g i.succ • bC i = 0 := by
            apply Subtype.ext
            simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
            simpa [vec, hg0] using hg
          have hgsucc : ∀ i : Fin m, g i.succ = 0 :=
            Fintype.linearIndependent_iff.mp bC.linearIndependent (fun i => g i.succ) hzero2
          intro i
          exact Fin.cases hg0 hgsucc i
        refine ⟨Module.Basis.mk hli ?_, ?_⟩
        · have hcard : Module.finrank k (Submodule.span k (Set.range vec)) = Module.finrank k (Fin (m + 1) → k) := by
            rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
          exact (Submodule.eq_top_of_finrank_eq hcard).ge
        · simp [vec, f]
      obtain ⟨b, hb0⟩ := hex
      choose u hu using fun i : Fin (m + 1) => hsurj (b i)
      let w : Fin (m + 1) → V := Function.update u 0 v
      have hLw : L ∘ w = b := by
        ext i j
        by_cases hi : i = 0
        · subst hi; simp [w, hb0]
        · simp [w, Function.update_of_ne hi, hu i]
      have hdet_ne : wedgeLinearForms φ w ≠ 0 := by
        change Matrix.detRowAlternating (L ∘ w) ≠ 0
        rw [hLw, ← Pi.basisFun_det]
        exact (Pi.basisFun k (Fin (m + 1))).isUnit_det b |>.ne_zero
      have hdet_eq : wedgeLinearForms φ w = 0 := by
        apply apply_eq_zero_of_mem_contractionKer _ w 0
        simpa [w] using hv
      exact hdet_ne hdet_eq

/-- A nonzero alternating `s`-form (`s ≥ 1`) on a finite-dimensional space is a volume form iff
its effective space `V ⧸ contractionKer τ` has dimension `s`. -/
theorem isVolumeForm_iff_finrank_effective_eq [Module.Finite k V]
    {s : ℕ} (hs : 1 ≤ s) (τ : V [⋀^Fin s]→ₗ[k] k) (hτ : τ ≠ 0) :
    IsVolumeForm τ ↔ Module.finrank k (V ⧸ contractionKer τ) = s := by
  constructor
  · rintro ⟨_, φ, rfl⟩
    obtain ⟨hsurj, hker⟩ := wedgeLinearForms_pi_surj_and_ker φ hτ
    let L := LinearMap.pi φ
    have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
    calc Module.finrank k (V ⧸ contractionKer (wedgeLinearForms φ))
        = Module.finrank k (V ⧸ LinearMap.ker L) :=
            LinearEquiv.finrank_eq (Submodule.quotEquivOfEq _ _ hker.symm)
      _ = Module.finrank k (LinearMap.range L) :=
            LinearEquiv.finrank_eq L.quotKerEquivRange
      _ = Module.finrank k (⊤ : Submodule k (Fin s → k)) := by rw [hrange]
      _ = Module.finrank k (Fin s → k) := finrank_top k (Fin s → k)
      _ = s := Module.finrank_fin_fun k
  · intro hdim
    refine ⟨hτ, ?_⟩
    let b : Module.Basis (Fin s) k (V ⧸ contractionKer τ) :=
      Module.finBasisOfFinrankEq k (V ⧸ contractionKer τ) hdim
    let π : V →ₗ[k] (V ⧸ contractionKer τ) := (contractionKer τ).mkQ
    obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    let τbar : (V ⧸ contractionKer τ) [⋀^Fin s]→ₗ[k] k := τ.compLinearMap σ
    have hτ_eq : ∀ v : Fin s → V, τ v = τbar (π ∘ v) := by
      intro v
      apply apply_eq_of_sub_mem_contractionKer τ v (σ ∘ π ∘ v)
      intro i
      rw [← Submodule.Quotient.mk_eq_zero]
      change π (v i - σ (π (v i))) = 0
      rw [map_sub]
      have h1 := LinearMap.congr_fun hσ (π (v i))
      simp [LinearMap.comp_apply] at h1
      rw [h1, sub_self]
    have hbar_eq := τbar.eq_smul_basis_det b
    set c : k := τbar b
    let φ0 : Fin s → (V →ₗ[k] k) := fun i => (b.coord i).comp π
    have hdet_eq : ∀ v : Fin s → V, b.det (π ∘ v) = wedgeLinearForms φ0 v := by
      intro v
      rw [b.det_apply]
      change Matrix.det (Matrix.of fun i j => b.repr (π (v j)) i) =
        Matrix.det (Matrix.of fun i j => (b.coord j) (π (v i)))
      rw [← Matrix.det_transpose]
      congr 1
    have hc_ne : c ≠ 0 := by
      intro hc
      apply hτ
      ext v
      rw [hτ_eq v, hbar_eq, hc, zero_smul]
      rfl
    let i0 : Fin s := ⟨0, hs⟩
    let φ : Fin s → (V →ₗ[k] k) := Function.update φ0 i0 (c • φ0 i0)
    refine ⟨φ, ?_⟩
    ext v
    rw [hτ_eq v, hbar_eq, smul_apply, hdet_eq v]
    change c * Matrix.det (Matrix.of fun r col => φ0 col (v r)) =
      Matrix.det (Matrix.of fun r col => φ col (v r))
    have hmat : Matrix.of (fun r col => φ col (v r)) =
        Matrix.updateCol (Matrix.of fun r col => φ0 col (v r)) i0 (c • fun r => φ0 i0 (v r)) := by
      ext r col
      by_cases hcol : col = i0
      · subst hcol; simp [φ]
      · simp [φ, Function.update_of_ne hcol, Matrix.updateCol_ne hcol]
    rw [hmat, Matrix.det_updateCol_smul]
    have hmat2 : Matrix.updateCol (Matrix.of fun r col => φ0 col (v r)) i0 (fun r => φ0 i0 (v r)) =
        Matrix.of (fun r col => φ0 col (v r)) := by
      ext r col
      by_cases hcol : col = i0
      · subst hcol; simp
      · simp [Matrix.updateCol_ne hcol]
    rw [hmat2]

/-- For a volume `s`-form `τ` on a finite-dimensional space, `dim M(τ) = 2 ^ s`. -/
theorem finrank_singleFormAlgebra_of_volume [Module.Finite k V]
    {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k) (hvol : IsVolumeForm τ) :
    Module.finrank k (SingleFormAlgebra τ) = 2 ^ s := by
  rcases hvol with ⟨hτ, φ, rfl⟩
  obtain ⟨hsurj, _⟩ := wedgeLinearForms_pi_surj_and_ker φ hτ
  let L : V →ₗ[k] (Fin s → k) := LinearMap.pi φ
  let F : ExteriorAlgebra k V →ₐ[k] ExteriorAlgebra k (Fin s → k) := ExteriorAlgebra.map L
  have hFsurj : Function.Surjective F := by
    intro y
    have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k (Fin s → k))) := trivial
    rw [← ExteriorAlgebra.ιMulti_span k] at hy
    refine Submodule.span_induction ?_ ⟨0, map_zero F⟩
      (fun a b _ _ ⟨x, hx⟩ ⟨z, hz⟩ => ⟨x + z, by rw [map_add, hx, hz]⟩)
      (fun c a _ ⟨x, hx⟩ => ⟨c • x, by rw [map_smul, hx]⟩) hy
    rintro _ ⟨⟨n, w⟩, rfl⟩
    choose u hu using fun i => hsurj (w i)
    refine ⟨ExteriorAlgebra.ιMulti k n u, ?_⟩
    simp only [F, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext i
    exact hu i
  let detForm : (Fin s → k) [⋀^Fin s]→ₗ[k] k := Matrix.detRowAlternating
  have heval : ∀ z : ExteriorAlgebra k V,
      formEval (wedgeLinearForms φ) z = formEval detForm (F z) := by
    intro z
    have hz : z ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
    rw [← ExteriorAlgebra.ιMulti_span k] at hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun c a _ ha => by simp [ha]) hz
    rintro _ ⟨⟨n, w⟩, rfl⟩
    simp only [F, ExteriorAlgebra.map_apply_ιMulti]
    by_cases hn : n = s
    · subst hn
      rw [formEval_ιMulti, formEval_ιMulti]
      rfl
    · rw [formEval_ιMulti_of_ne _ hn, formEval_ιMulti_of_ne _ hn]
  have hker : LinearMap.ker F.toLinearMap =
      formIdealSubmodule (Submodule.span k ({wedgeLinearForms φ} : Set _)) := by
    ext z
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    constructor
    · intro hz y η hη
      rw [Submodule.mem_span_singleton] at hη
      rcases hη with ⟨c, rfl⟩
      have hsmul : formEval (c • wedgeLinearForms φ) (z * y) =
          c * formEval (wedgeLinearForms φ) (z * y) := by
        have h1 : formEval (c • wedgeLinearForms φ) = c • formEval (wedgeLinearForms φ) := by
          simp only [formEval, ← map_smul]
          congr 1
          ext i v
          by_cases hi : i = s
          · subst hi; simp
          · simp [hi]
        rw [h1, LinearMap.smul_apply, smul_eq_mul]
      rw [hsmul, heval, map_mul, hz, zero_mul, map_zero, mul_zero]
    · intro hz
      let e := Pi.basisFun k (Fin s)
      let B := e.ExteriorAlgebra
      -- Show every coefficient of F z in basis B is 0
      apply B.repr.injective
      ext S
      rw [map_zero, zero_apply]
      -- Multiply F z by B Sᶜ
      obtain ⟨y, hy⟩ := hFsurj (B Sᶜ)
      have h0 : formEval detForm (F z * B Sᶜ) = 0 := by
        rw [← hy, ← map_mul, ← heval]
        exact hz y (wedgeLinearForms φ) (Submodule.subset_span rfl)
      have hsum := B.sum_repr (F z)
      rw [← hsum, Finset.sum_mul, map_sum] at h0
      have hterm : ∀ T : Finset (Fin s), T ≠ S →
          formEval detForm ((B.repr (F z) T • B T) * B Sᶜ) = 0 := by
        intro T hTS
        rw [smul_mul_assoc, map_smul]
        by_cases hdisj : Disjoint T Sᶜ
        · have hsub : T ⊆ S := fun a ha => by
            by_contra hna
            exact Finset.disjoint_left.mp hdisj ha (Finset.mem_compl.mpr hna)
          have hcard_lt : T.card + Sᶜ.card < s := by
            have hlt : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTS⟩)
            have hadd : S.card + Sᶜ.card = s := by simp
            omega
          let pT : Set.powersetCard (Fin s) T.card := Set.powersetCard.ofCard rfl
          let pSc : Set.powersetCard (Fin s) Sᶜ.card := Set.powersetCard.ofCard rfl
          have hmul := ExteriorAlgebra.basis_mul_of_disjoint e pT pSc hdisj
          change B T * B Sᶜ = _ at hmul
          rw [hmul, Units.smul_def, map_zsmul]
          have hne_s : T.card + Sᶜ.card ≠ s := Nat.ne_of_lt hcard_lt
          have hz0 : formEval detForm (B (Set.powersetCard.disjUnion (s := pT) (t := pSc) hdisj).val) = 0 := by
            rw [ExteriorAlgebra.basis_apply_powersetCard e (Set.powersetCard.disjUnion (s := pT) (t := pSc) hdisj)]
            exact formEval_ιMulti_of_ne detForm hne_s _
          rw [hz0, smul_zero, smul_zero]
        · let pT : Set.powersetCard (Fin s) T.card := Set.powersetCard.ofCard rfl
          let pSc : Set.powersetCard (Fin s) Sᶜ.card := Set.powersetCard.ofCard rfl
          have hmul := ExteriorAlgebra.basis_mul_of_not_disjoint e pT pSc hdisj
          change B T * B Sᶜ = 0 at hmul
          rw [hmul, map_zero, smul_zero]
      rw [Finset.sum_eq_single S (fun T _ hTS => hterm T hTS) (fun h => absurd (Finset.mem_univ S) h)] at h0
      rw [smul_mul_assoc, map_smul, smul_eq_mul] at h0
      have hdisj : Disjoint S Sᶜ := disjoint_compl_right
      let pS : Set.powersetCard (Fin s) S.card := Set.powersetCard.ofCard rfl
      let pSc : Set.powersetCard (Fin s) Sᶜ.card := Set.powersetCard.ofCard rfl
      have hmul := ExteriorAlgebra.basis_mul_of_disjoint e pS pSc hdisj
      change B S * B Sᶜ = _ at hmul
      rw [hmul, Units.smul_def, map_zsmul] at h0
      have hcard : S.card + Sᶜ.card = s := by simp
      have htop_ne : formEval detForm (B (Set.powersetCard.disjUnion (s := pS) (t := pSc) hdisj).val) ≠ 0 := by
        rw [ExteriorAlgebra.basis_apply_powersetCard e (Set.powersetCard.disjUnion (s := pS) (t := pSc) hdisj)]
        have hdisj_val : (Set.powersetCard.disjUnion (s := pS) (t := pSc) hdisj).val = Finset.univ := by
          simp [Set.powersetCard.disjUnion, pS, pSc]
        have hord : ∀ (m : ℕ) (hm : m = s) (P : Set.powersetCard (Fin s) m),
            P.val = Finset.univ →
            formEval detForm (ExteriorAlgebra.ιMulti_family k m e P) ≠ 0 := by
          intro m hm P hP
          subst hm
          rw [ExteriorAlgebra.ιMulti_family, formEval_ιMulti]
          have hinj : Function.Injective (Set.powersetCard.ofFinEmbEquiv.symm P) :=
            (Set.powersetCard.ofFinEmbEquiv.symm P).injective
          let σ : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
          have hcomp : (e ∘ (Set.powersetCard.ofFinEmbEquiv.symm P)) = (e ∘ σ) := rfl
          rw [hcomp]
          change Matrix.detRowAlternating (e ∘ σ) ≠ 0
          rw [← Pi.basisFun_det, AlternatingMap.map_perm, Module.Basis.det_self]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        exact hord (S.card + Sᶜ.card) hcard _ hdisj_val
      have hunit_ne : (((Set.powersetCard.permOfDisjoint (s := pS) (t := pSc) hdisj).sign : ℤ) •
          formEval detForm (B (Set.powersetCard.disjUnion (s := pS) (t := pSc) hdisj).val)) ≠ 0 := by
        rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := pS) (t := pSc) hdisj).sign with h | h
        · simpa [h] using htop_ne
        · simpa [h] using htop_ne
      exact (mul_eq_zero.mp h0).resolve_right hunit_ne
  have hrange : LinearMap.range F.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hFsurj
  calc Module.finrank k (SingleFormAlgebra (wedgeLinearForms φ))
      = Module.finrank k (ExteriorAlgebra k V ⧸ LinearMap.ker F.toLinearMap) :=
          LinearEquiv.finrank_eq (Submodule.quotEquivOfEq _ _ hker.symm)
    _ = Module.finrank k (LinearMap.range F.toLinearMap) :=
          LinearEquiv.finrank_eq F.toLinearMap.quotKerEquivRange
    _ = Module.finrank k (⊤ : Submodule k (ExteriorAlgebra k (Fin s → k))) := by rw [hrange]
    _ = Module.finrank k (ExteriorAlgebra k (Fin s → k)) := finrank_top k _
    _ = Fintype.card (Finset (Fin s)) := Module.finrank_eq_card_basis (Pi.basisFun k (Fin s)).ExteriorAlgebra
    _ = 2 ^ s := by simp

/-- Helper: scaling an `AlternatingMap` pulls out of `formEval`. -/
theorem formEval_smul {s : ℕ} (c : k) (τ : V [⋀^Fin s]→ₗ[k] k) (z : ExteriorAlgebra k V) :
    formEval (c • τ) z = c * formEval τ z := by
  have h1 : formEval (c • τ) = c • formEval τ := by
    simp only [formEval, ← map_smul]
    congr 1
    ext i v
    by_cases hi : i = s
    · subst hi; simp
    · simp [hi]
  rw [h1, LinearMap.smul_apply, smul_eq_mul]

/-- Helper: `z ∈ formIdealSubmodule (span {τ})` iff `∀ y, formEval τ (z * y) = 0`. -/
theorem mem_formIdealSubmodule_singleton {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k)
    (z : ExteriorAlgebra k V) :
    z ∈ formIdealSubmodule (Submodule.span k ({τ} : Set _)) ↔
      ∀ y : ExteriorAlgebra k V, formEval τ (z * y) = 0 := by
  constructor
  · intro hz y
    exact hz y τ (Submodule.subset_span rfl)
  · intro hz y η hη
    rw [Submodule.mem_span_singleton] at hη
    rcases hη with ⟨c, rfl⟩
    rw [formEval_smul, hz y, mul_zero]

/-- Helper: expanding `τ` on a tuple of sums `u i + w i` produces a nonzero evaluation
on a tuple choosing either `u i` or `w i` at each slot. -/
theorem exists_choice_apply_ne_zero {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k)
    (u w : Fin s → V) (hne : τ (fun i => u i + w i) ≠ 0) :
    ∃ mask : Fin s → Bool, τ (fun i => if mask i then u i else w i) ≠ 0 := by
  have aux : ∀ n : ℕ, n ≤ s →
      (∀ mask : Fin s → Bool,
        (∀ i : Fin s, n ≤ i.1 → mask i = true) →
        τ (fun i => if i.1 < n then (if mask i then u i else w i) else u i + w i) = 0) →
      τ (fun i => u i + w i) = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ hall
      simpa using hall (fun _ => true) (fun _ _ => rfl)
    | succ n ih =>
      intro hn hall
      apply ih (Nat.le_of_succ_le hn)
      intro mask hmask
      let idx : Fin s := ⟨n, hn⟩
      set base : Fin s → V := fun i => if i.1 < n then (if mask i then u i else w i) else u i + w i
      have hsplit : base = Function.update base idx (u idx + w idx) := by
        ext i
        by_cases hi : i = idx
        · subst hi; simp [base, idx]
        · simp [Function.update_of_ne hi]
      rw [hsplit, τ.map_update_add]
      have h1 : τ (Function.update base idx (u idx)) = 0 := by
        let mask1 : Fin s → Bool := Function.update mask idx true
        have heq1 : Function.update base idx (u idx) =
            fun i => if i.1 < n + 1 then (if mask1 i then u i else w i) else u i + w i := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [mask1, idx]
          · have hne' : i.1 ≠ n := fun h => hi (Fin.ext h)
            have hlt : i.1 < n + 1 ↔ i.1 < n := by omega
            simp [base, mask1, Function.update_of_ne hi, hlt]
        rw [heq1]
        apply hall mask1
        intro i hi
        have hne_i : i ≠ idx := fun h => by
          have := congrArg Fin.val h; dsimp [idx] at this; omega
        dsimp only [mask1]
        rw [Function.update_of_ne hne_i]
        exact hmask i (by omega)
      have h2 : τ (Function.update base idx (w idx)) = 0 := by
        let mask2 : Fin s → Bool := Function.update mask idx false
        have heq2 : Function.update base idx (w idx) =
            fun i => if i.1 < n + 1 then (if mask2 i then u i else w i) else u i + w i := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [mask2, idx]
          · have hne' : i.1 ≠ n := fun h => hi (Fin.ext h)
            have hlt : i.1 < n + 1 ↔ i.1 < n := by omega
            simp [base, mask2, Function.update_of_ne hi, hlt]
        rw [heq2]
        apply hall mask2
        intro i hi
        have hne_i : i ≠ idx := fun h => by
          have := congrArg Fin.val h; dsimp [idx] at this; omega
        dsimp only [mask2]
        rw [Function.update_of_ne hne_i]
        exact hmask i (by omega)
      rw [h1, h2, add_zero]
  by_contra hall
  push Not at hall
  exact hne (aux s le_rfl (fun mask _ => by simpa [Fin.is_lt] using hall mask))

/-- Helper: if `τ (fun i => if P i then c i else ∑ j, a i j • e j) ≠ 0`, then we can replace
each `P i = false` entry by a single basis vector `e (idx i)` while keeping `τ ≠ 0`. -/
theorem exists_basis_choice_apply_ne_zero {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k)
    (P : Fin s → Bool) (c : Fin s → V) (e : Fin s → V) (a : Fin s → Fin s → k)
    (hne : τ (fun i => if P i then c i else ∑ j : Fin s, a i j • e j) ≠ 0) :
    ∃ f : Fin s → Fin s, τ (fun i => if P i then c i else e (f i)) ≠ 0 := by
  have aux : ∀ n : ℕ, n ≤ s →
      (∀ f : Fin s → Fin s,
        τ (fun i => if P i then c i else if i.1 < n then e (f i) else ∑ j : Fin s, a i j • e j) = 0) →
      τ (fun i => if P i then c i else ∑ j : Fin s, a i j • e j) = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ hall
      simpa using hall (fun i => i)
    | succ n ih =>
      intro hn hall
      apply ih (Nat.le_of_succ_le hn)
      intro f
      let idx : Fin s := ⟨n, hn⟩
      by_cases hP : P idx = true
      · have heq : (fun i : Fin s => if P i then c i else if i.1 < n then e (f i) else ∑ j, a i j • e j) =
            (fun i : Fin s => if P i then c i else if i.1 < n + 1 then e (f i) else ∑ j, a i j • e j) := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [hP]
          · have hne' : i.1 ≠ n := fun h => hi (Fin.ext h)
            have hlt : i.1 < n + 1 ↔ i.1 < n := by omega
            simp [hlt]
        rw [heq]
        exact hall f
      · have hPf : P idx = false := Bool.eq_false_iff.mpr hP
        let base : Fin s → V := fun i => if P i then c i else if i.1 < n then e (f i) else ∑ j, a i j • e j
        have hupd : base = Function.update base idx (∑ j : Fin s, a idx j • e j) := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [base, hPf, idx]
          · simp [Function.update_of_ne hi]
        change τ base = 0
        rw [hupd, τ.map_update_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [τ.map_update_smul]
        have hz : τ (Function.update base idx (e j)) = 0 := by
          have heq : Function.update base idx (e j) =
              fun i => if P i then c i else if i.1 < n + 1 then e (Function.update f idx j i) else ∑ r, a i r • e r := by
            ext i
            by_cases hi : i = idx
            · subst hi; simp [hPf, idx]
            · have hne' : i.1 ≠ n := fun h => hi (Fin.ext h)
              have hlt : i.1 < n + 1 ↔ i.1 < n := by omega
              simp [base, Function.update_of_ne hi, hlt]
          rw [heq]
          exact hall (Function.update f idx j)
        rw [hz, smul_zero]
  by_contra hall
  push Not at hall
  exact hne (aux s le_rfl (fun f => by simpa [Fin.is_lt] using hall f))

/-- Divisor-count lower bound (used in Section 9.1 and Section 6.1): if `τ` is a nonzero
alternating `s`-form (`s ≥ 1`) that is NOT a volume form, then `2^s + 2^(s - 1) ≤ dim M(τ)`. -/
theorem finrank_singleFormAlgebra_nonvolume_ge [Module.Finite k V]
    {s : ℕ} (hs : 1 ≤ s) (τ : V [⋀^Fin s]→ₗ[k] k) (hτ : τ ≠ 0) (hnotvol : ¬ IsVolumeForm τ) :
    2 ^ s + 2 ^ (s - 1) ≤ Module.finrank k (SingleFormAlgebra τ) := by
  classical
  -- Step 1: Pick a tuple e with τ e = 1
  have hex_e : ∃ e : Fin s → V, τ e = 1 := by
    have hne : ∃ w : Fin s → V, τ w ≠ 0 := by
      by_contra h
      push Not at h
      exact hτ (AlternatingMap.ext h)
    obtain ⟨w, hw⟩ := hne
    let i0 : Fin s := ⟨0, hs⟩
    refine ⟨Function.update w i0 ((τ w)⁻¹ • w i0), ?_⟩
    rw [τ.map_update_smul, Function.update_eq_self, smul_eq_mul, inv_mul_cancel₀ hw]
  obtain ⟨e, he1⟩ := hex_e
  -- Step 2: Projection onto P = span(e) and complement C = ker(proj)
  let coord : Fin s → (V →ₗ[k] k) := fun i =>
    { toFun := fun v => τ (Function.update e i v)
      map_add' := fun x y => τ.map_update_add e i x y
      map_smul' := fun c x => τ.map_update_smul e i c x }
  let proj : V →ₗ[k] V :=
    ∑ i : Fin s, (coord i).smulRight (e i)
  have hproj_apply : ∀ v : V, proj v = ∑ i : Fin s, τ (Function.update e i v) • e i := fun v => by
    simp [proj, coord]
  have hproj_e : ∀ j : Fin s, proj (e j) = e j := by
    intro j
    rw [hproj_apply]
    rw [Finset.sum_eq_single j]
    · rw [Function.update_eq_self, he1, one_smul]
    · intro i _ hij
      have h0 : τ (Function.update e i (e j)) = 0 :=
        τ.map_eq_zero_of_eq (Function.update e i (e j)) (i := i) (j := j)
          (by rw [Function.update_self, Function.update_of_ne hij.symm]) hij
      rw [h0, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  let C : Submodule k V := LinearMap.ker proj
  have he_li : LinearIndependent k e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : τ (Function.update e i (∑ j, g j • e j)) = 0 := by rw [hg]; exact τ.map_coord_zero i (by simp)
    rw [τ.map_update_sum] at h0
    rw [Finset.sum_eq_single i] at h0
    · rw [τ.map_update_smul, Function.update_eq_self, he1, smul_eq_mul, mul_one] at h0
      exact h0
    · intro j _ hji
      rw [τ.map_update_smul, τ.map_eq_zero_of_eq (Function.update e i (e j)) (i := i) (j := j)
        (by rw [Function.update_self, Function.update_of_ne hji]) hji.symm, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hC_kill : ∀ c ∈ C, ∀ i : Fin s, τ (Function.update e i c) = 0 := by
    intro c hc i
    have hpc : proj c = 0 := hc
    rw [hproj_apply] at hpc
    exact Fintype.linearIndependent_iff.mp he_li _ hpc i
  have hsub_mem_C : ∀ v : V, v - proj v ∈ C := by
    intro v
    change proj (v - proj v) = 0
    rw [map_sub]
    have hpp : proj (proj v) = proj v := by
      conv_lhs => rw [hproj_apply v]
      rw [map_sum]
      simp_rw [map_smul, hproj_e]
      rw [← hproj_apply v]
    rw [hpp, sub_self]
  -- Step 3: There exists a nonzero evaluation using r ≥ 1 vectors from C and s - r from e
  have hex_C_active : ∃ c0 ∈ C, c0 ∉ contractionKer τ := by
    by_contra hall
    push Not at hall
    have hdim_le : Module.finrank k (V ⧸ contractionKer τ) ≤ s := by
      have hspan : Submodule.span k (Set.range ((contractionKer τ).mkQ ∘ e)) = ⊤ := by
        rw [eq_top_iff]
        intro q _
        induction q using Submodule.Quotient.induction_on with
        | _ v =>
          have hsub : v - proj v ∈ contractionKer τ := hall (v - proj v) (hsub_mem_C v)
          have hmk : Submodule.Quotient.mk v = (contractionKer τ).mkQ (proj v) := by
            change (contractionKer τ).mkQ v = (contractionKer τ).mkQ (proj v)
            rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact hsub
          rw [hmk, hproj_apply, map_sum]
          apply Submodule.sum_mem
          intro i _
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hle := finrank_span_le_card (R := k) (Set.range ((contractionKer τ).mkQ ∘ e))
      rw [hspan, finrank_top] at hle
      exact hle.trans (by
        calc (Set.range ((contractionKer τ).mkQ ∘ e)).toFinset.card
            = Fintype.card (Set.range ((contractionKer τ).mkQ ∘ e)) := Set.toFinset_card _
          _ ≤ Fintype.card (Fin s) := Fintype.card_range_le ((contractionKer τ).mkQ ∘ e)
          _ = s := Fintype.card_fin s)
    have hdim_ge : s ≤ Module.finrank k (V ⧸ contractionKer τ) := by
      have hli_q : LinearIndependent k ((contractionKer τ).mkQ ∘ e) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hmem : ∑ j, g j • e j ∈ contractionKer τ := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change (contractionKer τ).mkQ (∑ j, g j • e j) = 0
          rw [map_sum]
          simpa [map_smul] using hg
        have h0 : τ (Function.update e i (∑ j, g j • e j)) = 0 :=
          apply_eq_zero_of_mem_contractionKer τ _ i (by simpa using hmem)
        rw [τ.map_update_sum, Finset.sum_eq_single i] at h0
        · rw [τ.map_update_smul, Function.update_eq_self, he1, smul_eq_mul, mul_one] at h0
          exact h0
        · intro j _ hji
          rw [τ.map_update_smul, τ.map_eq_zero_of_eq (Function.update e i (e j)) (i := i) (j := j)
            (by rw [Function.update_self, Function.update_of_ne hji]) hji.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      simpa using hli_q.fintype_card_le_finrank
    exact hnotvol ((isVolumeForm_iff_finrank_effective_eq hs τ hτ).mpr (le_antisymm hdim_le hdim_ge))
  -- Build a predicate Good r: ∃ c : Fin r → V, (∀ a, c a ∈ C) ∧ ∃ idx : Fin (s - r) → Fin s,
  --   formEval τ (ιMulti k r c * ιMulti k (s - r) (e ∘ idx)) ≠ 0
  let Good (r : ℕ) : Prop :=
    1 ≤ r ∧ r ≤ s ∧
    ∃ (c : Fin r → V) (idx : Fin (s - r) → Fin s),
      (∀ a, c a ∈ C) ∧
      formEval τ (ExteriorAlgebra.ιMulti k r c * ExteriorAlgebra.ιMulti k (s - r) (e ∘ idx)) ≠ 0
  have hex_good : ∃ r, Good r := by
    obtain ⟨c0, hc0C, hc0_notker⟩ := hex_C_active
    -- Obtain a tuple w with w 0 = c0 and τ w ≠ 0
    have hex_w : ∃ w : Fin s → V, w ⟨0, hs⟩ = c0 ∧ τ w ≠ 0 := by
      cases s with
      | zero => omega
      | succ m =>
        have hcur : AlternatingMap.curryLeft τ c0 ≠ 0 := mt (mem_contractionKer_iff_curryLeft τ c0).mpr hc0_notker
        have hex_tail : ∃ t : Fin m → V, AlternatingMap.curryLeft τ c0 t ≠ 0 := by
          by_contra h
          push Not at h
          exact hcur (AlternatingMap.ext h)
        obtain ⟨t, ht⟩ := hex_tail
        exact ⟨Fin.cons c0 t, rfl, ht⟩
    obtain ⟨w, hw0, hτw⟩ := hex_w
    -- Write w i = (w i - proj (w i)) + proj (w i)
    have hsplit : w = fun i => (w i - proj (w i)) + proj (w i) := by ext i; abel
    rw [hsplit] at hτw
    obtain ⟨mask, hmask_ne⟩ := exists_choice_apply_ne_zero τ (fun i => w i - proj (w i)) (fun i => proj (w i)) hτw
    -- Replace proj (w i) with basis vectors e (f i)
    have hproj_eq : ∀ i, proj (w i) = ∑ j : Fin s, τ (Function.update e j (w i)) • e j := fun i =>
      hproj_apply (w i)
    have hmask_ne' : τ (fun i => if mask i then (w i - proj (w i)) else ∑ j : Fin s, τ (Function.update e j (w i)) • e j) ≠ 0 := by
      simpa [hproj_eq] using hmask_ne
    obtain ⟨f, hf_ne⟩ := exists_basis_choice_apply_ne_zero τ mask (fun i => w i - proj (w i)) e
      (fun i j => τ (Function.update e j (w i))) hmask_ne'
    -- Count how many slots have mask i = true
    let S_C : Finset (Fin s) := Finset.univ.filter (fun i => mask i = true)
    have hSC_pos : 1 ≤ S_C.card := by
      by_contra h0
      have hSC_empty : S_C = ∅ := Finset.card_eq_zero.mp (by omega)
      have hm0 : mask ⟨0, hs⟩ = false := by
        by_contra ht
        have hmem : (⟨0, hs⟩ : Fin s) ∈ S_C := by simp [S_C, Bool.eq_true_of_not_eq_false ht]
        rw [hSC_empty] at hmem
        exact Finset.notMem_empty _ hmem
      have h0_proj : proj (w ⟨0, hs⟩) = 0 := by rw [hw0]; exact hc0C
      have h0_entry : (if mask ⟨0, hs⟩ then w ⟨0, hs⟩ - proj (w ⟨0, hs⟩) else proj (w ⟨0, hs⟩)) = 0 := by
        simp [hm0, h0_proj]
      exact hmask_ne (τ.map_coord_zero ⟨0, hs⟩ h0_entry)
    -- Reorder slots so S_C comes first and S_Cᶜ comes second
    have hr_le : S_C.card ≤ s := by
      have := Finset.card_le_univ S_C
      simpa using this
    let r := S_C.card
    let eC : Fin r ≃ ↥S_C := (Fintype.equivFinOfCardEq (by simp [r])).symm
    have hcard_compl : Fintype.card ↥S_Cᶜ = s - r := by
      rw [Fintype.card_coe]
      have hadd := Finset.card_add_card_compl S_C
      rw [Fintype.card_fin] at hadd
      omega
    let eE : Fin (s - r) ≃ ↥S_Cᶜ := (Fintype.equivFinOfCardEq hcard_compl).symm
    let σ : Equiv.Perm (Fin s) :=
      Equiv.ofBijective (Fin.append (fun a => (eC a).1) (fun b => (eE b).1) ∘ finCongr (Nat.add_sub_of_le hr_le).symm)
        (Finite.injective_iff_bijective.mp <| by
          intro x y hxy
          apply (finCongr (Nat.add_sub_of_le hr_le).symm).injective
          set x' := finCongr (Nat.add_sub_of_le hr_le).symm x
          set y' := finCongr (Nat.add_sub_of_le hr_le).symm y
          change Fin.append (fun a => (eC a).1) (fun b => (eE b).1) x' =
              Fin.append (fun a => (eC a).1) (fun b => (eE b).1) y' at hxy
          revert hxy
          refine Fin.addCases (fun a1 => Fin.addCases (fun a2 h => ?_) (fun b2 h => ?_) y')
            (fun b1 => Fin.addCases (fun a2 h => ?_) (fun b2 h => ?_) y') x'
          · rw [Fin.append_left, Fin.append_left] at h
            have : a1 = a2 := eC.injective (Subtype.ext h)
            simp [this]
          · rw [Fin.append_left, Fin.append_right] at h
            have h1 := (eC a1).2
            have h2 := (eE b2).2
            rw [h] at h1
            exact absurd h1 (Finset.mem_compl.mp h2)
          · rw [Fin.append_right, Fin.append_left] at h
            have h1 := (eE b1).2
            have h2 := (eC a2).2
            rw [h] at h1
            exact absurd h2 (Finset.mem_compl.mp h1)
          · rw [Fin.append_right, Fin.append_right] at h
            have : b1 = b2 := eE.injective (Subtype.ext h)
            simp [this])
    let c : Fin r → V := fun a => w (eC a).1 - proj (w (eC a).1)
    let idx : Fin (s - r) → Fin s := fun b => f (eE b).1
    refine ⟨r, hSC_pos, hr_le, c, idx, fun a => hsub_mem_C _, ?_⟩
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    have hsum_eq : r + (s - r) = s := Nat.add_sub_of_le hr_le
    have hcast : ExteriorAlgebra.ιMulti k (r + (s - r)) (Fin.append c (e ∘ idx)) =
        ExteriorAlgebra.ιMulti k s ((fun i => if mask i then w i - proj (w i) else e (f i)) ∘ σ) := by
      have hfn : ∀ (m : ℕ) (hm : m = s) (u : Fin m → V) (v : Fin s → V),
          (∀ i : Fin s, u (finCongr hm.symm i) = v i) →
          ExteriorAlgebra.ιMulti k m u = ExteriorAlgebra.ιMulti k s v := by
        intro m hm u v huv
        subst hm
        congr 1; funext i; exact huv i
      apply hfn (r + (s - r)) hsum_eq
      intro i
      set j := finCongr hsum_eq.symm i
      have hσi : σ i = Fin.append (fun a => (eC a).1) (fun b => (eE b).1) j := rfl
      change Fin.append c (e ∘ idx) j = (if mask (σ i) then w (σ i) - proj (w (σ i)) else e (f (σ i)))
      rw [hσi]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp only [Fin.append_left]
        have hm : mask (eC a).1 = true := (Finset.mem_filter.mp (eC a).2).2
        simp [hm, c]
      · simp only [Fin.append_right]
        have hm : mask (eE b).1 = false := by
          have hnot : (eE b).1 ∉ S_C := Finset.mem_compl.mp (eE b).2
          simpa [S_C] using hnot
        simp [hm, idx]
    rw [hcast, formEval_ιMulti, AlternatingMap.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hf_ne
  -- Step 4: Take minimal r := Nat.find hex_good
  let r := Nat.find hex_good
  have hr_spec : Good r := Nat.find_spec hex_good
  have hr_min : ∀ r', r' < r → ¬ Good r' := fun r' hlt => Nat.find_min hex_good hlt
  obtain ⟨hr1, hrs, c, idx, hcC, hprod_ne⟩ := hr_spec
  -- Show 2 ≤ r (if r = 1, hC_kill forces the product to be 0)
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr_eq1 : r = 1 := by omega
    -- Rewrite formEval τ (ιMulti 1 c * ιMulti (s - 1) (e ∘ idx)) = 0
    have hkill : formEval τ (ExteriorAlgebra.ιMulti k r c * ExteriorAlgebra.ιMulti k (s - r) (e ∘ idx)) = 0 := by
      rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
      -- If idx is not injective, ιMulti is 0; if idx is injective, Fin.append c (e ∘ idx) has one C vector and s - 1 distinct e vectors
      by_cases hinj : Function.Injective idx
      · have hcard_range : (Finset.univ.image idx).card = s - r := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        have hcompl_card : (Finset.univ.image idx)ᶜ.card = 1 := by
          have hadd := Finset.card_add_card_compl (Finset.univ.image idx)
          have hu : (Finset.univ : Finset (Fin s)).card = s := Finset.card_fin s
          rw [Fintype.card_fin] at hadd
          omega
        obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hcompl_card
        have hj0_not : ∀ b, idx b ≠ j0 := by
          intro b hb
          have hmem : j0 ∈ Finset.univ.image idx := hb ▸ Finset.mem_image_of_mem idx (Finset.mem_univ b)
          have hmemc : j0 ∈ (Finset.univ.image idx)ᶜ := by rw [hj0]; exact Finset.mem_singleton_self j0
          exact Finset.mem_compl.mp hmemc hmem
        let g : Fin (r + (s - r)) → Fin s :=
          Fin.append (fun _ => j0) idx
        have hg_inj : Function.Injective g := by
          intro x y hxy
          revert hxy
          refine Fin.addCases (fun a1 => Fin.addCases (fun a2 _ => ?_) (fun b2 h => ?_) y)
            (fun b1 => Fin.addCases (fun a2 h => ?_) (fun b2 h => ?_) y) x
          · exact congrArg (Fin.castAdd (s - r)) (Fin.ext (by omega))
          · simp only [g, Fin.append_left, Fin.append_right] at h
            exact absurd h.symm (hj0_not b2)
          · simp only [g, Fin.append_left, Fin.append_right] at h
            exact absurd h (hj0_not b1)
          · simp only [g, Fin.append_right] at h
            exact congrArg (Fin.natAdd r) (hinj h)
        let hsum : r + (s - r) = s := Nat.add_sub_of_le hrs
        let σ : Equiv.Perm (Fin s) :=
          Equiv.ofBijective (g ∘ finCongr hsum.symm)
            (Finite.injective_iff_bijective.mp (hg_inj.comp (finCongr hsum.symm).injective))
        have hcast : ExteriorAlgebra.ιMulti k (r + (s - r)) (Fin.append c (e ∘ idx)) =
            ExteriorAlgebra.ιMulti k s (Function.update e j0 (c ⟨0, by omega⟩) ∘ σ) := by
          have hfn : ∀ (m : ℕ) (hm : m = s) (u : Fin m → V) (v : Fin s → V),
              (∀ i : Fin s, u (finCongr hm.symm i) = v i) →
              ExteriorAlgebra.ιMulti k m u = ExteriorAlgebra.ιMulti k s v := by
            intro m hm u v huv; subst hm; congr 1; funext i; exact huv i
          apply hfn (r + (s - r)) hsum
          intro i
          set j := finCongr hsum.symm i
          change Fin.append c (e ∘ idx) j = Function.update e j0 (c ⟨0, by omega⟩) (g j)
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [Fin.append_left]
            dsimp only [g]
            rw [Fin.append_left, Function.update_self, ha0]
          · rw [Fin.append_right]
            dsimp only [g]
            rw [Fin.append_right, Function.update_of_ne (hj0_not b)]
            rfl
        rw [hcast, formEval_ιMulti, AlternatingMap.map_perm, hC_kill (c ⟨0, by omega⟩) (hcC _) j0, smul_zero]
      · have hnotinj : ¬ Function.Injective (e ∘ idx) := fun h => hinj (fun a b hab => h (by simp [hab]))
        rw [← ExteriorAlgebra.ιMulti_mul_ιMulti, ExteriorAlgebra.ιMulti_eq_zero_of_not_inj hnotinj, mul_zero, map_zero]
    exact hprod_ne hkill
  -- Note idx is injective since hprod_ne ≠ 0
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    by_contra hne
    have hnotinj : ¬ Function.Injective (e ∘ idx) := fun h => hne (h (by simp [hab]))
    have h0 : ExteriorAlgebra.ιMulti k (s - r) (e ∘ idx) = 0 :=
      ExteriorAlgebra.ιMulti_eq_zero_of_not_inj hnotinj
    rw [h0, mul_zero, map_zero] at hprod_ne
    exact hprod_ne rfl
  -- Step 5: Construct the linearly independent family of size 2^s + (2^r - 2) * 2^(s - r)
  let PropSub := { B : Finset (Fin r) // B.Nonempty ∧ B ≠ Finset.univ }
  let Idx := Finset (Fin s) ⊕ (PropSub × Finset (Fin (s - r)))
  let eFam : Finset (Fin s) → ExteriorAlgebra k V :=
    fun A => ExteriorAlgebra.ιMulti_family k A.card e (Set.powersetCard.ofCard rfl)
  let cFam : Finset (Fin r) → ExteriorAlgebra k V :=
    fun B => ExteriorAlgebra.ιMulti_family k B.card c (Set.powersetCard.ofCard rfl)
  let jFam : Finset (Fin (s - r)) → ExteriorAlgebra k V :=
    fun D => ExteriorAlgebra.ιMulti_family k D.card (e ∘ idx) (Set.powersetCard.ofCard rfl)
  let elem : Idx → ExteriorAlgebra k V
    | Sum.inl A => eFam A
    | Sum.inr (B, D) => cFam B.1 * jFam D
  let mkElem : Idx → SingleFormAlgebra τ := fun x => Submodule.Quotient.mk (elem x)
  -- Key helper: any product cFam B * eFam A with 1 ≤ B.card < r has formEval τ = 0 by minimality of r!
  have hsmall_C_zero : ∀ (B : Finset (Fin r)) (A : Finset (Fin s)),
      1 ≤ B.card → B.card < r → formEval τ (cFam B * eFam A) = 0 := by
    intro B A hB1 hBlt
    by_cases hdeg : B.card + A.card = s
    · have hAcard : A.card = s - B.card := by omega
      have hbad : ¬ Good B.card := hr_min B.card hBlt
      by_contra hne
      apply hbad
      refine ⟨hB1, by omega,
        c ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : B.card = B.card))),
        (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hAcard)),
        fun a => hcC _, ?_⟩
      have heqA : ExteriorAlgebra.ιMulti k (s - B.card)
          (e ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hAcard))) = eFam A := by
        have hfn : ∀ (m : ℕ) (hm : A.card = m),
            ExteriorAlgebra.ιMulti_family k m e (Set.powersetCard.ofCard hm) = eFam A := by
          intro m hm; subst hm; rfl
        exact hfn (s - B.card) hAcard
      rw [heqA]
      exact hne
    · have hmemB : cFam B ∈ ⋀[k]^B.card V := ExteriorAlgebra.ιMulti_range k B.card ⟨_, rfl⟩
      have hmemA : eFam A ∈ ⋀[k]^A.card V := ExteriorAlgebra.ιMulti_range k A.card ⟨_, rfl⟩
      exact formEval_eq_zero_of_mem_exteriorPower_ne τ hdeg (SetLike.GradedMul.mul_mem hmemB hmemA)
  -- Similar helper for cFam B * jFam D when 1 ≤ B.card < r
  have hsmall_Cj_zero : ∀ (B : Finset (Fin r)) (D : Finset (Fin (s - r))),
      1 ≤ B.card → B.card < r → formEval τ (cFam B * jFam D) = 0 := by
    intro B D hB1 hBlt
    by_cases hdeg : B.card + D.card = s
    · have hDcard : D.card = s - B.card := by omega
      have hbad : ¬ Good B.card := hr_min B.card hBlt
      by_contra hne
      apply hbad
      refine ⟨hB1, by omega,
        c ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : B.card = B.card))),
        idx ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hDcard)),
        fun a => hcC _, ?_⟩
      have heqD : ExteriorAlgebra.ιMulti k (s - B.card)
          (e ∘ (idx ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hDcard)))) = jFam D := by
        have hfn : ∀ (m : ℕ) (hm : D.card = m),
            ExteriorAlgebra.ιMulti_family k m (e ∘ idx) (Set.powersetCard.ofCard hm) = jFam D := by
          intro m hm; subst hm; rfl
        exact hfn (s - B.card) hDcard
      rw [heqD]
      exact hne
    · have hmemB : cFam B ∈ ⋀[k]^B.card V := ExteriorAlgebra.ιMulti_range k B.card ⟨_, rfl⟩
      have hmemD : jFam D ∈ ⋀[k]^D.card V := ExteriorAlgebra.ιMulti_range k D.card ⟨_, rfl⟩
      exact formEval_eq_zero_of_mem_exteriorPower_ne τ hdeg (SetLike.GradedMul.mul_mem hmemB hmemD)
  -- Helper: cFam Finset.univ * jFam Finset.univ evaluates nonzeroly under formEval τ
  have hfull_ne : formEval τ (cFam Finset.univ * jFam Finset.univ) ≠ 0 := by
    have hc_eq : ∃ σ1 : Equiv.Perm (Fin r),
        cFam Finset.univ = (Equiv.Perm.sign σ1 : ℤ) • ExteriorAlgebra.ιMulti k r c := by
      let p : Set.powersetCard (Fin r) (Finset.univ : Finset (Fin r)).card := Set.powersetCard.ofCard rfl
      have hcard : (Finset.univ : Finset (Fin r)).card = r := Finset.card_fin r
      have hfn : ∀ (m : ℕ) (hm : m = r) (P : Set.powersetCard (Fin r) m), P.val = Finset.univ →
          ∃ σ : Equiv.Perm (Fin r), ExteriorAlgebra.ιMulti_family k m c P = (Equiv.Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti k r c := by
        intro m hm P hP; subst hm
        let σ : Equiv.Perm (Fin r) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (Set.powersetCard.ofFinEmbEquiv.symm P).injective)
        refine ⟨σ, ?_⟩
        change ExteriorAlgebra.ιMulti k r (c ∘ σ) = _
        rw [AlternatingMap.map_perm, Units.smul_def]
      exact hfn _ hcard p rfl
    have hj_eq : ∃ σ2 : Equiv.Perm (Fin (s - r)),
        jFam Finset.univ = (Equiv.Perm.sign σ2 : ℤ) • ExteriorAlgebra.ιMulti k (s - r) (e ∘ idx) := by
      let p : Set.powersetCard (Fin (s - r)) (Finset.univ : Finset (Fin (s - r))).card := Set.powersetCard.ofCard rfl
      have hcard : (Finset.univ : Finset (Fin (s - r))).card = s - r := Finset.card_fin (s - r)
      have hfn : ∀ (m : ℕ) (hm : m = s - r) (P : Set.powersetCard (Fin (s - r)) m), P.val = Finset.univ →
          ∃ σ : Equiv.Perm (Fin (s - r)), ExteriorAlgebra.ιMulti_family k m (e ∘ idx) P = (Equiv.Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti k (s - r) (e ∘ idx) := by
        intro m hm P hP; subst hm
        let σ : Equiv.Perm (Fin (s - r)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (Set.powersetCard.ofFinEmbEquiv.symm P).injective)
        refine ⟨σ, ?_⟩
        change ExteriorAlgebra.ιMulti k (s - r) ((e ∘ idx) ∘ σ) = _
        rw [AlternatingMap.map_perm, Units.smul_def]
      exact hfn _ hcard p rfl
    obtain ⟨σ1, hσ1⟩ := hc_eq
    obtain ⟨σ2, hσ2⟩ := hj_eq
    rw [hσ1, hσ2, smul_mul_assoc, mul_smul_comm, map_zsmul, map_zsmul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ2) with h2 | h2 <;>
    simpa [h1, h2] using hprod_ne
  -- Helper: eFam Finset.univ evaluates nonzeroly under formEval τ
  have heFull_ne : formEval τ (eFam Finset.univ) ≠ 0 := by
    let p : Set.powersetCard (Fin s) (Finset.univ : Finset (Fin s)).card := Set.powersetCard.ofCard rfl
    have hcard : (Finset.univ : Finset (Fin s)).card = s := Finset.card_fin s
    have hfn : ∀ (m : ℕ) (hm : m = s) (P : Set.powersetCard (Fin s) m), P.val = Finset.univ →
        formEval τ (ExteriorAlgebra.ιMulti_family k m e P) ≠ 0 := by
      intro m hm P hP; subst hm
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (Set.powersetCard.ofFinEmbEquiv.symm P).injective)
      change formEval τ (ExteriorAlgebra.ιMulti k m (e ∘ σ)) ≠ 0
      rw [formEval_ιMulti, AlternatingMap.map_perm, he1]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact hfn _ hcard p rfl
  -- Helper: anticommutation between exterior powers
  have hanticomm : ∀ (m n : ℕ) {x y : ExteriorAlgebra k V},
      x ∈ ⋀[k]^m V → y ∈ ⋀[k]^n V → x * y = ((-1 : ℤ) ^ (n * m)) • (y * x) := by
    intro m n x y hx hy
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k m] at hx
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k n] at hy
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [add_mul, mul_add, smul_add, ha, hb])
      (fun c a _ ha => by rw [smul_mul_assoc, mul_smul_comm, smul_comm, ha]) hx
    rintro _ ⟨u, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add, add_mul, smul_add, ha, hb])
      (fun c a _ ha => by rw [mul_smul_comm, smul_mul_assoc, smul_comm, ha]) hy
    rintro _ ⟨v, rfl⟩
    simpa [Units.smul_def] using ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := k) u v
  -- Prove LinearIndependent k mkElem
  have hli : LinearIndependent k mkElem := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hX : ∑ x : Idx, g x • elem x ∈ formIdealSubmodule (Submodule.span k ({τ} : Set _)) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (formIdealSubmodule (Submodule.span k ({τ} : Set _))).mkQ (∑ x : Idx, g x • elem x) = 0
      rw [map_sum]
      simpa [mkElem, map_smul] using hg
    have hX_eval : ∀ y : ExteriorAlgebra k V, formEval τ ((∑ x : Idx, g x • elem x) * y) = 0 :=
      (mem_formIdealSubmodule_singleton τ _).mp hX
    -- First show all inr coefficients are 0, by downward induction on B.1.card (well-founded on r - B.1.card)
    have hinr_zero : ∀ k_rem : ℕ, ∀ (B : PropSub) (D : Finset (Fin (s - r))),
        r - B.1.card = k_rem → g (Sum.inr (B, D)) = 0 := by
      intro k_rem
      induction k_rem using Nat.strong_induction_on with
      | _ k_rem ih =>
        intro B0 D0 hkrem
        -- Multiply X on the right by Y := cFam B0.1ᶜ * jFam D0ᶜ
        let Y : ExteriorAlgebra k V := cFam B0.1ᶜ * jFam D0ᶜ
        have h0 := hX_eval Y
        rw [Finset.sum_mul, map_sum] at h0
        -- Evaluate every term x ≠ Sum.inr (B0, D0) to 0
        have hother : ∀ x : Idx, x ≠ Sum.inr (B0, D0) →
            formEval τ ((g x • elem x) * Y) = 0 := by
          intro x hxne
          rw [smul_mul_assoc, map_smul]
          cases x with
          | inl A =>
            -- eFam A * (cFam B0ᶜ * jFam D0ᶜ) = ± cFam B0ᶜ * (eFam A * jFam D0ᶜ)
            -- Note 1 ≤ B0ᶜ.card < r because B0 is nonempty and ≠ univ!
            have hBc_pos : 1 ≤ B0.1ᶜ.card := by
              have hlt : B0.1.card < r := by
                have hle : B0.1.card ≤ r := by simpa using Finset.card_le_univ B0.1
                have hne : B0.1.card ≠ r := fun heq => B0.2.2 (Finset.eq_univ_of_card B0.1 (by simpa using heq))
                omega
              have hsum : B0.1.card + B0.1ᶜ.card = r := by simp
              omega
            have hBc_lt : B0.1ᶜ.card < r := by
              have hpos : 1 ≤ B0.1.card := Finset.Nonempty.card_pos B0.2.1
              have hsum : B0.1.card + B0.1ᶜ.card = r := by simp
              omega
            have hmemA : eFam A ∈ ⋀[k]^A.card V := ExteriorAlgebra.ιMulti_range k A.card ⟨_, rfl⟩
            have hmemBc : cFam B0.1ᶜ ∈ ⋀[k]^B0.1ᶜ.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
            -- Commute eFam A past cFam B0ᶜ, then multiply eFam A * jFam D0ᶜ
            -- Note jFam D0ᶜ is ± eFam (D0ᶜ.image idx)!
            have hprod_eq : eFam A * Y =
                ((-1 : ℤ) ^ (B0.1ᶜ.card * A.card)) • (cFam B0.1ᶜ * (eFam A * jFam D0ᶜ)) := by
              simp only [Y]
              rw [← mul_assoc, hanticomm A.card B0.1ᶜ.card hmemA hmemBc, smul_mul_assoc, mul_assoc]
            rw [hprod_eq, map_zsmul]
            -- Write jFam D0ᶜ as ± eFam (D0ᶜ.image idx)
            have hj_to_e : ∃ u : ℤˣ, jFam D0ᶜ = (u : ℤ) • eFam (D0ᶜ.image idx) := by
              let Simg := D0ᶜ.image idx
              have hcard_eq : D0ᶜ.card = Simg.card := (Finset.card_image_of_injective _ hidx_inj).symm
              have hfn : ∀ (m : ℕ) (hm : m = D0ᶜ.card) (P : Set.powersetCard (Fin s) m),
                  P.val = Simg →
                  ∃ u : ℤˣ, jFam D0ᶜ = (u : ℤ) • ExteriorAlgebra.ιMulti_family k m e P := by
                intro m hm P hP; subst hm
                let f1 : Fin D0ᶜ.card → Fin s := idx ∘ (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard rfl))
                let f2 : Fin D0ᶜ.card → Fin s := Set.powersetCard.ofFinEmbEquiv.symm P
                have hf1_mem : ∀ a, f1 a ∈ Simg := fun a =>
                  Finset.mem_image_of_mem idx ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨a, rfl⟩)
                have hf2_mem : ∀ a, f2 a ∈ Simg := fun a => by
                  rw [← hP]; exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨a, rfl⟩
                have hf1_inj : Function.Injective f1 :=
                  hidx_inj.comp ((Set.powersetCard.ofFinEmbEquiv (I := Fin (s - r)) (n := D0ᶜ.card)).symm (Set.powersetCard.ofCard rfl)).injective
                have hf2_inj : Function.Injective f2 :=
                  ((Set.powersetCard.ofFinEmbEquiv (I := Fin s) (n := D0ᶜ.card)).symm P).injective
                let e1 : Fin D0ᶜ.card ≃ Simg := Equiv.ofBijective (fun a => ⟨f1 a, hf1_mem a⟩)
                  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => hf1_inj (congrArg Subtype.val h), by simp [hcard_eq]⟩)
                let e2 : Fin D0ᶜ.card ≃ Simg := Equiv.ofBijective (fun a => ⟨f2 a, hf2_mem a⟩)
                  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => hf2_inj (Subtype.mk.inj h), by simp [hcard_eq]⟩)
                let σ : Equiv.Perm (Fin D0ᶜ.card) := e1.trans e2.symm
                have hcomp : e ∘ f1 = (e ∘ f2) ∘ σ := by
                  funext a
                  change e (f1 a) = e (f2 (e2.symm (e1 a)))
                  have : (⟨f2 (e2.symm (e1 a)), hf2_mem _⟩ : Simg) = e1 a := e2.apply_symm_apply (e1 a)
                  exact congrArg (fun x : Simg => e x.1) this.symm
                refine ⟨Equiv.Perm.sign σ, ?_⟩
                change ExteriorAlgebra.ιMulti k D0ᶜ.card (e ∘ f1) = _
                rw [hcomp, AlternatingMap.map_perm, Units.smul_def]
              exact hfn Simg.card hcard_eq.symm (Set.powersetCard.ofCard rfl) rfl
            obtain ⟨u, hu⟩ := hj_to_e
            rw [hu, mul_smul_comm, mul_smul_comm, map_zsmul]
            by_cases hdisj : Disjoint A (D0ᶜ.image idx)
            · let pA : Set.powersetCard (Fin s) A.card := Set.powersetCard.ofCard rfl
              let pImg : Set.powersetCard (Fin s) (D0ᶜ.image idx).card := Set.powersetCard.ofCard rfl
              have hmul := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k e pA pImg hdisj
              have heq : eFam A * eFam (D0ᶜ.image idx) = _ := hmul
              rw [heq, mul_smul_comm, Units.smul_def, map_zsmul]
              have hdisj_eq : ExteriorAlgebra.ιMulti_family k (A.card + (D0ᶜ.image idx).card) e
                  (Set.powersetCard.disjUnion (s := pA) (t := pImg) hdisj) = eFam (A ∪ D0ᶜ.image idx) := by
                have hcard_u : (A ∪ D0ᶜ.image idx).card = A.card + (D0ᶜ.image idx).card :=
                  Finset.card_union_of_disjoint hdisj
                have hfn : ∀ (m : ℕ) (hm : m = (A ∪ D0ᶜ.image idx).card) (P : Set.powersetCard (Fin s) m),
                    P.val = A ∪ D0ᶜ.image idx → ExteriorAlgebra.ιMulti_family k m e P = eFam (A ∪ D0ᶜ.image idx) := by
                  intro m hm P hP; subst hm
                  congr 1; apply Subtype.ext; exact hP
                exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pA, pImg])
              rw [hdisj_eq, hsmall_C_zero B0.1ᶜ (A ∪ D0ᶜ.image idx) hBc_pos hBc_lt]
              simp
            · have hmul := ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint k e
                (Set.powersetCard.ofCard (rfl : A.card = A.card))
                (Set.powersetCard.ofCard (rfl : (D0ᶜ.image idx).card = (D0ᶜ.image idx).card)) hdisj
              have heq : eFam A * eFam (D0ᶜ.image idx) = 0 := hmul
              rw [heq, mul_zero, map_zero, smul_zero, smul_zero, smul_zero]
          | inr BD =>
            rcases BD with ⟨B, D⟩
            by_cases hgt : B0.1.card < B.1.card
            · have hg0 : g (Sum.inr (B, D)) = 0 := ih (r - B.1.card) (by
                have hle : B.1.card ≤ r := by simpa using Finset.card_le_univ B.1
                omega) B D rfl
              rw [hg0, zero_smul]
            · have hmemD : jFam D ∈ ⋀[k]^D.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
              have hmemBc : cFam B0.1ᶜ ∈ ⋀[k]^B0.1ᶜ.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
              have hrearr : (cFam B.1 * jFam D) * Y =
                  ((-1 : ℤ) ^ (B0.1ᶜ.card * D.card)) • ((cFam B.1 * cFam B0.1ᶜ) * (jFam D * jFam D0ᶜ)) := by
                simp only [Y]
                calc (cFam B.1 * jFam D) * (cFam B0.1ᶜ * jFam D0ᶜ)
                    = cFam B.1 * ((jFam D * cFam B0.1ᶜ) * jFam D0ᶜ) := by simp [mul_assoc]
                  _ = cFam B.1 * ((((-1 : ℤ) ^ (B0.1ᶜ.card * D.card)) • (cFam B0.1ᶜ * jFam D)) * jFam D0ᶜ) := by
                        rw [hanticomm D.card B0.1ᶜ.card hmemD hmemBc]
                  _ = ((-1 : ℤ) ^ (B0.1ᶜ.card * D.card)) • ((cFam B.1 * cFam B0.1ᶜ) * (jFam D * jFam D0ᶜ)) := by
                        rw [smul_mul_assoc, mul_smul_comm]
                        congr 1
                        simp [mul_assoc]
              change g (Sum.inr (B, D)) • formEval τ ((cFam B.1 * jFam D) * Y) = 0
              rw [hrearr, map_zsmul]
              by_cases hdisjB : Disjoint B.1 B0.1ᶜ
              · by_cases hBeq : B = B0
                · subst hBeq
                  have hDne : D ≠ D0 := fun hD => hxne (by rw [hD])
                  by_cases hdisjD : Disjoint D D0ᶜ
                  · have hsubD : D ⊆ D0 := fun a ha => by
                      by_contra hna; exact Finset.disjoint_left.mp hdisjD ha (Finset.mem_compl.mpr hna)
                    have hDlt : D.card < D0.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubD, hDne⟩)
                    have hDsum : D0.card + D0ᶜ.card = s - r := by simp
                    have hBsum : B.1.card + B.1ᶜ.card = r := by simp
                    have hdeg_ne : (B.1.card + B.1ᶜ.card) + (D.card + D0ᶜ.card) ≠ s := by omega
                    have hmem1 : cFam B.1 * cFam B.1ᶜ ∈ ⋀[k]^(B.1.card + B.1ᶜ.card) V :=
                      SetLike.GradedMul.mul_mem (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩) (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩)
                    have hmem2 : jFam D * jFam D0ᶜ ∈ ⋀[k]^(D.card + D0ᶜ.card) V :=
                      SetLike.GradedMul.mul_mem (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩) (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩)
                    rw [formEval_eq_zero_of_mem_exteriorPower_ne τ hdeg_ne (SetLike.GradedMul.mul_mem hmem1 hmem2)]
                    simp
                  · have hmulD := ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint k (e ∘ idx)
                      (Set.powersetCard.ofCard (rfl : D.card = D.card))
                      (Set.powersetCard.ofCard (rfl : D0ᶜ.card = D0ᶜ.card)) hdisjD
                    have heqD : jFam D * jFam D0ᶜ = 0 := hmulD
                    rw [heqD, mul_zero, map_zero, smul_zero, smul_zero]
                · have hsubB : B.1 ⊆ B0.1 := fun a ha => by
                    by_contra hna; exact Finset.disjoint_left.mp hdisjB ha (Finset.mem_compl.mpr hna)
                  have hBne : B.1 ≠ B0.1 := fun h => hBeq (Subtype.ext h)
                  have hBlt : B.1.card < B0.1.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubB, hBne⟩)
                  have hBsum : B0.1.card + B0.1ᶜ.card = r := by simp
                  have hUpos : 1 ≤ (B.1 ∪ B0.1ᶜ).card := by
                    rw [Finset.card_union_of_disjoint hdisjB]
                    have := Finset.Nonempty.card_pos B.2.1; omega
                  have hUlt : (B.1 ∪ B0.1ᶜ).card < r := by
                    rw [Finset.card_union_of_disjoint hdisjB]; omega
                  let pB : Set.powersetCard (Fin r) B.1.card := Set.powersetCard.ofCard rfl
                  let pB0c : Set.powersetCard (Fin r) B0.1ᶜ.card := Set.powersetCard.ofCard rfl
                  have hmulB := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k c pB pB0c hdisjB
                  have heqB : cFam B.1 * cFam B0.1ᶜ = _ := hmulB
                  rw [heqB, smul_mul_assoc, Units.smul_def, map_zsmul]
                  have hdisjB_eq : ExteriorAlgebra.ιMulti_family k (B.1.card + B0.1ᶜ.card) c
                      (Set.powersetCard.disjUnion (s := pB) (t := pB0c) hdisjB) = cFam (B.1 ∪ B0.1ᶜ) := by
                    have hcard_u : (B.1 ∪ B0.1ᶜ).card = B.1.card + B0.1ᶜ.card := Finset.card_union_of_disjoint hdisjB
                    have hfn : ∀ (m : ℕ) (hm : m = (B.1 ∪ B0.1ᶜ).card) (P : Set.powersetCard (Fin r) m),
                        P.val = B.1 ∪ B0.1ᶜ → ExteriorAlgebra.ιMulti_family k m c P = cFam (B.1 ∪ B0.1ᶜ) := by
                      intro m hm P hP; subst hm; congr 1; apply Subtype.ext; exact hP
                    exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pB, pB0c])
                  rw [hdisjB_eq]
                  by_cases hdisjD : Disjoint D D0ᶜ
                  · let pD : Set.powersetCard (Fin (s - r)) D.card := Set.powersetCard.ofCard rfl
                    let pD0c : Set.powersetCard (Fin (s - r)) D0ᶜ.card := Set.powersetCard.ofCard rfl
                    have hmulD := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k (e ∘ idx) pD pD0c hdisjD
                    have heqD : jFam D * jFam D0ᶜ = _ := hmulD
                    rw [heqD, mul_smul_comm, Units.smul_def, map_zsmul]
                    have hdisjD_eq : ExteriorAlgebra.ιMulti_family k (D.card + D0ᶜ.card) (e ∘ idx)
                        (Set.powersetCard.disjUnion (s := pD) (t := pD0c) hdisjD) = jFam (D ∪ D0ᶜ) := by
                      have hcard_u : (D ∪ D0ᶜ).card = D.card + D0ᶜ.card := Finset.card_union_of_disjoint hdisjD
                      have hfn : ∀ (m : ℕ) (hm : m = (D ∪ D0ᶜ).card) (P : Set.powersetCard (Fin (s - r)) m),
                          P.val = D ∪ D0ᶜ → ExteriorAlgebra.ιMulti_family k m (e ∘ idx) P = jFam (D ∪ D0ᶜ) := by
                        intro m hm P hP; subst hm; congr 1; apply Subtype.ext; exact hP
                      exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pD, pD0c])
                    rw [hdisjD_eq, hsmall_Cj_zero (B.1 ∪ B0.1ᶜ) (D ∪ D0ᶜ) hUpos hUlt]
                    simp
                  · have hmulD := ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint k (e ∘ idx)
                      (Set.powersetCard.ofCard (rfl : D.card = D.card))
                      (Set.powersetCard.ofCard (rfl : D0ᶜ.card = D0ᶜ.card)) hdisjD
                    have heqD : jFam D * jFam D0ᶜ = 0 := hmulD
                    rw [heqD, mul_zero, map_zero, smul_zero, smul_zero, smul_zero]
              · have hmulB := ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint k c
                  (Set.powersetCard.ofCard (rfl : B.1.card = B.1.card))
                  (Set.powersetCard.ofCard (rfl : B0.1ᶜ.card = B0.1ᶜ.card)) hdisjB
                have heqB : cFam B.1 * cFam B0.1ᶜ = 0 := hmulB
                rw [heqB, zero_mul, map_zero, smul_zero, smul_zero]
        rw [Finset.sum_eq_single (Sum.inr (B0, D0)) (fun x _ hx => hother x hx) (fun h => absurd (Finset.mem_univ _) h)] at h0
        rw [smul_mul_assoc, map_smul, smul_eq_mul] at h0
        have hdiag_ne : formEval τ (elem (Sum.inr (B0, D0)) * Y) ≠ 0 := by
          have hmemD0 : jFam D0 ∈ ⋀[k]^D0.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
          have hmemBc : cFam B0.1ᶜ ∈ ⋀[k]^B0.1ᶜ.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
          have hrearr : (cFam B0.1 * jFam D0) * Y =
              ((-1 : ℤ) ^ (B0.1ᶜ.card * D0.card)) • ((cFam B0.1 * cFam B0.1ᶜ) * (jFam D0 * jFam D0ᶜ)) := by
            simp only [Y]
            calc (cFam B0.1 * jFam D0) * (cFam B0.1ᶜ * jFam D0ᶜ)
                = cFam B0.1 * ((jFam D0 * cFam B0.1ᶜ) * jFam D0ᶜ) := by simp [mul_assoc]
              _ = cFam B0.1 * ((((-1 : ℤ) ^ (B0.1ᶜ.card * D0.card)) • (cFam B0.1ᶜ * jFam D0)) * jFam D0ᶜ) := by
                    rw [hanticomm D0.card B0.1ᶜ.card hmemD0 hmemBc]
              _ = ((-1 : ℤ) ^ (B0.1ᶜ.card * D0.card)) • ((cFam B0.1 * cFam B0.1ᶜ) * (jFam D0 * jFam D0ᶜ)) := by
                    rw [smul_mul_assoc, mul_smul_comm]
                    congr 1
                    simp [mul_assoc]
          change formEval τ ((cFam B0.1 * jFam D0) * Y) ≠ 0
          rw [hrearr, map_zsmul]
          have hdisjB : Disjoint B0.1 B0.1ᶜ := disjoint_compl_right
          have hdisjD : Disjoint D0 D0ᶜ := disjoint_compl_right
          let pB0 : Set.powersetCard (Fin r) B0.1.card := Set.powersetCard.ofCard rfl
          let pB0c : Set.powersetCard (Fin r) B0.1ᶜ.card := Set.powersetCard.ofCard rfl
          let pD0 : Set.powersetCard (Fin (s - r)) D0.card := Set.powersetCard.ofCard rfl
          let pD0c : Set.powersetCard (Fin (s - r)) D0ᶜ.card := Set.powersetCard.ofCard rfl
          have hmulB := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k c pB0 pB0c hdisjB
          have hmulD := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k (e ∘ idx) pD0 pD0c hdisjD
          have heqB : cFam B0.1 * cFam B0.1ᶜ = _ := hmulB
          have heqD : jFam D0 * jFam D0ᶜ = _ := hmulD
          rw [heqB, heqD, smul_mul_assoc, mul_smul_comm, Units.smul_def, Units.smul_def, map_zsmul, map_zsmul]
          have hdisjB_eq : ExteriorAlgebra.ιMulti_family k (B0.1.card + B0.1ᶜ.card) c
              (Set.powersetCard.disjUnion (s := pB0) (t := pB0c) hdisjB) = cFam Finset.univ := by
            have hcard_u : (Finset.univ : Finset (Fin r)).card = B0.1.card + B0.1ᶜ.card := by simp
            have hfn : ∀ (m : ℕ) (hm : m = (Finset.univ : Finset (Fin r)).card) (P : Set.powersetCard (Fin r) m),
                P.val = Finset.univ → ExteriorAlgebra.ιMulti_family k m c P = cFam Finset.univ := by
              intro m hm P hP; subst hm; congr 1; apply Subtype.ext; exact hP
            exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pB0, pB0c])
          have hdisjD_eq : ExteriorAlgebra.ιMulti_family k (D0.card + D0ᶜ.card) (e ∘ idx)
              (Set.powersetCard.disjUnion (s := pD0) (t := pD0c) hdisjD) = jFam Finset.univ := by
            have hcard_u : (Finset.univ : Finset (Fin (s - r))).card = D0.card + D0ᶜ.card := by simp
            have hfn : ∀ (m : ℕ) (hm : m = (Finset.univ : Finset (Fin (s - r))).card) (P : Set.powersetCard (Fin (s - r)) m),
                P.val = Finset.univ → ExteriorAlgebra.ιMulti_family k m (e ∘ idx) P = jFam Finset.univ := by
              intro m hm P hP; subst hm; congr 1; apply Subtype.ext; exact hP
            exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pD0, pD0c])
          rw [hdisjB_eq, hdisjD_eq]
          rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := pB0) (t := pB0c) hdisjB).sign with h1 | h1 <;>
          rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := pD0) (t := pD0c) hdisjD).sign with h2 | h2 <;>
          rcases neg_one_pow_eq_or ℤ (B0.1ᶜ.card * D0.card) with h3 | h3 <;>
          simpa [h1, h2, h3] using hfull_ne
        exact (mul_eq_zero.mp h0).resolve_right hdiag_ne
    -- Second, show all inl A coefficients are 0
    have hinl_zero : ∀ A0 : Finset (Fin s), g (Sum.inl A0) = 0 := by
      intro A0
      have h0 := hX_eval (eFam A0ᶜ)
      rw [Finset.sum_mul, map_sum] at h0
      have hother : ∀ x : Idx, x ≠ Sum.inl A0 → formEval τ ((g x • elem x) * eFam A0ᶜ) = 0 := by
        intro x hxne
        cases x with
        | inr BD =>
          rw [hinr_zero (r - BD.1.1.card) BD.1 BD.2 rfl, zero_smul, zero_mul, map_zero]
        | inl A =>
          have hAne : A ≠ A0 := fun h => hxne (by rw [h])
          rw [smul_mul_assoc, map_smul]
          by_cases hdisj : Disjoint A A0ᶜ
          · have hsub : A ⊆ A0 := fun a ha => by
              by_contra hna; exact Finset.disjoint_left.mp hdisj ha (Finset.mem_compl.mpr hna)
            have hlt : A.card < A0.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hAne⟩)
            have hsum : A0.card + A0ᶜ.card = s := by simp
            have hdeg_ne : A.card + A0ᶜ.card ≠ s := by omega
            have hmem : eFam A * eFam A0ᶜ ∈ ⋀[k]^(A.card + A0ᶜ.card) V :=
              SetLike.GradedMul.mul_mem (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩) (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩)
            rw [formEval_eq_zero_of_mem_exteriorPower_ne τ hdeg_ne hmem, smul_zero]
          · have hmul := ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint k e
              (Set.powersetCard.ofCard (rfl : A.card = A.card))
              (Set.powersetCard.ofCard (rfl : A0ᶜ.card = A0ᶜ.card)) hdisj
            have heq : eFam A * eFam A0ᶜ = 0 := hmul
            rw [heq, map_zero, smul_zero]
      rw [Finset.sum_eq_single (Sum.inl A0) (fun x _ hx => hother x hx) (fun h => absurd (Finset.mem_univ _) h)] at h0
      rw [smul_mul_assoc, map_smul, smul_eq_mul] at h0
      have hdisj : Disjoint A0 A0ᶜ := disjoint_compl_right
      let pA0 : Set.powersetCard (Fin s) A0.card := Set.powersetCard.ofCard rfl
      let pA0c : Set.powersetCard (Fin s) A0ᶜ.card := Set.powersetCard.ofCard rfl
      have hmul := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k e pA0 pA0c hdisj
      have heq : eFam A0 * eFam A0ᶜ = _ := hmul
      change g (Sum.inl A0) * formEval τ (eFam A0 * eFam A0ᶜ) = 0 at h0
      rw [heq, Units.smul_def, map_zsmul] at h0
      have hdisj_eq : ExteriorAlgebra.ιMulti_family k (A0.card + A0ᶜ.card) e
          (Set.powersetCard.disjUnion (s := pA0) (t := pA0c) hdisj) = eFam Finset.univ := by
        have hcard_u : (Finset.univ : Finset (Fin s)).card = A0.card + A0ᶜ.card := by simp
        have hfn : ∀ (m : ℕ) (hm : m = (Finset.univ : Finset (Fin s)).card) (P : Set.powersetCard (Fin s) m),
            P.val = Finset.univ → ExteriorAlgebra.ιMulti_family k m e P = eFam Finset.univ := by
          intro m hm P hP; subst hm; congr 1; apply Subtype.ext; exact hP
        exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pA0, pA0c])
      rw [hdisj_eq] at h0
      have hne_u : ((Set.powersetCard.permOfDisjoint (s := pA0) (t := pA0c) hdisj).sign : ℤ) • formEval τ (eFam Finset.univ) ≠ 0 := by
        rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := pA0) (t := pA0c) hdisj).sign with h | h <;>
        simpa [h] using heFull_ne
      exact (mul_eq_zero.mp h0).resolve_right hne_u
    intro x
    cases x with
    | inl A => exact hinl_zero A
    | inr BD => exact hinr_zero (r - BD.1.1.card) BD.1 BD.2 rfl
  -- Step 6: Count cardinality of Idx ≥ 2^s + 2^(s - 1)
  have : Module.Finite k (ExteriorAlgebra k V) :=
    Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
  have : Module.Finite k (SingleFormAlgebra τ) := Module.Finite.quotient _ _
  have hcard_le : Fintype.card Idx ≤ Module.finrank k (SingleFormAlgebra τ) :=
    hli.fintype_card_le_finrank
  have hprop_card : Fintype.card PropSub = 2 ^ r - 2 := by
    have hbij : Fintype.card PropSub = (((Finset.univ : Finset (Finset (Fin r))).erase ∅).erase Finset.univ).card := by
      dsimp only [PropSub]
      rw [Fintype.card_subtype]
      congr 1
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      rw [← Finset.ne_empty_iff_nonempty, and_comm]
    rw [hbij]
    have hne_eu : (Finset.univ : Finset (Fin r)) ≠ ∅ := by
      intro h
      exact Finset.notMem_empty (⟨0, by omega⟩ : Fin r) (h ▸ Finset.mem_univ _)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_eu, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hcard_u : (Finset.univ : Finset (Finset (Fin r))).card = 2 ^ r := by simp
    rw [hcard_u]
    omega
  have hidx_card : Fintype.card Idx = 2 ^ s + (2 ^ r - 2) * 2 ^ (s - r) := by
    dsimp only [Idx]
    rw [Fintype.card_sum, Fintype.card_prod, hprop_card]
    simp
  have harith : 2 ^ (s - 1) ≤ (2 ^ r - 2) * 2 ^ (s - r) := by
    have hpow2 : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul_sub : (2 ^ r - 2) * 2 ^ (s - r) = 2 ^ r * 2 ^ (s - r) - 2 * 2 ^ (s - r) :=
      Nat.sub_mul _ _ _
    rw [hmul_sub, ← Nat.pow_add, Nat.add_sub_of_le hrs]
    have h2pow : 2 * 2 ^ (s - r) = 2 ^ (s - r + 1) := by rw [pow_succ, mul_comm]
    rw [h2pow]
    have hle1 : s - r + 1 ≤ s - 1 := by omega
    have hpow_le : 2 ^ (s - r + 1) ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) hle1
    have h2s : 2 ^ s = 2 ^ (s - 1) + 2 ^ (s - 1) := by
      have hs1 : s = (s - 1) + 1 := by omega
      conv_lhs => rw [hs1, pow_succ, mul_two]
    omega
  omega

end CarlssonTopLength
