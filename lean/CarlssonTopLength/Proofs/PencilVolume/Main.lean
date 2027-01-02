-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.ExtAlg.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace CarlssonTopLength

/-!
# Theorem 9.1 (`pen:pencil:volume`): Decomposable Volume Form in a Pencil

Let `s ≥ 1` be an integer and `k` an algebraically closed field of characteristic different
from two. Suppose a two-dimensional space `T` of alternating `s`-forms has exterior quotient
algebra `FormAlgebra T` of total dimension less than `2^(s + 1)`. Then `T` contains a
volume form on a quotient.
-/

namespace PencilVolume

section QuotientAndEffective

universe u v

/-- Two alternating `m`-forms on `Fin n → R` are equal as soon as they agree on all tuples of
standard basis vectors `Pi.single (f r) 1`. -/
private theorem alternating_ext_stdBasis {R : Type*} [CommRing R]
    {N : Type*} [AddCommGroup N] [Module R N] {n m : ℕ}
    {τ₁ τ₂ : (Fin n → R) [⋀^Fin m]→ₗ[R] N}
    (h : ∀ f : Fin m → Fin n,
      τ₁ (fun r => Pi.single (f r) 1) = τ₂ (fun r => Pi.single (f r) 1)) :
    τ₁ = τ₂ := by
  rw [← sub_eq_zero]
  set η := τ₁ - τ₂
  have h0 : ∀ f : Fin m → Fin n, η (fun r => Pi.single (f r) 1) = 0 := fun f => by
    change τ₁ _ - τ₂ _ = 0
    exact sub_eq_zero.mpr (h f)
  ext v
  have hexp : ∀ (r : ℕ) (hr : r ≤ m) (w : Fin m → (Fin n → R)),
      (∀ i : Fin m, r ≤ i.1 → ∃ a : Fin n, w i = Pi.single a 1) → η w = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ w hw
      choose f hf using fun i : Fin m => hw i (Nat.zero_le _)
      have hwf : w = fun r => Pi.single (f r) 1 := funext hf
      rw [hwf]
      exact h0 f
    | succ r ih =>
      intro hr w hw
      let idx : Fin m := ⟨r, hr⟩
      have hw_idx : w idx = ∑ a : Fin n, w idx a • (Pi.single a (1 : R) : Fin n → R) := by
        ext a; simp [Finset.sum_apply, Pi.single_apply]
      have hupd : w = Function.update w idx
          (∑ a : Fin n, w idx a • (Pi.single a (1 : R) : Fin n → R)) := by
        ext i
        by_cases hi : i = idx
        · subst hi; rw [Function.update_self, ← hw_idx]
        · simp [Function.update_of_ne hi]
      rw [hupd, η.map_update_sum]
      apply Finset.sum_eq_zero
      intro a _
      rw [η.map_update_smul]
      have hz : η (Function.update w idx (Pi.single a 1)) = 0 := by
        apply ih (Nat.le_of_succ_le hr)
        intro i hi
        by_cases h_eq : i = idx
        · subst h_eq; exact ⟨a, by simp⟩
        · rw [Function.update_of_ne h_eq]
          have hne_val : i.1 ≠ r := fun he => h_eq (Fin.ext he)
          exact hw i (by omega)
      rw [hz, smul_zero]
  exact hexp m le_rfl v (fun i hi => absurd i.2 (not_lt.mpr hi))

/-- Every space of alternating `m`-forms on `Fin n → k` is finite-dimensional over `k`. -/
private instance instModuleFiniteAlternatingFin {k : Type*} [Field k] {n m : ℕ} :
    Module.Finite k ((Fin n → k) [⋀^Fin m]→ₗ[k] k) := by
  let evalBasis : ((Fin n → k) [⋀^Fin m]→ₗ[k] k) →ₗ[k] ((Fin m → Fin n) → k) :=
    { toFun := fun τ f => τ (fun r => Pi.single (f r) 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective evalBasis := fun _ _ h12 =>
    alternating_ext_stdBasis (fun f => congrFun h12 f)
  exact Module.Finite.of_injective evalBasis hinj

private theorem formEval_add {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] {s : ℕ}
    (τ₁ τ₂ : D [⋀^Fin s]→ₗ[k] k) (z : ExteriorAlgebra k D) :
    formEval (τ₁ + τ₂) z = formEval τ₁ z + formEval τ₂ z := by
  have hfun : (fun i : ℕ => if h : i = s then h ▸ (τ₁ + τ₂) else 0) =
      (fun i : ℕ => if h : i = s then h ▸ τ₁ else 0) +
      (fun i : ℕ => if h : i = s then h ▸ τ₂ else 0) := by
    ext i w
    by_cases hi : i = s
    · subst hi; simp
    · simp [hi]
  change ExteriorAlgebra.liftAlternating _ z = _
  rw [hfun, map_add, LinearMap.add_apply]
  rfl

private theorem one_mem_exteriorPower_zero {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] :
    (1 : ExteriorAlgebra k D) ∈ ⋀[k]^0 D := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k 0]
  exact Submodule.subset_span ⟨Fin.elim0, ExteriorAlgebra.ιMulti_zero_apply _⟩

private theorem map_ιMulti {k : Type u} [Field k]
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (m : ℕ) (w : Fin m → V) :
    ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti k m w) =
      ExteriorAlgebra.ιMulti k m (f ∘ w) := by
  induction m with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply, map_one]
  | succ m ih =>
    conv_lhs => rw [← Fin.cons_self_tail w, ExteriorAlgebra.ιMulti_succ_apply]
    have hhead : Fin.cons (w 0) (Fin.tail w) 0 = w 0 := rfl
    have htail : Matrix.vecTail (Fin.cons (w 0) (Fin.tail w)) = Fin.tail w := by
      ext i; rfl
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hhead, htail, ih (Fin.tail w)]
    have hfw : f ∘ w = Fin.cons (f (w 0)) (f ∘ Fin.tail w) := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    conv_rhs => rw [hfw, ExteriorAlgebra.ιMulti_succ_apply]
    rfl

/-- Quotienting `V` by `commonContractionKer T` and identifying the quotient with `Fin n → k`
preserves `finrank T`, `finrank (FormAlgebra T)`, and `IsVolumeForm`, while making
`commonContractionKer T' = ⊥` and placing the ambient vector space in universe `u`. -/
private theorem reduce_to_effective_coord
    {k : Type u} [Field k]
    {V : Type v} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {s : ℕ} (hs : 1 ≤ s)
    (T : Submodule k (V [⋀^Fin s]→ₗ[k] k)) :
    ∃ (n : ℕ) (T' : Submodule k ((Fin n → k) [⋀^Fin s]→ₗ[k] k)),
      commonContractionKer T' = ⊥ ∧
      Module.finrank k T' = Module.finrank k T ∧
      Module.finrank k (FormAlgebra T') = Module.finrank k (FormAlgebra T) ∧
      ((∃ τ' ∈ T', IsVolumeForm τ') → (∃ τ ∈ T, IsVolumeForm τ)) := by
  let K₀ : Submodule k V := commonContractionKer T
  let n : ℕ := Module.finrank k (V ⧸ K₀)
  let b : Module.Basis (Fin n) k (V ⧸ K₀) := Module.finBasis k (V ⧸ K₀)
  let π : V →ₗ[k] (Fin n → k) := b.equivFun.toLinearMap.comp K₀.mkQ
  have hπ_surj : Function.Surjective π := b.equivFun.surjective.comp (Submodule.mkQ_surjective K₀)
  have hπ_ker : LinearMap.ker π = K₀ := by
    ext x; simp [π]
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ_surj)
  have hπσ : ∀ x : Fin n → k, π (σ x) = x := fun x => LinearMap.congr_fun hσ x
  let descend : (V [⋀^Fin s]→ₗ[k] k) →ₗ[k] ((Fin n → k) [⋀^Fin s]→ₗ[k] k) :=
    { toFun := fun τ => τ.compLinearMap σ
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let T' : Submodule k ((Fin n → k) [⋀^Fin s]→ₗ[k] k) := T.map descend
  have hround : ∀ τ ∈ T, ∀ w : Fin s → V, (descend τ) (π ∘ w) = τ w := by
    intro τ hτ w
    apply apply_eq_of_sub_mem_contractionKer τ (σ ∘ π ∘ w) w
    intro i
    have hle : K₀ ≤ contractionKer τ := iInf_le (fun η : T => contractionKer η.1) ⟨τ, hτ⟩
    apply hle
    rw [← hπ_ker, LinearMap.mem_ker, map_sub]
    simp [hπσ]
  refine ⟨n, T', ?_, ?_, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    suffices hmem : σ w ∈ K₀ by
      have h0 : π (σ w) = 0 := by rwa [← hπ_ker, LinearMap.mem_ker] at hmem
      rwa [hπσ] at h0
    change σ w ∈ ⨅ τ : T, contractionKer τ.1
    rw [Submodule.mem_iInf]
    rintro ⟨τ, hτ⟩
    cases s with
    | zero => omega
    | succ m =>
      rw [mem_contractionKer_iff_curryLeft]
      ext u
      change τ (Fin.cons (σ w) u) = 0
      rw [← hround τ hτ (Fin.cons (σ w) u)]
      have hcomp : π ∘ Fin.cons (σ w) u = Fin.cons w (π ∘ u) := by
        ext i; refine Fin.cases (by simp [hπσ]) (fun _ => rfl) i
      rw [hcomp]
      have hw' : w ∈ contractionKer (descend τ) := by
        have hmem_inf : w ∈ ⨅ η : T', contractionKer η.1 := hw
        exact (Submodule.mem_iInf _).mp hmem_inf ⟨descend τ, Submodule.mem_map_of_mem hτ⟩
      have hcur : AlternatingMap.curryLeft (descend τ) w = 0 :=
        (mem_contractionKer_iff_curryLeft (descend τ) w).mp hw'
      exact congrFun (congrArg DFunLike.coe hcur) (π ∘ u)
  · have hinj : Function.Injective (descend.domRestrict T) := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      ext w
      have h1 : descend x (π ∘ w) = descend y (π ∘ w) := by
        have hxy' : descend x = descend y := hxy
        rw [hxy']
      rwa [hround x hx w, hround y hy w] at h1
    have hrange : LinearMap.range (descend.domRestrict T) = T' := by
      ext y; simp [T']
    calc Module.finrank k T'
        = Module.finrank k (LinearMap.range (descend.domRestrict T)) := by rw [hrange]
      _ = Module.finrank k T := LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj).symm
  · let F_π : ExteriorAlgebra k V →ₐ[k] ExteriorAlgebra k (Fin n → k) := ExteriorAlgebra.map π
    let F_σ : ExteriorAlgebra k (Fin n → k) →ₐ[k] ExteriorAlgebra k V := ExteriorAlgebra.map σ
    have hF_πσ : ∀ z : ExteriorAlgebra k (Fin n → k), F_π (F_σ z) = z := by
      have hcomp : F_π.comp F_σ = AlgHom.id k _ := by
        apply ExteriorAlgebra.hom_ext
        ext x
        simp [F_π, F_σ, hπσ]
      exact fun z => AlgHom.congr_fun hcomp z
    have heval : ∀ τ ∈ T, ∀ z : ExteriorAlgebra k V,
        formEval (descend τ) (F_π z) = formEval τ z := by
      intro τ hτ z
      have hz : z ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
      rw [← ExteriorAlgebra.ιMulti_span k] at hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp [ha, hb])
        (fun c a _ ha => by simp [ha]) hz
      rintro _ ⟨⟨m, w⟩, rfl⟩
      rw [show F_π (ExteriorAlgebra.ιMulti k m w) = ExteriorAlgebra.ιMulti k m (π ∘ w) from
        map_ιMulti π m w]
      by_cases hms : m = s
      · subst hms
        rw [formEval_ιMulti, formEval_ιMulti, hround τ hτ w]
      · rw [formEval_ιMulti_of_ne _ hms, formEval_ιMulti_of_ne _ hms]
    have hmap_π : ∀ z ∈ formIdealSubmodule T, F_π z ∈ formIdealSubmodule T' := by
      rintro z hz y' _ ⟨τ, hτ, rfl⟩
      rw [← hF_πσ y', ← map_mul, heval τ hτ (z * F_σ y')]
      exact hz (F_σ y') τ hτ
    have hmap_σ : ∀ z' ∈ formIdealSubmodule T', F_σ z' ∈ formIdealSubmodule T := by
      intro z' hz' y τ hτ
      rw [← heval τ hτ (F_σ z' * y), map_mul, hF_πσ z']
      exact hz' (F_π y) (descend τ) (Submodule.mem_map_of_mem hτ)
    let q_π : FormAlgebra T →ₗ[k] FormAlgebra T' :=
      Submodule.mapQ (formIdealSubmodule T) (formIdealSubmodule T') F_π.toLinearMap hmap_π
    let q_σ : FormAlgebra T' →ₗ[k] FormAlgebra T :=
      Submodule.mapQ (formIdealSubmodule T') (formIdealSubmodule T) F_σ.toLinearMap hmap_σ
    have hleft : q_σ.comp q_π = LinearMap.id := by
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ z =>
        change Submodule.Quotient.mk (F_σ (F_π z)) = Submodule.Quotient.mk z
        rw [Submodule.Quotient.eq]
        intro y τ hτ
        rw [← heval τ hτ ((F_σ (F_π z) - z) * y), map_mul, map_sub, hF_πσ (F_π z),
          sub_self, zero_mul, map_zero]
    have hright : q_π.comp q_σ = LinearMap.id := by
      apply LinearMap.ext
      intro q'
      induction q' using Submodule.Quotient.induction_on with
      | _ z' =>
        change Submodule.Quotient.mk (F_π (F_σ z')) = Submodule.Quotient.mk z'
        rw [hF_πσ]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap q_π q_σ hright hleft).symm
  · rintro ⟨τ', hτ'T', hvol⟩
    rcases hτ'T' with ⟨τ, hτT, rfl⟩
    rcases hvol with ⟨hτ'_ne, φ', hφ'⟩
    refine ⟨τ, hτT, ?_, fun i => (φ' i).comp π, ?_⟩
    · intro h0; apply hτ'_ne; rw [h0, map_zero]
    · ext w; rw [← hround τ hτT w, hφ']; rfl

/-- Boolean-masked ordered exterior product `∏_{mask i = true} ι(w i)`. -/
private noncomputable def boolProd (k : Type*) [Field k] {D : Type*} [AddCommGroup D] [Module k D] :
    {m : ℕ} → (Fin m → D) → (Fin m → Bool) → ExteriorAlgebra k D
  | 0, _, _ => 1
  | _ + 1, w, mask =>
      (if mask 0 then ExteriorAlgebra.ι k (w 0) else 1) *
        boolProd k (Fin.tail w) (Fin.tail mask)

private theorem boolProd_mem_exteriorPower (k : Type*) [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] :
    ∀ {m : ℕ} (w : Fin m → D) (mask : Fin m → Bool),
      boolProd k w mask ∈ ⋀[k]^((Finset.univ.filter fun i => mask i = true).card) D
  | 0, _, _ => by
      simp only [boolProd, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
      exact one_mem_exteriorPower_zero
  | m + 1, w, mask => by
      change (if mask 0 then ExteriorAlgebra.ι k (w 0) else 1) *
        boolProd k (Fin.tail w) (Fin.tail mask) ∈ _
      have ih := boolProd_mem_exteriorPower k (Fin.tail w) (Fin.tail mask)
      by_cases h0 : mask 0 = true
      · simp only [h0, ↓reduceIte]
        have hcard : (Finset.univ.filter fun i : Fin (m + 1) => mask i = true).card =
            1 + (Finset.univ.filter fun i : Fin m => Fin.tail mask i = true).card := by
          have : (Finset.univ.filter fun i : Fin (m + 1) => mask i = true) =
              insert 0 ((Finset.univ.filter fun i : Fin m => mask i.succ = true).map
                ⟨Fin.succ, Fin.succ_injective _⟩) := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [h0]
            · simp
          rw [this, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
          rfl
        rw [hcard]
        have hι : ExteriorAlgebra.ι k (w 0) ∈ ⋀[k]^1 D := by
          rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k 1]
          refine Submodule.subset_span ⟨fun _ => w 0, ?_⟩
          rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
        exact SetLike.GradedMul.mul_mem hι ih
      · have h0f : mask 0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, one_mul]
        have hcard : (Finset.univ.filter fun i : Fin (m + 1) => mask i = true).card =
            (Finset.univ.filter fun i : Fin m => Fin.tail mask i = true).card := by
          have : (Finset.univ.filter fun i : Fin (m + 1) => mask i = true) =
              (Finset.univ.filter fun i : Fin m => mask i.succ = true).map
                ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [h0f]
            · simp
          rw [this, Finset.card_map]
          rfl
        rwa [hcard]

private theorem boolProd_mul_eq_zero_of_overlap (k : Type*) [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] :
    ∀ {m : ℕ} (w : Fin m → D) (mask₁ mask₂ : Fin m → Bool),
      (∃ i : Fin m, mask₁ i = true ∧ mask₂ i = true) →
      boolProd k w mask₁ * boolProd k w mask₂ = 0
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | m + 1, w, mask₁, mask₂, ⟨i, hi₁, hi₂⟩ => by
      change ((if mask₁ 0 then ExteriorAlgebra.ι k (w 0) else 1) *
        boolProd k (Fin.tail w) (Fin.tail mask₁)) *
        ((if mask₂ 0 then ExteriorAlgebra.ι k (w 0) else 1) *
        boolProd k (Fin.tail w) (Fin.tail mask₂)) = 0
      set P₁ := boolProd k (Fin.tail w) (Fin.tail mask₁)
      set P₂ := boolProd k (Fin.tail w) (Fin.tail mask₂)
      set d₁ := (Finset.univ.filter fun j : Fin m => Fin.tail mask₁ j = true).card
      have hP₁ : P₁ ∈ ⋀[k]^d₁ D := boolProd_mem_exteriorPower k _ _
      refine Fin.cases ?_ (fun j => ?_) (motive := fun idx =>
        mask₁ idx = true → mask₂ idx = true → _) i hi₁ hi₂
      · intro h10 h20
        simp only [h10, h20, ↓reduceIte]
        have hcomm : ExteriorAlgebra.ι k (w 0) * P₁ = ((-1 : ℤ) ^ d₁) • (P₁ * ExteriorAlgebra.ι k (w 0)) :=
          ι_mul_mem_exteriorPower_anticomm (w 0) hP₁
        have hcomm' : P₁ * ExteriorAlgebra.ι k (w 0) = ((-1 : ℤ) ^ d₁) • (ExteriorAlgebra.ι k (w 0) * P₁) := by
          rw [hcomm, smul_smul, ← pow_add, Even.neg_one_pow ⟨d₁, rfl⟩, one_smul]
        calc (ExteriorAlgebra.ι k (w 0) * P₁) * (ExteriorAlgebra.ι k (w 0) * P₂)
            = ExteriorAlgebra.ι k (w 0) * ((P₁ * ExteriorAlgebra.ι k (w 0)) * P₂) := by
                simp only [mul_assoc]
          _ = ExteriorAlgebra.ι k (w 0) * ((((-1 : ℤ) ^ d₁) • (ExteriorAlgebra.ι k (w 0) * P₁)) * P₂) := by
                rw [hcomm']
          _ = ((-1 : ℤ) ^ d₁) • ((ExteriorAlgebra.ι k (w 0) * ExteriorAlgebra.ι k (w 0)) * (P₁ * P₂)) := by
                rw [smul_mul_assoc, mul_smul_comm]
                congr 1
                simp only [mul_assoc]
          _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
      · intro h1j h2j
        have ih : P₁ * P₂ = 0 :=
          boolProd_mul_eq_zero_of_overlap k (Fin.tail w) (Fin.tail mask₁) (Fin.tail mask₂)
            ⟨j, h1j, h2j⟩
        by_cases hm20 : mask₂ 0 = true
        · simp only [hm20, ↓reduceIte]
          set a₁ : ExteriorAlgebra k D := if mask₁ 0 then ExteriorAlgebra.ι k (w 0) else 1
          have hcomm : ExteriorAlgebra.ι k (w 0) * P₁ = ((-1 : ℤ) ^ d₁) • (P₁ * ExteriorAlgebra.ι k (w 0)) :=
            ι_mul_mem_exteriorPower_anticomm (w 0) hP₁
          have hcomm' : P₁ * ExteriorAlgebra.ι k (w 0) = ((-1 : ℤ) ^ d₁) • (ExteriorAlgebra.ι k (w 0) * P₁) := by
            rw [hcomm, smul_smul, ← pow_add, Even.neg_one_pow ⟨d₁, rfl⟩, one_smul]
          calc (a₁ * P₁) * (ExteriorAlgebra.ι k (w 0) * P₂)
              = a₁ * ((P₁ * ExteriorAlgebra.ι k (w 0)) * P₂) := by
                  simp only [mul_assoc]
            _ = a₁ * ((((-1 : ℤ) ^ d₁) • (ExteriorAlgebra.ι k (w 0) * P₁)) * P₂) := by
                  rw [hcomm']
            _ = ((-1 : ℤ) ^ d₁) • ((a₁ * ExteriorAlgebra.ι k (w 0)) * (P₁ * P₂)) := by
                  rw [smul_mul_assoc, mul_smul_comm]
                  congr 1
                  simp only [mul_assoc]
            _ = 0 := by rw [ih, mul_zero, smul_zero]
        · have hm20f : mask₂ 0 = false := Bool.eq_false_iff.mpr hm20
          simp only [hm20f, Bool.false_eq_true, ↓reduceIte, one_mul, mul_assoc, ih, mul_zero]

private theorem boolProd_mul_compl (k : Type*) [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] :
    ∀ {m : ℕ} (w : Fin m → D) (mask : Fin m → Bool),
      ∃ ε : ℤˣ,
        boolProd k w mask * boolProd k w (fun i => !mask i) =
          (ε : ℤ) • ExteriorAlgebra.ιMulti k m w
  | 0, w, _ => by
      refine ⟨1, ?_⟩
      rw [ExteriorAlgebra.ιMulti_zero_apply]
      change (1 : ExteriorAlgebra k D) * 1 = (1 : ℤ) • (1 : ExteriorAlgebra k D)
      simp
  | m + 1, w, mask => by
      obtain ⟨ε', ih⟩ := boolProd_mul_compl k (Fin.tail w) (Fin.tail mask)
      have htail : (fun i : Fin m => !(Fin.tail mask i)) = Fin.tail (fun i => !mask i) := rfl
      rw [htail] at ih
      set P₁ := boolProd k (Fin.tail w) (Fin.tail mask)
      set P₂ := boolProd k (Fin.tail w) (Fin.tail fun i => !mask i)
      set d₁ := (Finset.univ.filter fun j : Fin m => Fin.tail mask j = true).card
      have hP₁ : P₁ ∈ ⋀[k]^d₁ D := boolProd_mem_exteriorPower k _ _
      have hw_cons : ExteriorAlgebra.ιMulti k (m + 1) w =
          ExteriorAlgebra.ι k (w 0) * ExteriorAlgebra.ιMulti k m (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w, ExteriorAlgebra.ιMulti_succ_apply]
        have hhead : Fin.cons (w 0) (Fin.tail w) 0 = w 0 := rfl
        have hvt : Matrix.vecTail (Fin.cons (w 0) (Fin.tail w)) = Fin.tail w := by
          ext i; rfl
        rw [hhead, hvt]
      by_cases h0 : mask 0 = true
      · refine ⟨ε', ?_⟩
        change ((if mask 0 then ExteriorAlgebra.ι k (w 0) else 1) * P₁) *
          ((if !mask 0 then ExteriorAlgebra.ι k (w 0) else 1) * P₂) = _
        simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, mul_assoc]
        rw [ih, mul_smul_comm, hw_cons]
      · have h0f : mask 0 = false := Bool.eq_false_iff.mpr h0
        let δ : ℤˣ := (-1 : ℤˣ) ^ d₁
        refine ⟨δ * ε', ?_⟩
        change ((if mask 0 then ExteriorAlgebra.ι k (w 0) else 1) * P₁) *
          ((if !mask 0 then ExteriorAlgebra.ι k (w 0) else 1) * P₂) = _
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul]
        have hcomm : ExteriorAlgebra.ι k (w 0) * P₁ = ((-1 : ℤ) ^ d₁) • (P₁ * ExteriorAlgebra.ι k (w 0)) :=
          ι_mul_mem_exteriorPower_anticomm (w 0) hP₁
        have hcomm' : P₁ * ExteriorAlgebra.ι k (w 0) = (δ : ℤ) • (ExteriorAlgebra.ι k (w 0) * P₁) := by
          have hd : ((δ : ℤˣ) : ℤ) = (-1 : ℤ) ^ d₁ := by simp [δ]
          rw [hd, hcomm, smul_smul, ← pow_add, Even.neg_one_pow ⟨d₁, rfl⟩, one_smul]
        calc P₁ * (ExteriorAlgebra.ι k (w 0) * P₂)
            = (P₁ * ExteriorAlgebra.ι k (w 0)) * P₂ := (mul_assoc _ _ _).symm
          _ = ((δ : ℤ) • (ExteriorAlgebra.ι k (w 0) * P₁)) * P₂ := by rw [hcomm']
          _ = (δ : ℤ) • (ExteriorAlgebra.ι k (w 0) * (P₁ * P₂)) := by
                rw [smul_mul_assoc, mul_assoc]
          _ = ((δ * ε' : ℤˣ) : ℤ) • ExteriorAlgebra.ιMulti k (m + 1) w := by
                rw [ih, mul_smul_comm, smul_smul, hw_cons, Units.val_mul]

/-- **Step 1 of Theorem 9.1**: If `commonContractionKer T = ⊥`, `dim FormAlgebra T < 2^(s + 1)`,
and `T` contains no volume form, then every nonzero `τ ∈ T` is effective (`contractionKer τ = ⊥`). -/
private theorem contractionKer_eq_bot_of_no_volume
    {k : Type*} [Field k] {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D]
    {s : ℕ} (hs : 1 ≤ s)
    (T : Submodule k (D [⋀^Fin s]→ₗ[k] k))
    (hker0 : commonContractionKer T = ⊥)
    (hsmall : Module.finrank k (FormAlgebra T) < 2 ^ (s + 1))
    (hnovol : ∀ η ∈ T, ¬ IsVolumeForm η)
    {τ : D [⋀^Fin s]→ₗ[k] k} (hτT : τ ∈ T) (hτ_ne : τ ≠ 0) :
    contractionKer τ = ⊥ := by
  classical
  have : Module.Finite k (ExteriorAlgebra k D) := by
    let b := Module.finBasis k D
    exact Module.Finite.of_basis b.ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  by_contra hne_bot
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_not_common : v ∉ ⨅ η : T, contractionKer η.1 := by
    change v ∉ commonContractionKer T
    rw [hker0, Submodule.mem_bot]; exact hv_ne
  rw [Submodule.mem_iInf] at hv_not_common
  push Not at hv_not_common
  obtain ⟨⟨τ', hτ'T⟩, hv_not_τ'⟩ := hv_not_common
  cases s with
  | zero => omega
  | succ m =>
    have hcur_ne : AlternatingMap.curryLeft τ' v ≠ 0 :=
      mt (mem_contractionKer_iff_curryLeft τ' v).mpr hv_not_τ'
    have hex_w : ∃ w : Fin m → D, AlternatingMap.curryLeft τ' v w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcur_ne (AlternatingMap.ext hall)
    obtain ⟨w, hw_ne⟩ := hex_w
    have hI_le : formIdealSubmodule T ≤
        formIdealSubmodule (Submodule.span k ({τ} : Set (D [⋀^Fin (m + 1)]→ₗ[k] k))) := by
      intro x hx y η hη
      rw [Submodule.mem_span_singleton] at hη
      rcases hη with ⟨c, rfl⟩
      rw [formEval_smul, hx y τ hτT, mul_zero]
    let π_τ : FormAlgebra T →ₗ[k] SingleFormAlgebra τ :=
      Submodule.mapQ (formIdealSubmodule T) _ LinearMap.id hI_le
    have hπ_surj : Function.Surjective π_τ := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ z => exact ⟨Submodule.Quotient.mk z, rfl⟩
    let elem : (Fin m → Bool) → FormAlgebra T :=
      fun mask => (formIdealSubmodule T).mkQ (ExteriorAlgebra.ι k v * boolProd k w mask)
    have helem_ker : ∀ mask, elem mask ∈ LinearMap.ker π_τ := by
      intro mask
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (ExteriorAlgebra.ι k v * boolProd k w mask) =
        (0 : SingleFormAlgebra τ)
      rw [Submodule.Quotient.mk_eq_zero, mem_formIdealSubmodule_singleton]
      intro y
      rw [mul_assoc]
      exact hv_ker (boolProd k w mask * y)
    let elemKer : (Fin m → Bool) → LinearMap.ker π_τ :=
      fun mask => ⟨elem mask, helem_ker mask⟩
    have hli : LinearIndependent k elemKer := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hnotall
      push Not at hnotall
      let S : Finset (Fin m → Bool) := Finset.univ.filter fun mask => g mask ≠ 0
      have hS_ne : S.Nonempty := by
        rcases hnotall with ⟨mask, hmask⟩
        exact ⟨mask, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmask⟩⟩
      let deg (mask : Fin m → Bool) : ℕ :=
        (Finset.univ.filter fun i => mask i = true).card
      obtain ⟨mask₀, hmask₀_mem, hmask₀_min⟩ := S.exists_min_image deg hS_ne
      have hg0_ne : g mask₀ ≠ 0 := (Finset.mem_filter.mp hmask₀_mem).2
      have hsum_mem : ∑ mask : Fin m → Bool,
          g mask • (ExteriorAlgebra.ι k v * boolProd k w mask) ∈ formIdealSubmodule T := by
        have h1 : (formIdealSubmodule T).mkQ
            (∑ mask : Fin m → Bool, g mask • (ExteriorAlgebra.ι k v * boolProd k w mask)) = 0 := by
          rw [map_sum]
          simpa [elemKer, elem, Subtype.ext_iff] using congrArg Subtype.val hg
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      have heval0 := hsum_mem (boolProd k w (fun i => !mask₀ i)) τ' hτ'T
      rw [Finset.sum_mul, map_sum] at heval0
      rw [Finset.sum_eq_single mask₀] at heval0
      · obtain ⟨ε, hε⟩ := boolProd_mul_compl k w mask₀
        rw [smul_mul_assoc, map_smul, mul_assoc, hε, mul_smul_comm, map_zsmul,
          formEval_ι_mul, formEval_ιMulti] at heval0
        have hε_ne : ((ε : ℤ) : k) ≠ 0 := by
          rcases Int.units_eq_one_or ε with h | h <;> simp [h]
        have hmul0 : g mask₀ * (((ε : ℤ) : k) * AlternatingMap.curryLeft τ' v w) = 0 := by
          simpa [zsmul_eq_mul, smul_eq_mul] using heval0
        exact hg0_ne ((mul_eq_zero.mp hmul0).resolve_right (mul_ne_zero hε_ne hw_ne))
      · intro mask _ hne
        by_cases hgm : g mask = 0
        · simp [hgm]
        · have hmem : mask ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgm⟩
          have hmin : deg mask₀ ≤ deg mask := hmask₀_min mask hmem
          have hoverlap : ∃ i : Fin m, mask i = true ∧ (!mask₀ i) = true := by
            by_contra hno
            push Not at hno
            have hsub : (Finset.univ.filter fun i => mask i = true) ⊆
                (Finset.univ.filter fun i => mask₀ i = true) := by
              intro i hi
              rw [Finset.mem_filter] at hi ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have h2 := hno i hi.2
              cases hval : mask₀ i
              · simp [hval] at h2
              · rfl
            have heq_set := Finset.eq_of_subset_of_card_le hsub hmin
            apply hne
            funext i
            have : (i ∈ Finset.univ.filter fun j => mask j = true) ↔
                (i ∈ Finset.univ.filter fun j => mask₀ j = true) := by rw [heq_set]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            cases hm : mask i <;> cases hm0 : mask₀ i <;> simp_all
          rw [smul_mul_assoc, mul_assoc,
            boolProd_mul_eq_zero_of_overlap k w mask (fun i => !mask₀ i) hoverlap,
            mul_zero, smul_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ mask₀) h
    have hker_ge : 2 ^ m ≤ Module.finrank k (LinearMap.ker π_τ) := by
      have hcard := hli.fintype_card_le_finrank
      simpa [Fintype.card_fun, Fintype.card_fin] using hcard
    have hrange_eq : Module.finrank k (LinearMap.range π_τ) =
        Module.finrank k (SingleFormAlgebra τ) := by
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top]
    have hM_ge : 2 ^ (m + 1) + 2 ^ m ≤ Module.finrank k (SingleFormAlgebra τ) :=
      finrank_singleFormAlgebra_nonvolume_ge hs τ hτ_ne (hnovol τ hτT)
    have htot := LinearMap.finrank_range_add_finrank_ker π_τ
    rw [hrange_eq] at htot
    have hpow : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ m + 2 ^ m := by ring
    omega

/-! ### Graded Submodules of `FormAlgebra T` -/

private noncomputable def gradedPiece {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] {s : ℕ}
    (T : Submodule k (D [⋀^Fin s]→ₗ[k] k)) (m : ℕ) : Submodule k (FormAlgebra T) :=
  Submodule.map (formIdealSubmodule T).mkQ (⋀[k]^m D)

private theorem decompose_apply_of_mem_same {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] {i : ℕ} {x : ExteriorAlgebra k D}
    (hx : x ∈ ⋀[k]^i D) :
    ((DirectSum.decompose (fun n : ℕ => ⋀[k]^n D) x i : ⋀[k]^i D) : ExteriorAlgebra k D) = x :=
  DirectSum.decompose_of_mem_same (fun n : ℕ => ⋀[k]^n D) hx

private theorem decompose_apply_of_mem_ne {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] {i j : ℕ} {x : ExteriorAlgebra k D}
    (hx : x ∈ ⋀[k]^i D) (hij : i ≠ j) :
    ((DirectSum.decompose (fun n : ℕ => ⋀[k]^n D) x j : ⋀[k]^j D) : ExteriorAlgebra k D) = 0 :=
  DirectSum.decompose_of_mem_ne (fun n : ℕ => ⋀[k]^n D) hx hij

private theorem decompose_apply_add {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] (x y : ExteriorAlgebra k D) (j : ℕ) :
    ((DirectSum.decompose (fun n : ℕ => ⋀[k]^n D) (x + y) j : ⋀[k]^j D) : ExteriorAlgebra k D) =
      ((DirectSum.decompose (fun n : ℕ => ⋀[k]^n D) x j : ⋀[k]^j D) : ExteriorAlgebra k D) +
      ((DirectSum.decompose (fun n : ℕ => ⋀[k]^n D) y j : ⋀[k]^j D) : ExteriorAlgebra k D) := by
  have h := DirectSum.decompose_add (fun n : ℕ => ⋀[k]^n D) x y
  rw [h]
  rfl

private theorem finrank_graded_three_le {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D] {s : ℕ}
    (T : Submodule k (D [⋀^Fin s]→ₗ[k] k)) :
    Module.finrank k (gradedPiece T 0) + Module.finrank k (gradedPiece T 1) +
      Module.finrank k (gradedPiece T 2) ≤ Module.finrank k (FormAlgebra T) := by
  classical
  have : Module.Finite k (ExteriorAlgebra k D) :=
    Module.Finite.of_basis (Module.finBasis k D).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  have hdisj01 : Disjoint (gradedPiece T 0) (gradedPiece T 1) := by
    rw [Submodule.disjoint_def]
    intro q hq0 hq1
    rcases hq0 with ⟨x0, hx0, rfl⟩
    rcases hq1 with ⟨x1, hx1, h01⟩
    have hmem : x0 + (-x1) ∈ formIdealSubmodule T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (formIdealSubmodule T).mkQ (x0 + (-x1)) = 0
      rw [map_add, map_neg, h01, add_neg_cancel]
    have h1 := formIdealSubmodule_homogeneous T hmem 1
    rw [decompose_apply_add, decompose_apply_of_mem_ne hx0 (by decide),
      decompose_apply_of_mem_same (Submodule.neg_mem _ hx1), zero_add] at h1
    rw [← h01, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa using (formIdealSubmodule T).neg_mem h1
  have hdisj01_2 : Disjoint (gradedPiece T 0 ⊔ gradedPiece T 1) (gradedPiece T 2) := by
    rw [Submodule.disjoint_def]
    intro q hq01 hq2
    rw [Submodule.mem_sup] at hq01
    rcases hq01 with ⟨_, ⟨x0, hx0, rfl⟩, _, ⟨x1, hx1, rfl⟩, rfl⟩
    rcases hq2 with ⟨x2, hx2, heq⟩
    have hmem : x0 + x1 + (-x2) ∈ formIdealSubmodule T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (formIdealSubmodule T).mkQ (x0 + x1 + (-x2)) = 0
      rw [map_add, map_add, map_neg, heq, add_neg_cancel]
    have h2 := formIdealSubmodule_homogeneous T hmem 2
    rw [decompose_apply_add, decompose_apply_add,
      decompose_apply_of_mem_ne hx0 (by decide),
      decompose_apply_of_mem_ne hx1 (by decide),
      decompose_apply_of_mem_same (Submodule.neg_mem _ hx2), zero_add, zero_add] at h2
    rw [← heq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa using (formIdealSubmodule T).neg_mem h2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (gradedPiece T 0) (gradedPiece T 1)
  rw [hdisj01.eq_bot, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (gradedPiece T 0 ⊔ gradedPiece T 1) (gradedPiece T 2)
  rw [hdisj01_2.eq_bot, finrank_bot, add_zero] at h2
  let S012 : Submodule k (FormAlgebra T) := gradedPiece T 0 ⊔ gradedPiece T 1 ⊔ gradedPiece T 2
  have h3 : Module.finrank k S012 ≤ Module.finrank k (FormAlgebra T) := Submodule.finrank_le S012
  change Module.finrank k S012 = _ at h2
  omega

private theorem finrank_graded_four_le {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D] {s : ℕ}
    (T : Submodule k (D [⋀^Fin s]→ₗ[k] k)) :
    Module.finrank k (gradedPiece T 0) + Module.finrank k (gradedPiece T 1) +
      Module.finrank k (gradedPiece T 2) + Module.finrank k (gradedPiece T 3) ≤
      Module.finrank k (FormAlgebra T) := by
  classical
  have : Module.Finite k (ExteriorAlgebra k D) :=
    Module.Finite.of_basis (Module.finBasis k D).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  have hdisj01 : Disjoint (gradedPiece T 0) (gradedPiece T 1) := by
    rw [Submodule.disjoint_def]
    intro q hq0 hq1
    rcases hq0 with ⟨x0, hx0, rfl⟩
    rcases hq1 with ⟨x1, hx1, h01⟩
    have hmem : x0 + (-x1) ∈ formIdealSubmodule T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (formIdealSubmodule T).mkQ (x0 + (-x1)) = 0
      rw [map_add, map_neg, h01, add_neg_cancel]
    have h1 := formIdealSubmodule_homogeneous T hmem 1
    rw [decompose_apply_add, decompose_apply_of_mem_ne hx0 (by decide),
      decompose_apply_of_mem_same (Submodule.neg_mem _ hx1), zero_add] at h1
    rw [← h01, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa using (formIdealSubmodule T).neg_mem h1
  have hdisj01_2 : Disjoint (gradedPiece T 0 ⊔ gradedPiece T 1) (gradedPiece T 2) := by
    rw [Submodule.disjoint_def]
    intro q hq01 hq2
    rw [Submodule.mem_sup] at hq01
    rcases hq01 with ⟨_, ⟨x0, hx0, rfl⟩, _, ⟨x1, hx1, rfl⟩, rfl⟩
    rcases hq2 with ⟨x2, hx2, heq⟩
    have hmem : x0 + x1 + (-x2) ∈ formIdealSubmodule T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (formIdealSubmodule T).mkQ (x0 + x1 + (-x2)) = 0
      rw [map_add, map_add, map_neg, heq, add_neg_cancel]
    have h2 := formIdealSubmodule_homogeneous T hmem 2
    rw [decompose_apply_add, decompose_apply_add,
      decompose_apply_of_mem_ne hx0 (by decide),
      decompose_apply_of_mem_ne hx1 (by decide),
      decompose_apply_of_mem_same (Submodule.neg_mem _ hx2), zero_add, zero_add] at h2
    rw [← heq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa using (formIdealSubmodule T).neg_mem h2
  have hdisj012_3 : Disjoint
      (gradedPiece T 0 ⊔ gradedPiece T 1 ⊔ gradedPiece T 2) (gradedPiece T 3) := by
    rw [Submodule.disjoint_def]
    intro q hq012 hq3
    rw [Submodule.mem_sup] at hq012
    rcases hq012 with ⟨q01, hq01, _, ⟨x2, hx2, rfl⟩, rfl⟩
    rw [Submodule.mem_sup] at hq01
    rcases hq01 with ⟨_, ⟨x0, hx0, rfl⟩, _, ⟨x1, hx1, rfl⟩, rfl⟩
    rcases hq3 with ⟨x3, hx3, heq⟩
    have hmem : x0 + x1 + x2 + (-x3) ∈ formIdealSubmodule T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (formIdealSubmodule T).mkQ (x0 + x1 + x2 + (-x3)) = 0
      rw [map_add, map_add, map_add, map_neg, heq, add_neg_cancel]
    have h3 := formIdealSubmodule_homogeneous T hmem 3
    rw [decompose_apply_add, decompose_apply_add, decompose_apply_add,
      decompose_apply_of_mem_ne hx0 (by decide),
      decompose_apply_of_mem_ne hx1 (by decide),
      decompose_apply_of_mem_ne hx2 (by decide),
      decompose_apply_of_mem_same (Submodule.neg_mem _ hx3),
      zero_add, zero_add, zero_add] at h3
    rw [← heq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa using (formIdealSubmodule T).neg_mem h3
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (gradedPiece T 0) (gradedPiece T 1)
  rw [hdisj01.eq_bot, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (gradedPiece T 0 ⊔ gradedPiece T 1) (gradedPiece T 2)
  rw [hdisj01_2.eq_bot, finrank_bot, add_zero] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq
    (gradedPiece T 0 ⊔ gradedPiece T 1 ⊔ gradedPiece T 2) (gradedPiece T 3)
  rw [hdisj012_3.eq_bot, finrank_bot, add_zero] at h3
  let S0123 : Submodule k (FormAlgebra T) :=
    gradedPiece T 0 ⊔ gradedPiece T 1 ⊔ gradedPiece T 2 ⊔ gradedPiece T 3
  have h4 : Module.finrank k S0123 ≤ Module.finrank k (FormAlgebra T) := Submodule.finrank_le S0123
  change Module.finrank k S0123 = _ at h3
  omega

private theorem one_le_finrank_gradedPiece_zero {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D] {s : ℕ}
    (T : Submodule k (D [⋀^Fin s]→ₗ[k] k)) (hT_ne : T ≠ ⊥) :
    1 ≤ Module.finrank k (gradedPiece T 0) := by
  have : Module.Finite k (ExteriorAlgebra k D) :=
    Module.Finite.of_basis (Module.finBasis k D).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  obtain ⟨τ, hτT, hτ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
  have hex_w : ∃ w : Fin s → D, τ w ≠ 0 := by
    by_contra hall; push Not at hall; exact hτ_ne (AlternatingMap.ext hall)
  obtain ⟨w, hw⟩ := hex_w
  have hone_mem : (formIdealSubmodule T).mkQ 1 ∈ gradedPiece T 0 :=
    ⟨1, one_mem_exteriorPower_zero, rfl⟩
  have hone_ne : (formIdealSubmodule T).mkQ 1 ≠ 0 := by
    intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    have := h0 (ExteriorAlgebra.ιMulti k s w) τ hτT
    rw [one_mul, formEval_ιMulti] at this
    exact hw this
  have hnt : Nontrivial (gradedPiece T 0) := ⟨⟨0, ⟨_, hone_mem⟩, Subtype.coe_ne_coe.mp hone_ne.symm⟩⟩
  exact Module.finrank_pos

private theorem finrank_le_finrank_gradedPiece_one {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D] {s : ℕ}
    (T : Submodule k (D [⋀^Fin s]→ₗ[k] k)) (hker0 : commonContractionKer T = ⊥) :
    Module.finrank k D ≤ Module.finrank k (gradedPiece T 1) := by
  have : Module.Finite k (ExteriorAlgebra k D) :=
    Module.Finite.of_basis (Module.finBasis k D).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  let f : D →ₗ[k] gradedPiece T 1 :=
    LinearMap.codRestrict (gradedPiece T 1)
      ((formIdealSubmodule T).mkQ.comp (ExteriorAlgebra.ι k))
      (fun v => by
        refine ⟨ExteriorAlgebra.ι k v, ?_, rfl⟩
        rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k 1]
        refine Submodule.subset_span ⟨fun _ => v, ?_⟩
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one])
  have hinj : Function.Injective f := by
    intro u v huv
    rw [← sub_eq_zero]
    have h0 : (formIdealSubmodule T).mkQ (ExteriorAlgebra.ι k (u - v)) = 0 := by
      have hval : (f u).1 = (f v).1 := congrArg Subtype.val huv
      change (formIdealSubmodule T).mkQ (ExteriorAlgebra.ι k u) =
        (formIdealSubmodule T).mkQ (ExteriorAlgebra.ι k v) at hval
      rw [map_sub, map_sub, hval, sub_self]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    have hmem : u - v ∈ commonContractionKer T := by
      change u - v ∈ ⨅ τ : T, contractionKer τ.1
      rw [Submodule.mem_iInf]
      rintro ⟨τ, hτ⟩ y
      exact h0 y τ hτ
    rwa [hker0, Submodule.mem_bot] at hmem
  exact LinearMap.finrank_le_finrank_of_injective hinj

private theorem finrank_T_le_finrank_gradedPiece_top {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D] {s : ℕ}
    (T : Submodule k (D [⋀^Fin s]→ₗ[k] k)) :
    Module.finrank k T ≤ Module.finrank k (gradedPiece T s) := by
  have : Module.Finite k (ExteriorAlgebra k D) :=
    Module.Finite.of_basis (Module.finBasis k D).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  let Φ : T →ₗ[k] Module.Dual k (gradedPiece T s) :=
    { toFun := fun τ =>
        ((formIdealSubmodule T).liftQ (formEval τ.1)
          (fun x hx => by simpa using hx 1 τ.1 τ.2)).comp (gradedPiece T s).subtype
      map_add' := fun τ₁ τ₂ => by
        ext ⟨q, _⟩
        induction q using Submodule.Quotient.induction_on with
        | _ z => exact formEval_add τ₁.1 τ₂.1 z
      map_smul' := fun c τ => by
        ext ⟨q, _⟩
        induction q using Submodule.Quotient.induction_on with
        | _ z => exact formEval_smul c τ.1 z }
  have hinj : Function.Injective Φ := by
    intro τ₁ τ₂ h12
    apply Subtype.ext
    ext w
    have hmem : (formIdealSubmodule T).mkQ (ExteriorAlgebra.ιMulti k s w) ∈ gradedPiece T s := by
      refine ⟨ExteriorAlgebra.ιMulti k s w, ?_, rfl⟩
      rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k s]
      exact Submodule.subset_span ⟨w, rfl⟩
    have hev := LinearMap.congr_fun h12 ⟨_, hmem⟩
    change formEval τ₁.1 (ExteriorAlgebra.ιMulti k s w) =
      formEval τ₂.1 (ExteriorAlgebra.ιMulti k s w) at hev
    rwa [formEval_ιMulti, formEval_ιMulti] at hev
  calc Module.finrank k T
      ≤ Module.finrank k (Module.Dual k (gradedPiece T s)) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank k (gradedPiece T s) := Subspace.dual_finrank_eq

/-- For `s = 3`, the span `S_2` of all single contractions `{ι_v τ | τ ∈ T, v ∈ D}` embeds into
the dual of `gradedPiece T 2`, so `finrank k S_2 ≤ finrank k (gradedPiece T 2)`. -/
private noncomputable def singleContractionSpan {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D]
    (T : Submodule k (D [⋀^Fin 3]→ₗ[k] k)) : Submodule k (D [⋀^Fin 2]→ₗ[k] k) :=
  Submodule.span k { ω | ∃ τ ∈ T, ∃ v : D, ω = AlternatingMap.curryLeft τ v }

private noncomputable def embedSingleContraction {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D]
    (T : Submodule k (D [⋀^Fin 3]→ₗ[k] k)) :
    singleContractionSpan T →ₗ[k] Module.Dual k (gradedPiece T 2) :=
  have hvanish : ∀ ω ∈ singleContractionSpan T,
      ∀ z ∈ formIdealSubmodule T, formEval ω z = 0 := by
    intro ω hω
    refine Submodule.span_induction ?_
      (fun z _ => by rw [formEval_zero]; rfl)
      (fun a b _ _ ha hb z hz => by rw [formEval_add, ha z hz, hb z hz, add_zero])
      (fun c a _ ha z hz => by rw [formEval_smul, ha z hz, mul_zero]) hω
    rintro _ ⟨τ, hτ, v, rfl⟩ z hz
    rw [← formEval_ι_mul]
    have hmul := formIdealSubmodule_mul_left T hz (ExteriorAlgebra.ι k v)
    simpa using hmul 1 τ hτ
  { toFun := fun ω =>
      ((formIdealSubmodule T).liftQ (formEval ω.1) (hvanish ω.1 ω.2)).comp
        (gradedPiece T 2).subtype
    map_add' := fun ω₁ ω₂ => by
      ext ⟨q, _⟩
      induction q using Submodule.Quotient.induction_on with
      | _ z => exact formEval_add ω₁.1 ω₂.1 z
    map_smul' := fun c ω => by
      ext ⟨q, _⟩
      induction q using Submodule.Quotient.induction_on with
      | _ z => exact formEval_smul c ω.1 z }

private theorem embedSingleContraction_injective {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D]
    (T : Submodule k (D [⋀^Fin 3]→ₗ[k] k)) :
    Function.Injective (embedSingleContraction T) := by
  intro ω₁ ω₂ h12
  apply Subtype.ext
  ext w
  have hmem : (formIdealSubmodule T).mkQ (ExteriorAlgebra.ιMulti k 2 w) ∈ gradedPiece T 2 := by
    refine ⟨ExteriorAlgebra.ιMulti k 2 w, ?_, rfl⟩
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree k 2]
    exact Submodule.subset_span ⟨w, rfl⟩
  have hev := LinearMap.congr_fun h12 ⟨_, hmem⟩
  change formEval ω₁.1 (ExteriorAlgebra.ιMulti k 2 w) =
    formEval ω₂.1 (ExteriorAlgebra.ιMulti k 2 w) at hev
  rwa [formEval_ιMulti, formEval_ιMulti] at hev

private theorem finrank_singleContractionSpan_le_gradedPiece_two {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D]
    (T : Submodule k (D [⋀^Fin 3]→ₗ[k] k)) :
    Module.finrank k (singleContractionSpan T) ≤ Module.finrank k (gradedPiece T 2) := by
  have : Module.Finite k (ExteriorAlgebra k D) :=
    Module.Finite.of_basis (Module.finBasis k D).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  calc Module.finrank k (singleContractionSpan T)
      ≤ Module.finrank k (Module.Dual k (gradedPiece T 2)) :=
        LinearMap.finrank_le_finrank_of_injective (embedSingleContraction_injective T)
    _ = Module.finrank k (gradedPiece T 2) := Subspace.dual_finrank_eq

end QuotientAndEffective

/-! ### Wedge with a 1-Form, Even Rank of 2-Forms, and Base Cases `s = 1, 2, 3` -/

section BaseCases

/-- Exterior product `ξ ∧ σ` of a 1-form `ξ : D →ₗ[k] k` with an `m`-form `σ`. -/
private noncomputable def wedgeOne {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ : D →ₗ[k] k) (σ : D [⋀^Fin m]→ₗ[k] k) : D [⋀^Fin (m + 1)]→ₗ[k] k :=
  AlternatingMap.alternatizeUncurryFin (ξ.smulRight σ)

private theorem wedgeOne_apply {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ : D →ₗ[k] k) (σ : D [⋀^Fin m]→ₗ[k] k) (v : Fin (m + 1) → D) :
    wedgeOne ξ σ v = ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) * ξ (v i) * σ (i.removeNth v) := by
  rw [wedgeOne, AlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem wedgeOne_add_left {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ₁ ξ₂ : D →ₗ[k] k) (σ : D [⋀^Fin m]→ₗ[k] k) :
    wedgeOne (ξ₁ + ξ₂) σ = wedgeOne ξ₁ σ + wedgeOne ξ₂ σ := by
  ext v
  simp [wedgeOne_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem wedgeOne_smul_left {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (c : k) (ξ : D →ₗ[k] k) (σ : D [⋀^Fin m]→ₗ[k] k) :
    wedgeOne (c • ξ) σ = c • wedgeOne ξ σ := by
  ext v
  simp only [wedgeOne_apply, LinearMap.smul_apply, smul_eq_mul, smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem wedgeOne_add_right {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ : D →ₗ[k] k) (σ₁ σ₂ : D [⋀^Fin m]→ₗ[k] k) :
    wedgeOne ξ (σ₁ + σ₂) = wedgeOne ξ σ₁ + wedgeOne ξ σ₂ := by
  ext v
  simp [wedgeOne_apply, mul_add, Finset.sum_add_distrib]

private theorem wedgeOne_sub_right {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ : D →ₗ[k] k) (σ₁ σ₂ : D [⋀^Fin m]→ₗ[k] k) :
    wedgeOne ξ (σ₁ - σ₂) = wedgeOne ξ σ₁ - wedgeOne ξ σ₂ := by
  ext v
  simp [wedgeOne_apply, mul_sub, Finset.sum_sub_distrib]

private theorem wedgeOne_smul_right {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (c : k) (ξ : D →ₗ[k] k) (σ : D [⋀^Fin m]→ₗ[k] k) :
    wedgeOne ξ (c • σ) = c • wedgeOne ξ σ := by
  ext v
  simp only [wedgeOne_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem wedgeOne_zero_left {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (σ : D [⋀^Fin m]→ₗ[k] k) : wedgeOne (0 : D →ₗ[k] k) σ = 0 := by
  ext v; simp [wedgeOne_apply]

private theorem wedgeOne_zero_right {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ : D →ₗ[k] k) : wedgeOne ξ (0 : D [⋀^Fin m]→ₗ[k] k) = 0 := by
  ext v; simp [wedgeOne_apply]

private theorem wedgeOne_self {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ : D →ₗ[k] k) (σ : D [⋀^Fin m]→ₗ[k] k) :
    wedgeOne ξ (wedgeOne ξ σ) = 0 := by
  let f : D →ₗ[k] D →ₗ[k] (D [⋀^Fin m]→ₗ[k] k) := ξ.smulRight (ξ.smulRight σ)
  have hcomp : AlternatingMap.alternatizeUncurryFinLM ∘ₗ f = ξ.smulRight (wedgeOne ξ σ) := by
    ext x v
    simp [f, wedgeOne]
  have hsymm : ∀ x y : D, f x y = f y x := fun x y => by
    ext v
    change ξ x * (ξ y * σ v) = ξ y * (ξ x * σ v)
    ring
  have h0 := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hsymm
  rwa [hcomp] at h0

private theorem wedgeOne_anticomm {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ η : D →ₗ[k] k) (σ : D [⋀^Fin m]→ₗ[k] k) :
    wedgeOne ξ (wedgeOne η σ) = - wedgeOne η (wedgeOne ξ σ) := by
  have h := wedgeOne_self (ξ + η) σ
  rw [wedgeOne_add_left, wedgeOne_add_left, wedgeOne_add_right, wedgeOne_add_right,
    wedgeOne_self, wedgeOne_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Leibniz rule for contraction of `ξ ∧ σ`: `ι_u (ξ ∧ σ) = ξ(u) • σ - ξ ∧ (ι_u σ)`. -/
private theorem curryLeft_wedgeOne {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ξ : D →ₗ[k] k) (σ : D [⋀^Fin (m + 1)]→ₗ[k] k) (u : D) :
    AlternatingMap.curryLeft (wedgeOne ξ σ) u =
      ξ u • σ - wedgeOne ξ (AlternatingMap.curryLeft σ u) := by
  ext w
  change wedgeOne ξ σ (Matrix.vecCons u w) = _
  rw [wedgeOne_apply, Fin.sum_univ_succ]
  have h0 : Fin.removeNth 0 (Matrix.vecCons u w) = w := by ext i; rfl
  have hsucc : ∀ j : Fin (m + 1), Fin.removeNth j.succ (Matrix.vecCons u w) =
      Matrix.vecCons u (j.removeNth w) := fun j => by
    ext i
    refine Fin.cases rfl (fun r => ?_) i
    change (Matrix.vecCons u w) (j.succ.succAbove r.succ) = w (j.succAbove r)
    rw [Fin.succ_succAbove_succ]
    rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, h0,
    Matrix.cons_val_succ, hsucc, sub_apply, smul_apply,
    smul_eq_mul, wedgeOne_apply]
  rw [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : (-1 : k) ^ (j.succ : ℕ) = - ((-1 : k) ^ (j : ℕ)) := by
    rw [Fin.val_succ, pow_succ]; ring
  rw [hpow]
  change -((-1 : k) ^ (j : ℕ)) * ξ (w j) * (AlternatingMap.curryLeft σ u) (j.removeNth w) = _
  ring

/-- `ψ ∧ (φ₀ ∧ ⋯ ∧ φ_{m-1}) = ψ ∧ φ₀ ∧ ⋯ ∧ φ_{m-1}` via column-0 Laplace expansion. -/
private theorem wedgeOne_wedgeLinearForms {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] {m : ℕ}
    (ψ : D →ₗ[k] k) (φ : Fin m → (D →ₗ[k] k)) :
    wedgeOne ψ (wedgeLinearForms φ) =
      wedgeLinearForms (Fin.cons (α := fun _ => D →ₗ[k] k) ψ φ) := by
  ext v
  change wedgeOne ψ (wedgeLinearForms φ) v =
    Matrix.det (Matrix.of fun i j => (Fin.cons (α := fun _ => D →ₗ[k] k) ψ φ j) (v i))
  rw [Matrix.det_succ_column_zero, wedgeOne_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

/-- Convert a 1-form `D [⋀^Fin 1]→ₗ[k] k` to a linear functional `D →ₗ[k] k`, as a linear map. -/
private def oneFormToLinear {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D]
    (γ : D [⋀^Fin 1]→ₗ[k] k) : D →ₗ[k] k where
  toFun v := γ (fun _ => v)
  map_add' x y := by
    have h : (fun _ : Fin 1 => x + y) = Function.update (fun _ : Fin 1 => x) 0 (x + y) := by
      ext i; rw [Subsingleton.elim i 0]; simp
    rw [h, γ.map_update_add]
    have h1 : Function.update (fun _ : Fin 1 => x) 0 x = (fun _ : Fin 1 => x) := by
      ext i; rw [Subsingleton.elim i 0]; simp
    have h2 : Function.update (fun _ : Fin 1 => x) 0 y = (fun _ : Fin 1 => y) := by
      ext i; rw [Subsingleton.elim i 0]; simp
    rw [h1, h2]
  map_smul' c x := by
    have h : (fun _ : Fin 1 => c • x) = Function.update (fun _ : Fin 1 => x) 0 (c • x) := by
      ext i; rw [Subsingleton.elim i 0]; simp
    rw [h, γ.map_update_smul]
    have h1 : Function.update (fun _ : Fin 1 => x) 0 x = (fun _ : Fin 1 => x) := by
      ext i; rw [Subsingleton.elim i 0]; simp
    rw [h1]; rfl

private def oneFormToLinearLM {k : Type*} [CommRing k]
    {D : Type*} [AddCommGroup D] [Module k D] :
    (D [⋀^Fin 1]→ₗ[k] k) →ₗ[k] Module.Dual k D where
  toFun := oneFormToLinear
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem oneForm_eq_wedgeLinearForms {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D]
    (γ : D [⋀^Fin 1]→ₗ[k] k) :
    γ = wedgeLinearForms (fun _ : Fin 1 => oneFormToLinear γ) := by
  ext w
  change γ w = Matrix.det (Matrix.of fun _ _ : Fin 1 => γ (fun _ => w 0))
  rw [Matrix.det_fin_one]
  have hw : w = fun _ : Fin 1 => w 0 := by ext i; rw [Subsingleton.elim i 0]
  conv_lhs => rw [hw]
  rfl

/-- Construct an alternating 2-form from an alternating bilinear map `B x x = 0`. -/
private def mkAlt2 {k : Type*} [CommRing k]
    {E : Type*} [AddCommGroup E] [Module k E]
    (B : E →ₗ[k] E →ₗ[k] k) (halt : ∀ x : E, B x x = 0) :
    E [⋀^Fin 2]→ₗ[k] k where
  toFun v := B (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update_self]
  map_update_smul' v i c x := by
    fin_cases i <;> simp [Function.update_self]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv; change B (v 0) (v 1) = 0; rw [hv]; exact halt _
    · dsimp at hv; change B (v 0) (v 1) = 0; rw [hv]; exact halt _
    · exact absurd rfl hij

/-- **Case `s = 1`**: Every nonzero 1-form is a volume form, and `finrank T = 2` supplies one. -/
private theorem case_s_eq_one {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D]
    (T : Submodule k (D [⋀^Fin 1]→ₗ[k] k))
    (hT : Module.finrank k T = 2) :
    ∃ τ ∈ T, IsVolumeForm τ := by
  have hne : T ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hT; omega
  obtain ⟨τ, hτT, hτ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨τ, hτT, hτ_ne, fun _ => oneFormToLinear τ, oneForm_eq_wedgeLinearForms τ⟩

/-- Over an algebraically closed field, any pencil `a • f₀ + b • f₁` of linear maps `U →ₗ[k] W`
with `1 ≤ finrank U` and `finrank W ≤ finrank U` admits a nontrivial non-injective member. -/
private theorem exists_pencil_noninjective {k : Type*} [Field k] [IsAlgClosed k]
    {U W : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (f₀ f₁ : U →ₗ[k] W)
    (hU : 1 ≤ Module.finrank k U) (hWU : Module.finrank k W ≤ Module.finrank k U) :
    ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ ∃ u : U, u ≠ 0 ∧ (a • f₀ + b • f₁) u = 0 := by
  by_cases hinj : Function.Injective f₁
  · have hUW : Module.finrank k U ≤ Module.finrank k W :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have hdim : Module.finrank k U = Module.finrank k W := le_antisymm hUW hWU
    have hsurj : Function.Surjective f₁ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    let e₁ : U ≃ₗ[k] W := LinearEquiv.ofBijective f₁ ⟨hinj, hsurj⟩
    have : Nontrivial U := by
      let b := Module.finBasis k U
      exact ⟨⟨0, b ⟨0, hU⟩, (b.ne_zero ⟨0, hU⟩).symm⟩⟩
    let g : Module.End k U := e₁.symm.toLinearMap.comp f₀
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue g
    obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
    have hu_ne : u ≠ 0 := (Module.End.hasEigenvector_iff.mp hu).2
    have hgu : g u = μ • u := hu.apply_eq_smul
    refine ⟨1, -μ, Or.inl one_ne_zero, u, hu_ne, ?_⟩
    have hf0u : f₀ u = μ • f₁ u := by
      have h1 : e₁ (g u) = e₁ (μ • u) := congrArg e₁ hgu
      have h2 : e₁ (g u) = f₀ u := e₁.apply_symm_apply (f₀ u)
      have h3 : e₁ (μ • u) = μ • f₁ u := by rw [map_smul]; rfl
      rw [← h2, h1, h3]
    simp [hf0u, neg_smul]
  · have hker_ne : LinearMap.ker f₁ ≠ ⊥ := by
      rwa [← LinearMap.ker_eq_bot] at hinj
    obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine ⟨0, 1, Or.inr one_ne_zero, u, hu_ne, ?_⟩
    simpa using hu_ker

private theorem mem_contractionKer_two_iff {k : Type*} [Field k]
    {E : Type*} [AddCommGroup E] [Module k E]
    (η : E [⋀^Fin 2]→ₗ[k] k) (x : E) :
    x ∈ contractionKer η ↔ ∀ y : E, η ![x, y] = 0 := by
  rw [mem_contractionKer_iff_curryLeft]
  constructor
  · intro h y
    have h1 := congrFun (congrArg DFunLike.coe h) (fun _ : Fin 1 => y)
    have hcons : Matrix.vecCons x (fun _ : Fin 1 => y) = ![x, y] := by
      ext i; fin_cases i <;> rfl
    rwa [← hcons]
  · intro h; ext z
    have hcons : Matrix.vecCons x z = ![x, z 0] := by
      ext i; fin_cases i <;> rfl
    change η (Matrix.vecCons x z) = 0
    rw [hcons, h (z 0)]

/-- Every alternating 2-form on a finite-dimensional space has even effective dimension. -/
private theorem even_finrank_quotient_contractionKer_two {k : Type*} [Field k] :
    ∀ (d : ℕ) {D : Type*} [AddCommGroup D] [Module k D] [Module.Finite k D],
      Module.finrank k D = d →
      ∀ (ω : D [⋀^Fin 2]→ₗ[k] k), Even (Module.finrank k (D ⧸ contractionKer ω)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro D _ _ _ hd ω
    by_cases hω : ω = 0
    · subst hω
      have htop : contractionKer (0 : D [⋀^Fin 2]→ₗ[k] k) = ⊤ := by
        rw [eq_top_iff]; intro v _ y; rw [formEval_zero]; rfl
      rw [htop]
      have : Subsingleton (D ⧸ (⊤ : Submodule k D)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      rw [Module.finrank_zero_of_subsingleton]
      exact Even.zero
    · have hex_w : ∃ w : Fin 2 → D, ω w ≠ 0 := by
        by_contra hall; push Not at hall; exact hω (AlternatingMap.ext hall)
      obtain ⟨w, hw⟩ := hex_w
      let u : D := (ω w)⁻¹ • w 0
      let v : D := w 1
      have huv1 : ω ![u, v] = 1 := by
        have hupd : (![u, v] : Fin 2 → D) = Function.update w 0 u := by
          ext i; fin_cases i <;> simp [u, v]
        rw [hupd, ω.map_update_smul, Function.update_eq_self, smul_eq_mul, inv_mul_cancel₀ hw]
      have hswap : ∀ x y : D, ω ![x, y] = - ω ![y, x] := fun x y => by
        have h := ω.map_swap ![y, x] (i := 0) (j := 1) (by decide)
        have hcomp : (![y, x] ∘ Equiv.swap (0 : Fin 2) 1) = ![x, y] := by
          ext i; fin_cases i <;> rfl
        rwa [hcomp] at h
      let α_v : D →ₗ[k] k := - oneFormToLinear (AlternatingMap.curryLeft ω v)
      let α_u : D →ₗ[k] k := oneFormToLinear (AlternatingMap.curryLeft ω u)
      have hα_v_apply : ∀ x : D, α_v x = ω ![x, v] := fun x => by
        change - ω (Matrix.vecCons v (fun _ : Fin 1 => x)) = ω ![x, v]
        have hc : Matrix.vecCons v (fun _ : Fin 1 => x) = ![v, x] := by ext i; fin_cases i <;> rfl
        rw [hc, hswap v x, neg_neg]
      have hα_u_apply : ∀ x : D, α_u x = ω ![u, x] := fun x => by
        change ω (Matrix.vecCons u (fun _ : Fin 1 => x)) = ω ![u, x]
        have hc : Matrix.vecCons u (fun _ : Fin 1 => x) = ![u, x] := by ext i; fin_cases i <;> rfl
        rw [hc]
      have hvu : α_v u = 1 := by rw [hα_v_apply, huv1]
      have hvv : α_v v = 0 := by
        rw [hα_v_apply]; exact ω.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)
      have huu : α_u u = 0 := by
        rw [hα_u_apply]; exact ω.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
      have huv : α_u v = 1 := by rw [hα_u_apply, huv1]
      let L : D →ₗ[k] (Fin 2 → k) := LinearMap.pi ![α_v, α_u]
      let σ : (Fin 2 → k) →ₗ[k] D :=
        (LinearMap.proj (R := k) (φ := fun _ : Fin 2 => k) 0).smulRight u +
        (LinearMap.proj (R := k) (φ := fun _ : Fin 2 => k) 1).smulRight v
      have hLσ : ∀ c : Fin 2 → k, L (σ c) = c := fun c => by
        ext i; fin_cases i <;> simp [L, σ, hvu, hvv, huu, huv]
      have hL_surj : Function.Surjective L := fun c => ⟨σ c, hLσ c⟩
      let W : Submodule k D := LinearMap.ker L
      have hdim_W : Module.finrank k W + 2 = d := by
        have hrk := LinearMap.finrank_range_add_finrank_ker L
        rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_fin_fun] at hrk
        change 2 + Module.finrank k W = Module.finrank k D at hrk
        omega
      let ω_W : W [⋀^Fin 2]→ₗ[k] k := ω.compLinearMap W.subtype
      have hker_eq : contractionKer ω = Submodule.map W.subtype (contractionKer ω_W) := by
        ext z
        rw [mem_contractionKer_two_iff]
        constructor
        · intro hz
          have hzW : z ∈ W := by
            change L z = 0
            ext i; fin_cases i
            · change α_v z = 0; rw [hα_v_apply]; exact hz v
            · change α_u z = 0; rw [hα_u_apply, hswap u z, hz u, neg_zero]
          refine ⟨⟨z, hzW⟩, (mem_contractionKer_two_iff ω_W ⟨z, hzW⟩).mpr ?_, rfl⟩
          intro ⟨y, hyW⟩
          change ω (W.subtype ∘ ![⟨z, hzW⟩, ⟨y, hyW⟩]) = 0
          have hc : (W.subtype ∘ ![⟨z, hzW⟩, ⟨y, hyW⟩]) = ![z, y] := by
            ext i; fin_cases i <;> rfl
          rw [hc]
          exact hz y
        · rintro ⟨⟨z, hzW⟩, hz_ker, rfl⟩ y
          have hz_ker' := (mem_contractionKer_two_iff ω_W ⟨z, hzW⟩).mp hz_ker
          have hzL : L z = 0 := hzW
          have hzv : ω ![z, v] = 0 := by
            have : α_v z = 0 := congrFun hzL 0
            rwa [hα_v_apply] at this
          have hzu : ω ![z, u] = 0 := by
            have : α_u z = 0 := congrFun hzL 1
            rw [hα_u_apply] at this
            rw [hswap z u, this, neg_zero]
          have hyW : y - σ (L y) ∈ W := by
            change L (y - σ (L y)) = 0
            rw [map_sub, hLσ (L y), sub_self]
          let lin_z : D →ₗ[k] k := oneFormToLinear (AlternatingMap.curryLeft ω z)
          have hlin_z : ∀ x : D, lin_z x = ω ![z, x] := fun x => by
            change ω (Matrix.vecCons z (fun _ : Fin 1 => x)) = ω ![z, x]
            have hc : Matrix.vecCons z (fun _ : Fin 1 => x) = ![z, x] := by
              ext i; fin_cases i <;> rfl
            rw [hc]
          have hy_split : y = L y 0 • u + L y 1 • v + (y - σ (L y)) := by simp [σ]
          have h1 : lin_z (L y 0 • u) = 0 := by
            rw [LinearMap.map_smul, hlin_z u, hzu, smul_zero]
          have h2 : lin_z (L y 1 • v) = 0 := by
            rw [LinearMap.map_smul, hlin_z v, hzv, smul_zero]
          have h3 : lin_z (y - σ (L y)) = 0 := by
            rw [hlin_z]
            have hc : (W.subtype ∘ ![⟨z, hzW⟩, ⟨y - σ (L y), hyW⟩]) = ![z, y - σ (L y)] := by
              ext i; fin_cases i <;> rfl
            rw [← hc]
            exact hz_ker' ⟨y - σ (L y), hyW⟩
          change ω ![z, y] = 0
          rw [← hlin_z y]
          conv_lhs => rw [hy_split]
          rw [LinearMap.map_add, LinearMap.map_add, h1, h2, h3, add_zero, add_zero]
      have hker_dim : Module.finrank k (contractionKer ω) =
          Module.finrank k (contractionKer ω_W) := by
        rw [hker_eq]
        exact Submodule.finrank_map_subtype_eq W (contractionKer ω_W)
      have hq1 := Submodule.finrank_quotient_add_finrank (contractionKer ω)
      have hq2 := Submodule.finrank_quotient_add_finrank (contractionKer ω_W)
      have hq_eq : Module.finrank k (D ⧸ contractionKer ω) =
          Module.finrank k (W ⧸ contractionKer ω_W) + 2 := by omega
      rw [hq_eq]
      have hev_W : Even (Module.finrank k (W ⧸ contractionKer ω_W)) :=
        ih (Module.finrank k W) (by omega) rfl ω_W
      exact hev_W.add ⟨1, rfl⟩

/-- Every 2-dimensional pencil of alternating 2-forms on a space `W` of dimension `≤ 4` over an
algebraically closed field contains a decomposable volume 2-form. -/
private theorem exists_volume_two_form_of_finrank_le_four
    {k : Type*} [Field k] [IsAlgClosed k]
    {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (hW : Module.finrank k W ≤ 4)
    (ω₀ ω₁ : W [⋀^Fin 2]→ₗ[k] k)
    (hli : ∀ a b : k, a • ω₀ + b • ω₁ = 0 → a = 0 ∧ b = 0) :
    ∃ a b : k, IsVolumeForm (a • ω₀ + b • ω₁) := by
  have hω₀_ne : ω₀ ≠ 0 := fun h0 => one_ne_zero (hli 1 0 (by simp [h0])).1
  have hrank_pos_of_ne : ∀ ω : W [⋀^Fin 2]→ₗ[k] k, ω ≠ 0 →
      1 ≤ Module.finrank k (W ⧸ contractionKer ω) := by
    intro ω hne
    have hex_w : ∃ w : Fin 2 → W, ω w ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (AlternatingMap.ext hall)
    obtain ⟨w, hw⟩ := hex_w
    have hnot : (contractionKer ω).mkQ (w 0) ≠ 0 := by
      intro h0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact hw (apply_eq_zero_of_mem_contractionKer ω w 0 h0)
    have : Nontrivial (W ⧸ contractionKer ω) := ⟨⟨0, _, hnot.symm⟩⟩
    exact Module.finrank_pos
  have hev₀ := even_finrank_quotient_contractionKer_two (Module.finrank k W) rfl ω₀
  have hle₀ : Module.finrank k (W ⧸ contractionKer ω₀) ≤ Module.finrank k W :=
    Submodule.finrank_quotient_le _
  have hpos₀ := hrank_pos_of_ne ω₀ hω₀_ne
  by_cases hr2 : Module.finrank k (W ⧸ contractionKer ω₀) = 2
  · refine ⟨1, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    exact (isVolumeForm_iff_finrank_effective_eq (by decide) ω₀ hω₀_ne).mpr hr2
  · have hr4 : Module.finrank k (W ⧸ contractionKer ω₀) = 4 := by
      rcases hev₀ with ⟨m, hm⟩; omega
    have hW4 : Module.finrank k W = 4 := by omega
    let toMap (ω : W [⋀^Fin 2]→ₗ[k] k) : W →ₗ[k] Module.Dual k W :=
      oneFormToLinearLM.comp ω.curryLeft
    have hdual_le : Module.finrank k (Module.Dual k W) ≤ Module.finrank k W := by
      rw [Subspace.dual_finrank_eq]
    obtain ⟨a, b, hab_ne, u, hu_ne, hu_ker⟩ :=
      exists_pencil_noninjective (toMap ω₀) (toMap ω₁)
        (by omega : 1 ≤ Module.finrank k W) hdual_le
    let ω := a • ω₀ + b • ω₁
    have hω_ne : ω ≠ 0 := by
      intro h0
      have ⟨ha, hb⟩ := hli a b h0
      rcases hab_ne with h | h <;> exact h (by assumption)
    have hu_in_ker : u ∈ contractionKer ω := by
      rw [mem_contractionKer_iff_curryLeft]
      ext z
      have hz : z = fun _ : Fin 1 => z 0 := by ext i; rw [Subsingleton.elim i 0]
      rw [hz]
      have hev := LinearMap.congr_fun hu_ker (z 0)
      exact hev
    have hker_pos : 1 ≤ Module.finrank k (contractionKer ω) := by
      have : Nontrivial (contractionKer ω) := ⟨⟨0, ⟨u, hu_in_ker⟩, Subtype.coe_ne_coe.mp hu_ne.symm⟩⟩
      exact Module.finrank_pos
    have hq_sum := Submodule.finrank_quotient_add_finrank (contractionKer ω)
    have hev := even_finrank_quotient_contractionKer_two (Module.finrank k W) rfl ω
    have hpos := hrank_pos_of_ne ω hω_ne
    have hq2 : Module.finrank k (W ⧸ contractionKer ω) = 2 := by
      rcases hev with ⟨m, hm⟩; omega
    exact ⟨a, b, (isVolumeForm_iff_finrank_effective_eq (by decide) ω hω_ne).mpr hq2⟩

/-- Extract a 2-element basis `(τ₀, τ₁)` of `T` when `finrank k T = 2`. -/
private theorem exists_basis_pair {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M]
    (T : Submodule k M) [Module.Finite k T] (hT : Module.finrank k T = 2) :
    ∃ τ₀ τ₁ : M, τ₀ ∈ T ∧ τ₁ ∈ T ∧
      (∀ a b : k, a • τ₀ + b • τ₁ = 0 → a = 0 ∧ b = 0) ∧
      T = Submodule.span k {τ₀, τ₁} := by
  let b : Module.Basis (Fin 2) k T := Module.finBasisOfFinrankEq k T hT
  refine ⟨(b 0).1, (b 1).1, (b 0).2, (b 1).2, ?_, ?_⟩
  · intro a c hac
    have hsub : a • b 0 + c • b 1 = 0 := Subtype.ext hac
    have hsum : ∑ i : Fin 2, (![a, c] i) • b i = 0 := by
      rw [Fin.sum_univ_two]; exact hsub
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent ![a, c] hsum
    exact ⟨hli 0, hli 1⟩
  · apply le_antisymm
    · intro x hx
      have hrepr := b.sum_repr ⟨x, hx⟩
      have hval := congrArg Subtype.val hrepr
      rw [Fin.sum_univ_two] at hval
      simp only [Submodule.coe_add, Submodule.coe_smul] at hval
      rw [← hval]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rw [Submodule.span_le]
      rintro x (rfl | hx)
      · exact (b 0).2
      · rw [Set.mem_singleton_iff.mp hx]; exact (b 1).2

/-- **Case `s = 2`**. -/
private theorem case_s_eq_two {k : Type*} [Field k] [IsAlgClosed k]
    {n : ℕ} (T : Submodule k ((Fin n → k) [⋀^Fin 2]→ₗ[k] k))
    (hker0 : commonContractionKer T = ⊥)
    (hT : Module.finrank k T = 2)
    (hsmall : Module.finrank k (FormAlgebra T) < 2 ^ (2 + 1)) :
    ∃ τ ∈ T, IsVolumeForm τ := by
  have hT_ne : T ≠ ⊥ := by intro h; rw [h, finrank_bot] at hT; omega
  have h0 := one_le_finrank_gradedPiece_zero T hT_ne
  have h1 := finrank_le_finrank_gradedPiece_one T hker0
  rw [Module.finrank_fin_fun] at h1
  have h2 := finrank_T_le_finrank_gradedPiece_top T
  rw [hT] at h2
  have hsum := finrank_graded_three_le T
  have hn4 : n ≤ 4 := by norm_num at hsmall; omega
  obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hli, _⟩ := exists_basis_pair T hT
  obtain ⟨a, b, hvol⟩ := exists_volume_two_form_of_finrank_le_four
    (by simpa [Module.finrank_fin_fun] using hn4) τ₀ τ₁ hli
  exact ⟨a • τ₀ + b • τ₁, T.add_mem (T.smul_mem a hτ₀) (T.smul_mem b hτ₁), hvol⟩

/-- Helper for `s = 3`: if a nonzero 3-form `τ` satisfies `α ∧ τ = 0` and `α' ∧ τ = 0` for two
linearly independent 1-forms `α, α'`, then `τ` is a volume form. -/
private theorem isVolumeForm_three_of_two_wedgeOne_eq_zero {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D]
    {τ : D [⋀^Fin 3]→ₗ[k] k} (hτ : τ ≠ 0)
    {α α' : D →ₗ[k] k}
    (hli : ∀ a b : k, a • α + b • α' = 0 → a = 0 ∧ b = 0)
    (hα : wedgeOne α τ = 0) (hα' : wedgeOne α' τ = 0) :
    IsVolumeForm τ := by
  have hker_not_le : ¬ LinearMap.ker α ≤ LinearMap.ker α' := by
    intro hle
    have hα_ne : α ≠ 0 := fun h0 => one_ne_zero (hli 1 0 (by simp [h0])).1
    have hex_w : ∃ w : D, α w ≠ 0 := by
      by_contra hall; push Not at hall; exact hα_ne (LinearMap.ext hall)
    obtain ⟨w, hw⟩ := hex_w
    let c := α' w * (α w)⁻¹
    have hdiff : (-c) • α + (1 : k) • α' = 0 := by
      apply LinearMap.ext; intro x
      have hx_ker : x - (α x * (α w)⁻¹) • w ∈ LinearMap.ker α := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw,
          mul_one, sub_self]
      have hx_ker' : α' (x - (α x * (α w)⁻¹) • w) = 0 := hle hx_ker
      rw [map_sub, map_smul, smul_eq_mul] at hx_ker'
      change (-c) * α x + 1 * α' x = 0
      have : α' x = α x * (α w)⁻¹ * α' w := sub_eq_zero.mp hx_ker'
      rw [this]; dsimp [c]; ring
    exact one_ne_zero (hli (-c) 1 hdiff).2
  have hker'_not_le : ¬ LinearMap.ker α' ≤ LinearMap.ker α := by
    intro hle
    have hα'_ne : α' ≠ 0 := fun h0 => one_ne_zero (hli 0 1 (by simp [h0])).2
    have hex_w : ∃ w : D, α' w ≠ 0 := by
      by_contra hall; push Not at hall; exact hα'_ne (LinearMap.ext hall)
    obtain ⟨w, hw⟩ := hex_w
    let c := α w * (α' w)⁻¹
    have hdiff : (1 : k) • α + (-c) • α' = 0 := by
      apply LinearMap.ext; intro x
      have hx_ker : x - (α' x * (α' w)⁻¹) • w ∈ LinearMap.ker α' := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw,
          mul_one, sub_self]
      have hx_ker' : α (x - (α' x * (α' w)⁻¹) • w) = 0 := hle hx_ker
      rw [map_sub, map_smul, smul_eq_mul] at hx_ker'
      change 1 * α x + (-c) * α' x = 0
      have : α x = α' x * (α' w)⁻¹ * α w := sub_eq_zero.mp hx_ker'
      rw [this]; dsimp [c]; ring
    exact one_ne_zero (hli 1 (-c) hdiff).1
  rw [not_le_iff_exists_mem_notMem] at hker_not_le hker'_not_le
  obtain ⟨w', hw'_α, hw'_α'⟩ := hker_not_le
  obtain ⟨w, hw_α', hw_α⟩ := hker'_not_le
  let u : D := (α w)⁻¹ • w
  let u' : D := (α' w')⁻¹ • w'
  have hαu : α u = 1 := by simp [u, inv_mul_cancel₀ hw_α]
  have hα'u : α' u = 0 := by
    have : α' w = 0 := hw_α'
    simp [u, this]
  have hα'u' : α' u' = 1 := by simp [u', inv_mul_cancel₀ hw'_α']
  let β := AlternatingMap.curryLeft τ u
  have hτ_eq : τ = wedgeOne α β := by
    have h1 : AlternatingMap.curryLeft (wedgeOne α τ) u = 0 := by rw [hα]; rfl
    rw [curryLeft_wedgeOne, hαu, one_smul] at h1
    exact sub_eq_zero.mp h1
  have hα'β : wedgeOne α' β = 0 := by
    have h1 : AlternatingMap.curryLeft (wedgeOne α' τ) u = 0 := by rw [hα']; rfl
    rw [curryLeft_wedgeOne, hα'u, zero_smul, zero_sub, neg_eq_zero] at h1
    exact h1
  let γ := AlternatingMap.curryLeft β u'
  have hβ_eq : β = wedgeOne α' γ := by
    have h1 : AlternatingMap.curryLeft (wedgeOne α' β) u' = 0 := by rw [hα'β]; rfl
    rw [curryLeft_wedgeOne, hα'u', one_smul] at h1
    exact sub_eq_zero.mp h1
  refine ⟨hτ, Fin.cons (α := fun _ => D →ₗ[k] k) α
    (Fin.cons (α := fun _ => D →ₗ[k] k) α' (fun _ : Fin 1 => oneFormToLinear γ)), ?_⟩
  conv_lhs =>
    rw [hτ_eq, hβ_eq, oneForm_eq_wedgeLinearForms γ, wedgeOne_wedgeLinearForms,
      wedgeOne_wedgeLinearForms]

/-- Testing vanishing of an `m`-form `ω` on `Fin (m + 1) → k` against coordinate wedges at the
standard basis `Pi.basisFun k (Fin (m + 1))`. -/
private theorem eq_zero_iff_wedgeOne_stdBasis_eq_zero {k : Type*} [Field k] {m : ℕ}
    (ω : (Fin (m + 1) → k) [⋀^Fin m]→ₗ[k] k) :
    ω = 0 ↔ ∀ ξ : (Fin (m + 1) → k) →ₗ[k] k,
      wedgeOne ξ ω (Pi.basisFun k (Fin (m + 1))) = 0 := by
  let e : Fin (m + 1) → (Fin (m + 1) → k) := Pi.basisFun k (Fin (m + 1))
  constructor
  · rintro rfl ξ; rw [wedgeOne_zero_right]; rfl
  · intro hall
    have hbasis : ∀ j : Fin (m + 1), ω (j.removeNth e) = 0 := by
      intro j
      have hj := hall (LinearMap.proj (R := k) (φ := fun _ : Fin (m + 1) => k) j)
      rw [wedgeOne_apply] at hj
      rw [Finset.sum_eq_single j] at hj
      · have hej : LinearMap.proj (R := k) (φ := fun _ : Fin (m + 1) => k) j (e j) = 1 := by
          simp [e, Pi.basisFun_apply]
        have hsign : (-1 : k) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        rw [hej, mul_one] at hj
        exact (mul_eq_zero.mp hj).resolve_left hsign
      · intro i _ hij
        have hei : LinearMap.proj (R := k) (φ := fun _ : Fin (m + 1) => k) j (e i) = 0 := by
          change e i j = 0
          simp [e, Pi.basisFun_apply, Pi.single_eq_of_ne hij.symm]
        rw [hei, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    apply alternating_ext_stdBasis
    intro f
    have hef_eq : (fun r => Pi.single (f r) (1 : k)) = e ∘ f := by
      ext r a; simp [e, Pi.basisFun_apply]
    rw [hef_eq, zero_apply]
    by_cases hinj : Function.Injective f
    · have hcard : (Finset.univ.image f).card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hcompl : (Finset.univ.image f)ᶜ.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hadd := Finset.card_add_card_compl (Finset.univ.image f)
        rw [hemp, Finset.card_empty, add_zero, hcard, Fintype.card_fin] at hadd
        omega
      obtain ⟨j, hjc⟩ := hcompl
      have hj_miss : ∀ r : Fin m, f r ≠ j := by
        intro r hr
        exact Finset.mem_compl.mp hjc (hr ▸ Finset.mem_image_of_mem f (Finset.mem_univ r))
      choose g hg using fun r : Fin m => Fin.exists_succAbove_eq (hj_miss r)
      have hg_inj : Function.Injective g := fun r₁ r₂ h12 =>
        hinj (by rw [← hg r₁, ← hg r₂, h12])
      let σ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      have hef : e ∘ f = (j.removeNth e) ∘ σ := by
        ext r a
        change e (f r) a = e (j.succAbove (g r)) a
        rw [hg r]
      rw [hef, ω.map_perm, hbasis j, smul_zero]
    · simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨r₁, r₂, h12, hne⟩ := hinj
      exact ω.map_eq_zero_of_eq (e ∘ f) (by simp [h12]) hne

/-- For nonzero `α : D →ₗ[k] k` and any 2-form `β`, `α ∧ β = 0` iff `β|_{ker α} = 0`. -/
private theorem wedgeOne_eq_zero_iff_restrict_ker {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D]
    {α : D →ₗ[k] k} (hα : α ≠ 0) (β : D [⋀^Fin 2]→ₗ[k] k) :
    wedgeOne α β = 0 ↔ β.compLinearMap (LinearMap.ker α).subtype = 0 := by
  have hex_w : ∃ w : D, α w ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (LinearMap.ext hall)
  obtain ⟨w, hw⟩ := hex_w
  let u : D := (α w)⁻¹ • w
  have hαu : α u = 1 := by simp [u, inv_mul_cancel₀ hw]
  constructor
  · intro h0
    ext x
    have hcur : AlternatingMap.curryLeft (wedgeOne α β) u = 0 := by rw [h0]; rfl
    rw [curryLeft_wedgeOne, hαu, one_smul] at hcur
    have hβ : β = wedgeOne α (AlternatingMap.curryLeft β u) := sub_eq_zero.mp hcur
    change β (fun i => (x i).1) = 0
    rw [hβ, wedgeOne_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hker : α (x i).1 = 0 := (x i).2
    rw [hker, mul_zero, zero_mul]
  · intro hrest
    let β' : D [⋀^Fin 2]→ₗ[k] k := β - wedgeOne α (AlternatingMap.curryLeft β u)
    have hw_eq : wedgeOne α β = wedgeOne α β' := by
      rw [wedgeOne_sub_right, wedgeOne_self, sub_zero]
    have hu_ker : u ∈ contractionKer β' := by
      rw [mem_contractionKer_iff_curryLeft]
      have hcu : AlternatingMap.curryLeft (AlternatingMap.curryLeft β u) u = 0 := by
        ext z
        change β (Matrix.vecCons u (Matrix.vecCons u z)) = 0
        exact β.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
      ext z
      change (AlternatingMap.curryLeft β u - AlternatingMap.curryLeft (wedgeOne α (AlternatingMap.curryLeft β u)) u) z = 0
      rw [curryLeft_wedgeOne, hαu, one_smul, hcu, wedgeOne_zero_right, sub_zero, sub_self]
      rfl
    let p : D →ₗ[k] LinearMap.ker α :=
      LinearMap.codRestrict (LinearMap.ker α) (LinearMap.id - α.smulRight u)
        (fun x => by simp [LinearMap.mem_ker, hαu])
    have hβ'_zero : β' = 0 := by
      ext v
      have heq : β' v = β' (fun i => (p (v i)).1) := by
        apply apply_eq_of_sub_mem_contractionKer β' v (fun i => (p (v i)).1)
        intro i
        have hdiff : v i - (p (v i)).1 = α (v i) • u := by
          change v i - (v i - α (v i) • u) = α (v i) • u; abel
        rw [hdiff]
        exact (contractionKer β').smul_mem (α (v i)) hu_ker
      rw [heq]
      change β (fun i => (p (v i)).1) -
        wedgeOne α (AlternatingMap.curryLeft β u) (fun i => (p (v i)).1) = 0
      have h1 : β (fun i => (p (v i)).1) = 0 :=
        congrFun (congrArg DFunLike.coe hrest) (fun i => p (v i))
      have h2 : wedgeOne α (AlternatingMap.curryLeft β u) (fun i => (p (v i)).1) = 0 := by
        rw [wedgeOne_apply]
        apply Finset.sum_eq_zero
        intro i _
        have hker : α (p (v i)).1 = 0 := (p (v i)).2
        rw [hker, mul_zero, zero_mul]
      rw [h1, h2, sub_zero]
    rw [hw_eq, hβ'_zero, wedgeOne_zero_right]

private theorem isVolumeForm_wedgeOne_of_restrict_ker {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D]
    {α : D →ₗ[k] k} (hα : α ≠ 0) (β : D [⋀^Fin 2]→ₗ[k] k)
    (hvol : IsVolumeForm (β.compLinearMap (LinearMap.ker α).subtype)) :
    IsVolumeForm (wedgeOne α β) := by
  rcases hvol with ⟨hrest_ne, φ, hφ⟩
  have hne : wedgeOne α β ≠ 0 := mt (wedgeOne_eq_zero_iff_restrict_ker hα β).mp hrest_ne
  have hex_w : ∃ w : D, α w ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (LinearMap.ext hall)
  obtain ⟨w, hw⟩ := hex_w
  let u : D := (α w)⁻¹ • w
  have hαu : α u = 1 := by simp [u, inv_mul_cancel₀ hw]
  let p : D →ₗ[k] LinearMap.ker α :=
    LinearMap.codRestrict (LinearMap.ker α) (LinearMap.id - α.smulRight u)
      (fun x => by simp [LinearMap.mem_ker, hαu])
  have hp_id : ∀ x : LinearMap.ker α, p x.1 = x := fun x => by
    ext; change x.1 - α x.1 • u = x.1; rw [x.2, zero_smul, sub_zero]
  let φ' : Fin 2 → (D →ₗ[k] k) := fun i => (φ i).comp p
  have heq : wedgeOne α β = wedgeOne α (wedgeLinearForms φ') := by
    rw [← sub_eq_zero, ← wedgeOne_sub_right α β (wedgeLinearForms φ'),
      wedgeOne_eq_zero_iff_restrict_ker hα]
    ext x
    change β (fun i => (x i).1) - (wedgeLinearForms φ') (fun i => (x i).1) = 0
    have h1 : β (fun i => (x i).1) = (β.compLinearMap (LinearMap.ker α).subtype) x := rfl
    have h2 : (wedgeLinearForms φ') (fun i => (x i).1) = wedgeLinearForms φ x := by
      change Matrix.det (Matrix.of fun r c => φ c (p (x r).1)) =
        Matrix.det (Matrix.of fun r c => φ c (x r))
      simp [hp_id]
    rw [h1, hφ, h2, sub_self]
  refine ⟨hne, Fin.cons (α := fun _ => D →ₗ[k] k) α φ', ?_⟩
  rw [heq, wedgeOne_wedgeLinearForms]

private theorem wedgeOne_self_oneForm {k : Type*} [Field k]
    {D : Type*} [AddCommGroup D] [Module k D] (α : D →ₗ[k] k) :
    wedgeOne α (wedgeLinearForms (fun _ : Fin 1 => α)) = 0 := by
  rw [wedgeOne_wedgeLinearForms]
  ext y
  change Matrix.det (Matrix.of fun r c : Fin 2 =>
    (Fin.cons (α := fun _ => D →ₗ[k] k) α (fun _ : Fin 1 => α) c) (y r)) = 0
  rw [Matrix.det_fin_two]
  simp [Fin.cons_zero, Fin.cons_one]

/-- Structure of a nonzero non-volume 3-form `τ` on `Fin 5 → k`: `τ = α ∧ β` with `α ≠ 0`,
`contractionKer (β|_{ker α}) = ⊥`, `β` in the single-contraction span of `τ`, and every
`α ∧ ξ` (`ξ ∈ Dual`) also in the single-contraction span of `τ`. -/
private theorem decompose_nonvolume_three_form_five {k : Type*} [Field k]
    {τ : (Fin 5 → k) [⋀^Fin 3]→ₗ[k] k} (hτ : τ ≠ 0) (hnotvol : ¬ IsVolumeForm τ) :
    ∃ (α : Module.Dual k (Fin 5 → k)) (β : (Fin 5 → k) [⋀^Fin 2]→ₗ[k] k),
      α ≠ 0 ∧
      τ = wedgeOne α β ∧
      contractionKer (β.compLinearMap (LinearMap.ker α).subtype) = ⊥ ∧
      (∃ u : Fin 5 → k, β = AlternatingMap.curryLeft τ u) ∧
      (∀ ξ : Module.Dual k (Fin 5 → k),
        ∃ v : Fin 5 → k,
          wedgeOne α (wedgeLinearForms (fun _ : Fin 1 => ξ)) = AlternatingMap.curryLeft τ v) := by
  let e : Fin 5 → (Fin 5 → k) := Pi.basisFun k (Fin 5)
  let B : Module.Dual k (Fin 5 → k) →ₗ[k] Module.Dual k (Fin 5 → k) →ₗ[k] k :=
    { toFun := fun ξ =>
        { toFun := fun η => wedgeOne ξ (wedgeOne η τ) e
          map_add' := fun η₁ η₂ => by rw [wedgeOne_add_left, wedgeOne_add_right]; rfl
          map_smul' := fun c η => by rw [wedgeOne_smul_left, wedgeOne_smul_right]; rfl }
      map_add' := fun ξ₁ ξ₂ => by
        apply LinearMap.ext; intro η
        change wedgeOne (ξ₁ + ξ₂) (wedgeOne η τ) e =
          wedgeOne ξ₁ (wedgeOne η τ) e + wedgeOne ξ₂ (wedgeOne η τ) e
        rw [wedgeOne_add_left]; rfl
      map_smul' := fun c ξ => by
        apply LinearMap.ext; intro η
        change wedgeOne (c • ξ) (wedgeOne η τ) e = c * wedgeOne ξ (wedgeOne η τ) e
        rw [wedgeOne_smul_left]; rfl }
  let Ω : Module.Dual k (Fin 5 → k) [⋀^Fin 2]→ₗ[k] k :=
    mkAlt2 B (fun ξ => by change wedgeOne ξ (wedgeOne ξ τ) e = 0; rw [wedgeOne_self]; rfl)
  have hdual_dim : Module.finrank k (Module.Dual k (Fin 5 → k)) = 5 := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  have hev := even_finrank_quotient_contractionKer_two 5 hdual_dim Ω
  have hq_sum := Submodule.finrank_quotient_add_finrank (contractionKer Ω)
  have hker_pos : 1 ≤ Module.finrank k (contractionKer Ω) := by
    rcases hev with ⟨m, hm⟩; omega
  have hker_ne : contractionKer Ω ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨α, hα_ker, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hατ : wedgeOne α τ = 0 := by
    rw [eq_zero_iff_wedgeOne_stdBasis_eq_zero]
    intro η
    rw [wedgeOne_anticomm, neg_apply, neg_eq_zero]
    rw [mem_contractionKer_iff_curryLeft] at hα_ker
    exact congrFun (congrArg DFunLike.coe hα_ker) (fun _ : Fin 1 => η)
  have hex_w : ∃ w : Fin 5 → k, α w ≠ 0 := by
    by_contra hall; push Not at hall; exact hα_ne (LinearMap.ext hall)
  obtain ⟨w, hw⟩ := hex_w
  let u : Fin 5 → k := (α w)⁻¹ • w
  have hαu : α u = 1 := by simp [u, inv_mul_cancel₀ hw]
  let β := AlternatingMap.curryLeft τ u
  have hτ_eq : τ = wedgeOne α β := by
    have h1 : AlternatingMap.curryLeft (wedgeOne α τ) u = 0 := by rw [hατ]; rfl
    rw [curryLeft_wedgeOne, hαu, one_smul] at h1
    exact sub_eq_zero.mp h1
  let K_α := LinearMap.ker α
  have hK_dim : Module.finrank k K_α = 4 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker α
    have hsurj : Function.Surjective α := fun c => ⟨c • u, by simp [hαu]⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self k,
      Module.finrank_fin_fun] at hrk
    change 1 + Module.finrank k K_α = 5 at hrk
    omega
  let β_K := β.compLinearMap K_α.subtype
  have hβ_K_ne : β_K ≠ 0 :=
    fun h0 => hτ (by rw [hτ_eq]; exact (wedgeOne_eq_zero_iff_restrict_ker hα_ne β).mpr h0)
  have hβ_K_notvol : ¬ IsVolumeForm β_K :=
    fun hv => hnotvol (by rw [hτ_eq]; exact isVolumeForm_wedgeOne_of_restrict_ker hα_ne β hv)
  have hker_β_K : contractionKer β_K = ⊥ := by
    have hev_K := even_finrank_quotient_contractionKer_two 4 hK_dim β_K
    have hle_K : Module.finrank k (K_α ⧸ contractionKer β_K) ≤ 4 := by
      rw [← hK_dim]; exact Submodule.finrank_quotient_le _
    have hpos_K : 1 ≤ Module.finrank k (K_α ⧸ contractionKer β_K) := by
      have hex_z : ∃ z : Fin 2 → K_α, β_K z ≠ 0 := by
        by_contra hall; push Not at hall; exact hβ_K_ne (AlternatingMap.ext hall)
      obtain ⟨z, hz⟩ := hex_z
      have hnot : (contractionKer β_K).mkQ (z 0) ≠ 0 := by
        intro h0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
        exact hz (apply_eq_zero_of_mem_contractionKer β_K z 0 h0)
      have : Nontrivial (K_α ⧸ contractionKer β_K) := ⟨⟨0, _, hnot.symm⟩⟩
      exact Module.finrank_pos
    have hne2 : Module.finrank k (K_α ⧸ contractionKer β_K) ≠ 2 :=
      fun h2 => hβ_K_notvol ((isVolumeForm_iff_finrank_effective_eq (by decide) β_K hβ_K_ne).mpr h2)
    have h4 : Module.finrank k (K_α ⧸ contractionKer β_K) = 4 := by
      rcases hev_K with ⟨m, hm⟩; omega
    have hq_K := Submodule.finrank_quotient_add_finrank (contractionKer β_K)
    have hzero : Module.finrank k (contractionKer β_K) = 0 := by omega
    by_contra hne_bot
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have : Nontrivial (contractionKer β_K) := ⟨⟨0, ⟨z, hz_mem⟩, Subtype.coe_ne_coe.mp hz_ne.symm⟩⟩
    have hpos := Module.finrank_pos (R := k) (M := contractionKer β_K)
    omega
  refine ⟨α, β, hα_ne, hτ_eq, hker_β_K, ⟨u, rfl⟩, ?_⟩
  intro ξ
  let toDualK : K_α →ₗ[k] Module.Dual k K_α := oneFormToLinearLM.comp β_K.curryLeft
  have hinj_K : Function.Injective toDualK := by
    intro z₁ z₂ h12
    rw [← sub_eq_zero]
    have hz : toDualK (z₁ - z₂) = 0 := by rw [map_sub, h12, sub_self]
    have hmem : z₁ - z₂ ∈ contractionKer β_K := by
      rw [mem_contractionKer_iff_curryLeft]
      ext y
      have hy : y = fun _ : Fin 1 => y 0 := by ext i; rw [Subsingleton.elim i 0]
      rw [hy]
      exact LinearMap.congr_fun hz (y 0)
    rwa [hker_β_K, Submodule.mem_bot] at hmem
  have hsurj_K : Function.Surjective toDualK :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hinj_K
  obtain ⟨z, hz⟩ := hsurj_K (- (ξ.comp K_α.subtype))
  refine ⟨z.1, ?_⟩
  have hcz : AlternatingMap.curryLeft τ z.1 = - wedgeOne α (AlternatingMap.curryLeft β z.1) := by
    have hzα : α z.1 = 0 := z.2
    rw [hτ_eq, curryLeft_wedgeOne, hzα, zero_smul, zero_sub]
  rw [hcz]
  symm
  rw [neg_eq_iff_add_eq_zero, ← wedgeOne_add_right]
  let η : (Fin 5 → k) →ₗ[k] k := oneFormToLinear (AlternatingMap.curryLeft β z.1) + ξ
  have hη_ker : ∀ y : K_α, η y.1 = 0 := fun y => by
    have h1 := LinearMap.congr_fun hz y
    change oneFormToLinear (AlternatingMap.curryLeft β_K z) y = - ξ y.1 at h1
    change oneFormToLinear (AlternatingMap.curryLeft β z.1) y.1 + ξ y.1 = 0
    have heq_b : oneFormToLinear (AlternatingMap.curryLeft β z.1) y.1 =
        oneFormToLinear (AlternatingMap.curryLeft β_K z) y := by
      change β (Matrix.vecCons z.1 (fun _ : Fin 1 => y.1)) =
        β (K_α.subtype ∘ Matrix.vecCons z (fun _ : Fin 1 => y))
      congr 1; ext i; fin_cases i <;> rfl
    rw [heq_b, h1, neg_add_cancel]
  have hη_prop : η = (η u) • α := by
    apply LinearMap.ext; intro x
    have hx_ker : x - (α x) • u ∈ K_α := by
      change α (x - (α x) • u) = 0; simp [hαu]
    have h0 := hη_ker ⟨x - (α x) • u, hx_ker⟩
    rw [map_sub, map_smul, smul_eq_mul] at h0
    change η x = η u * α x
    rw [sub_eq_zero.mp h0, mul_comm]
  have h1form : AlternatingMap.curryLeft β z.1 + wedgeLinearForms (fun _ : Fin 1 => ξ) =
      wedgeLinearForms (fun _ : Fin 1 => η) := by
    ext y
    change (AlternatingMap.curryLeft β z.1) y + Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ (y 0)) =
      Matrix.det (Matrix.of fun _ _ : Fin 1 => η (y 0))
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    have hy : y = fun _ : Fin 1 => y 0 := by ext i; rw [Subsingleton.elim i 0]
    conv_lhs => rw [hy]
    rfl
  rw [h1form, hη_prop]
  have hsmul : wedgeLinearForms (fun _ : Fin 1 => (η u) • α) =
      (η u) • wedgeLinearForms (fun _ : Fin 1 => α) := by
    ext y
    change Matrix.det (Matrix.of fun _ _ : Fin 1 => (η u * α (y 0))) =
      η u * Matrix.det (Matrix.of fun _ _ : Fin 1 => α (y 0))
    rw [Matrix.det_fin_one, Matrix.det_fin_one]; rfl
  rw [hsmul, wedgeOne_smul_right, wedgeOne_self_oneForm, smul_zero]

/-- **Case `s = 3`**. -/
private theorem case_s_eq_three {k : Type*} [Field k] [IsAlgClosed k]
    {n : ℕ} (T : Submodule k ((Fin n → k) [⋀^Fin 3]→ₗ[k] k))
    (hker0 : commonContractionKer T = ⊥)
    (hT : Module.finrank k T = 2)
    (hsmall : Module.finrank k (FormAlgebra T) < 2 ^ (3 + 1)) :
    ∃ τ ∈ T, IsVolumeForm τ := by
  classical
  by_contra hnovol
  have hnovol' : ∀ η ∈ T, ¬ IsVolumeForm η := fun η hη h => hnovol ⟨η, hη, h⟩
  have hT_ne : T ≠ ⊥ := by intro h; rw [h, finrank_bot] at hT; omega
  obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hli, _⟩ := exists_basis_pair T hT
  have hτ₀_ne : τ₀ ≠ 0 := fun h0 => one_ne_zero (hli 1 0 (by simp [h0])).1
  have hτ₁_ne : τ₁ ≠ 0 := fun h0 => one_ne_zero (hli 0 1 (by simp [h0])).2
  have hker_τ₀ : contractionKer τ₀ = ⊥ :=
    contractionKer_eq_bot_of_no_volume (by decide) T hker0 hsmall hnovol' hτ₀ hτ₀_ne
  let mkContract (τ : (Fin n → k) [⋀^Fin 3]→ₗ[k] k) (hτT : τ ∈ T) :
      (Fin n → k) →ₗ[k] ↥(singleContractionSpan T) :=
    { toFun := fun v => ⟨τ.curryLeft v, Submodule.subset_span ⟨τ, hτT, v, rfl⟩⟩
      map_add' := fun u v => Subtype.ext (τ.curryLeft.map_add u v)
      map_smul' := fun c u => Subtype.ext (τ.curryLeft.map_smul c u) }
  have hn_le_S2 : n ≤ Module.finrank k (singleContractionSpan T) := by
    have hinj : Function.Injective (mkContract τ₀ hτ₀) := by
      intro u v huv
      rw [← sub_eq_zero]
      have hval : τ₀.curryLeft u = τ₀.curryLeft v := congrArg Subtype.val huv
      have h0 : τ₀.curryLeft (u - v) = 0 := by rw [map_sub, hval, sub_self]
      have hmem : u - v ∈ contractionKer τ₀ := (mem_contractionKer_iff_curryLeft τ₀ _).mpr h0
      rwa [hker_τ₀, Submodule.mem_bot] at hmem
    calc n = Module.finrank k (Fin n → k) := (Module.finrank_fin_fun k).symm
      _ ≤ Module.finrank k (singleContractionSpan T) :=
        LinearMap.finrank_le_finrank_of_injective hinj
  have hS2_le_N2 := finrank_singleContractionSpan_le_gradedPiece_two T
  have h0 := one_le_finrank_gradedPiece_zero T hT_ne
  have h1 := finrank_le_finrank_gradedPiece_one T hker0
  rw [Module.finrank_fin_fun] at h1
  have h3 := finrank_T_le_finrank_gradedPiece_top T
  rw [hT] at h3
  have hsum4 := finrank_graded_four_le T
  have hn_le_6 : n ≤ 6 := by norm_num at hsmall; omega
  have hn_ge_4 : 4 ≤ n := by
    by_contra hlt
    by_cases hn3 : n = 3
    · subst hn3
      have hq : Module.finrank k ((Fin 3 → k) ⧸ contractionKer τ₀) = 3 := by
        have h := Submodule.finrank_quotient_add_finrank (contractionKer τ₀)
        have hbot_dim : Module.finrank k (contractionKer τ₀) = 0 := by
          rw [hker_τ₀]; exact finrank_bot k _
        rw [hbot_dim, add_zero, Module.finrank_fin_fun] at h
        exact h
      exact hnovol' τ₀ hτ₀ ((isVolumeForm_iff_finrank_effective_eq (by decide) τ₀ hτ₀_ne).mpr hq)
    · have hn_le_2 : n ≤ 2 := by omega
      apply hτ₀_ne
      ext v
      have hdep : ¬ LinearIndependent k v := by
        intro hli_v
        have := hli_v.fintype_card_le_finrank
        rw [Fintype.card_fin, Module.finrank_fin_fun] at this
        omega
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨g, hg0, i, hgi⟩ := hdep
      have hvi : v i = ∑ j ∈ Finset.univ.erase i, (- ((g i)⁻¹ * g j)) • v j := by
        have hsum : g i • v i + ∑ j ∈ Finset.univ.erase i, g j • v j = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun j => g j • v j) (Finset.mem_univ i)]
          exact hg0
        have h1 : g i • v i = - ∑ j ∈ Finset.univ.erase i, g j • v j :=
          eq_neg_of_add_eq_zero_left hsum
        have h2 := congrArg ((g i)⁻¹ • ·) h1
        rw [inv_smul_smul₀ hgi, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← neg_smul]
      have hupd : v = Function.update v i
          (∑ j ∈ Finset.univ.erase i, (- ((g i)⁻¹ * g j)) • v j) := by
        ext r a
        by_cases hr : r = i
        · subst hr; rw [Function.update_self, ← hvi]
        · simp [Function.update_of_ne hr]
      rw [hupd, τ₀.map_update_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rw [τ₀.map_update_smul,
        τ₀.map_eq_zero_of_eq _ (i := i) (j := j)
          (by rw [Function.update_self, Function.update_of_ne hji]) hji.symm,
        smul_zero]
  have hn_cases : n = 4 ∨ n = 6 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · -- Subcase n = 4
    let L : Module.Dual k (Fin 4 → k) →ₗ[k] k :=
      { toFun := fun ξ => wedgeOne ξ τ₀ (Pi.basisFun k (Fin 4))
        map_add' := fun ξ₁ ξ₂ => by rw [wedgeOne_add_left]; rfl
        map_smul' := fun c ξ => by rw [wedgeOne_smul_left]; rfl }
    have hker_dim : 2 ≤ Module.finrank k (LinearMap.ker L) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker L
      have hr_le : Module.finrank k (LinearMap.range L) ≤ 1 := by
        calc Module.finrank k (LinearMap.range L) ≤ Module.finrank k k := Submodule.finrank_le _
          _ = 1 := Module.finrank_self k
      have hdual : Module.finrank k (Module.Dual k (Fin 4 → k)) = 4 := by
        rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
      omega
    have hker_L_ne : LinearMap.ker L ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hker_dim; omega
    obtain ⟨u₀_val, hu₀_mem, hu₀_val_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_L_ne
    let u₀ : LinearMap.ker L := ⟨u₀_val, hu₀_mem⟩
    have hu₀_ne : u₀ ≠ 0 := Subtype.coe_ne_coe.mp hu₀_val_ne
    have hnot_top : Submodule.span k ({u₀} : Set (LinearMap.ker L)) ≠ ⊤ := by
      intro htop
      have hle := finrank_span_le_card (R := k) ({u₀} : Set (LinearMap.ker L))
      rw [htop, finrank_top] at hle
      simp at hle
      omega
    obtain ⟨u₁, hu₁_not⟩ : ∃ u₁ : LinearMap.ker L,
        u₁ ∉ Submodule.span k ({u₀} : Set (LinearMap.ker L)) := by
      by_contra hall; push Not at hall
      exact hnot_top (eq_top_iff.mpr fun x _ => hall x)
    have hli_α : ∀ a b : k, a • u₀.1 + b • u₁.1 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hsub : a • u₀ + b • u₁ = 0 := Subtype.ext hab
      by_cases hb : b = 0
      · subst hb
        rw [zero_smul, add_zero] at hsub
        exact ⟨(smul_eq_zero.mp hsub).resolve_right hu₀_ne, rfl⟩
      · exfalso; apply hu₁_not
        rw [Submodule.mem_span_singleton]
        refine ⟨- (b⁻¹ * a), ?_⟩
        apply Subtype.ext
        have h1 : b • u₁.1 = - (a • u₀.1) := by
          rw [add_comm] at hab; exact eq_neg_of_add_eq_zero_left hab
        have h2 := congrArg (b⁻¹ • ·) h1
        rw [inv_smul_smul₀ hb] at h2
        change (- (b⁻¹ * a)) • u₀.1 = u₁.1
        rw [h2]
        apply LinearMap.ext; intro x; simp [smul_eq_mul]; ring
    have h4form_zero : ∀ ξ : LinearMap.ker L, wedgeOne ξ.1 τ₀ = 0 := by
      intro ξ
      have hev : (wedgeOne ξ.1 τ₀) (Pi.basisFun k (Fin 4)) = 0 := ξ.2
      rw [(wedgeOne ξ.1 τ₀).eq_smul_basis_det (Pi.basisFun k (Fin 4)), hev, zero_smul]
    exact hnovol' τ₀ hτ₀ (isVolumeForm_three_of_two_wedgeOne_eq_zero hτ₀_ne hli_α
      (h4form_zero u₀) (h4form_zero u₁))
  · -- Subcase n = 6
    have : Module.Finite k (ExteriorAlgebra k (Fin 6 → k)) :=
      Module.Finite.of_basis (Pi.basisFun k (Fin 6)).ExteriorAlgebra
    have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
    have hN2_le_6 : Module.finrank k (gradedPiece T 2) ≤ 6 := by
      norm_num at hsmall; omega
    have hU6 : 1 ≤ Module.finrank k (Fin 6 → k) := by rw [Module.finrank_fin_fun]; decide
    have hWU6 : Module.finrank k (Module.Dual k (gradedPiece T 2)) ≤
        Module.finrank k (Fin 6 → k) := by
      rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]; exact hN2_le_6
    obtain ⟨a, b, hab_ne, v, hv_ne, hv0_dual⟩ :=
      exists_pencil_noninjective
        ((embedSingleContraction T).comp (mkContract τ₀ hτ₀))
        ((embedSingleContraction T).comp (mkContract τ₁ hτ₁)) hU6 hWU6
    have hv0 : (a • mkContract τ₀ hτ₀ + b • mkContract τ₁ hτ₁) v = 0 := by
      apply embedSingleContraction_injective T
      rw [map_zero]
      simpa [LinearMap.add_apply, LinearMap.smul_apply] using hv0_dual
    let τ := a • τ₀ + b • τ₁
    have hτT : τ ∈ T := T.add_mem (T.smul_mem a hτ₀) (T.smul_mem b hτ₁)
    have hτ_ne : τ ≠ 0 := by
      intro h0
      have ⟨ha, hb⟩ := hli a b h0
      rcases hab_ne with h | h <;> exact h (by assumption)
    have hv_ker : v ∈ contractionKer τ := by
      rw [mem_contractionKer_iff_curryLeft]
      have hval := congrArg Subtype.val hv0
      ext w
      have hw := congrFun (congrArg DFunLike.coe hval) w
      simpa [mkContract, τ] using hw
    have hbot := contractionKer_eq_bot_of_no_volume (by decide) T hker0 hsmall hnovol' hτT hτ_ne
    rw [hbot, Submodule.mem_bot] at hv_ker
    exact hv_ne hv_ker
  · -- Subcase n = 5
    obtain ⟨α₀, β₀, hα₀_ne, hτ₀_eq, hker_β₀, ⟨u_β₀, hβ₀_cur⟩, hspan_α₀⟩ :=
      decompose_nonvolume_three_form_five hτ₀_ne (hnovol' τ₀ hτ₀)
    obtain ⟨α₁, β₁, hα₁_ne, hτ₁_eq, _, _, hspan_α₁⟩ :=
      decompose_nonvolume_three_form_five hτ₁_ne (hnovol' τ₁ hτ₁)
    by_cases hli_α : ∀ a b : k, a • α₀ + b • α₁ = 0 → a = 0 ∧ b = 0
    · -- Subcase 4a: α₀, α₁ linearly independent → finrank S_2 ≥ 8
      let wMap (α : Module.Dual k (Fin 5 → k)) :
          Module.Dual k (Fin 5 → k) →ₗ[k] ((Fin 5 → k) [⋀^Fin 2]→ₗ[k] k) :=
        { toFun := fun ξ => wedgeOne α (wedgeLinearForms (fun _ : Fin 1 => ξ))
          map_add' := fun ξ₁ ξ₂ => by
            have h : wedgeLinearForms (fun _ : Fin 1 => ξ₁ + ξ₂) =
                wedgeLinearForms (fun _ : Fin 1 => ξ₁) +
                wedgeLinearForms (fun _ : Fin 1 => ξ₂) := by
              ext y
              change Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ₁ (y 0) + ξ₂ (y 0)) =
                Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ₁ (y 0)) +
                Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ₂ (y 0))
              rw [Matrix.det_fin_one, Matrix.det_fin_one, Matrix.det_fin_one]; rfl
            rw [h, wedgeOne_add_right]
          map_smul' := fun c ξ => by
            have h : wedgeLinearForms (fun _ : Fin 1 => c • ξ) =
                c • wedgeLinearForms (fun _ : Fin 1 => ξ) := by
              ext y
              change Matrix.det (Matrix.of fun _ _ : Fin 1 => c * ξ (y 0)) =
                c * Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ (y 0))
              rw [Matrix.det_fin_one, Matrix.det_fin_one]; rfl
            rw [h, wedgeOne_smul_right]; rfl }
      let W₀ := LinearMap.range (wMap α₀)
      let W₁ := LinearMap.range (wMap α₁)
      have hdim_range : ∀ (α : Module.Dual k (Fin 5 → k)), α ≠ 0 →
          Module.finrank k (LinearMap.range (wMap α)) = 4 := by
        intro α hα
        have hex_z : ∃ z : Fin 5 → k, α z ≠ 0 := by
          by_contra hall; push Not at hall; exact hα (LinearMap.ext hall)
        obtain ⟨z, hz⟩ := hex_z
        let u : Fin 5 → k := (α z)⁻¹ • z
        have hαu : α u = 1 := by simp [u, inv_mul_cancel₀ hz]
        have hker_eq : LinearMap.ker (wMap α) = Submodule.span k {α} := by
          apply le_antisymm
          · intro ξ hξ
            have hξ0 : wMap α ξ = 0 := hξ
            have hcur : AlternatingMap.curryLeft (wMap α ξ) u = 0 := by rw [hξ0]; rfl
            change AlternatingMap.curryLeft
              (wedgeOne α (wedgeLinearForms (fun _ : Fin 1 => ξ))) u = 0 at hcur
            rw [curryLeft_wedgeOne, hαu, one_smul] at hcur
            have heq := sub_eq_zero.mp hcur
            rw [Submodule.mem_span_singleton]
            refine ⟨ξ u, ?_⟩
            apply LinearMap.ext; intro x
            have hx := congrFun (congrArg DFunLike.coe heq) (fun _ : Fin 1 => x)
            change Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ x) =
              wedgeOne α (AlternatingMap.curryLeft (wedgeLinearForms (fun _ : Fin 1 => ξ)) u)
                (fun _ : Fin 1 => x) at hx
            rw [Matrix.det_fin_one, wedgeOne_apply, Fin.sum_univ_one] at hx
            have hc0 : (AlternatingMap.curryLeft (wedgeLinearForms (fun _ : Fin 1 => ξ)) u)
                (Fin.removeNth 0 (fun _ : Fin 1 => x)) = ξ u := by
              change Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ u) = ξ u
              rw [Matrix.det_fin_one]; rfl
            rw [hc0] at hx
            change ξ u * α x = ξ x
            have hx' : ξ x = (-1 : k) ^ (0 : ℕ) * α x * ξ u := hx
            rw [hx']; ring
          · rw [Submodule.span_le, Set.singleton_subset_iff]
            exact wedgeOne_self_oneForm α
        have hrk := LinearMap.finrank_range_add_finrank_ker (wMap α)
        rw [hker_eq, finrank_span_singleton hα, Subspace.dual_finrank_eq,
          Module.finrank_fin_fun] at hrk
        omega
      have hW₀_dim : Module.finrank k W₀ = 4 := hdim_range α₀ hα₀_ne
      have hW₁_dim : Module.finrank k W₁ = 4 := hdim_range α₁ hα₁_ne
      have hinf_le : W₀ ⊓ W₁ ≤ Submodule.span k {wMap α₀ α₁} := by
        rintro ω ⟨⟨ξ₀, hξ₀⟩, ⟨ξ₁, hξ₁⟩⟩
        have hnot1 : ¬ LinearMap.ker α₀ ≤ LinearMap.ker α₁ := by
          intro hle
          obtain ⟨z, hz⟩ : ∃ z, α₀ z ≠ 0 := by
            by_contra hall; push Not at hall; exact hα₀_ne (LinearMap.ext hall)
          let c := α₁ z * (α₀ z)⁻¹
          have hd : (-c) • α₀ + (1 : k) • α₁ = 0 := by
            apply LinearMap.ext; intro x
            have hxk : x - (α₀ x * (α₀ z)⁻¹) • z ∈ LinearMap.ker α₀ := by
              rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc,
                inv_mul_cancel₀ hz, mul_one, sub_self]
            have h0 : α₁ (x - (α₀ x * (α₀ z)⁻¹) • z) = 0 := hle hxk
            rw [map_sub, map_smul, smul_eq_mul] at h0
            change (-c) * α₀ x + 1 * α₁ x = 0
            rw [sub_eq_zero.mp h0]; dsimp [c]; ring
          exact one_ne_zero (hli_α (-c) 1 hd).2
        have hnot2 : ¬ LinearMap.ker α₁ ≤ LinearMap.ker α₀ := by
          intro hle
          obtain ⟨z, hz⟩ : ∃ z, α₁ z ≠ 0 := by
            by_contra hall; push Not at hall; exact hα₁_ne (LinearMap.ext hall)
          let c := α₀ z * (α₁ z)⁻¹
          have hd : (1 : k) • α₀ + (-c) • α₁ = 0 := by
            apply LinearMap.ext; intro x
            have hxk : x - (α₁ x * (α₁ z)⁻¹) • z ∈ LinearMap.ker α₁ := by
              rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc,
                inv_mul_cancel₀ hz, mul_one, sub_self]
            have h0 : α₀ (x - (α₁ x * (α₁ z)⁻¹) • z) = 0 := hle hxk
            rw [map_sub, map_smul, smul_eq_mul] at h0
            change 1 * α₀ x + (-c) * α₁ x = 0
            rw [sub_eq_zero.mp h0]; dsimp [c]; ring
          exact one_ne_zero (hli_α 1 (-c) hd).1
        rw [not_le_iff_exists_mem_notMem] at hnot1 hnot2
        obtain ⟨z₁, hz₁_0, hz₁_1⟩ := hnot1
        obtain ⟨z₀, hz₀_1, hz₀_0⟩ := hnot2
        let u₀ := (α₀ z₀)⁻¹ • z₀
        let u₁ := (α₁ z₁)⁻¹ • z₁
        have h00 : α₀ u₀ = 1 := by simp [u₀, inv_mul_cancel₀ hz₀_0]
        have h10 : α₁ u₀ = 0 := by have : α₁ z₀ = 0 := hz₀_1; simp [u₀, this]
        have h01 : α₀ u₁ = 0 := by have : α₀ z₁ = 0 := hz₁_0; simp [u₁, this]
        have h11 : α₁ u₁ = 1 := by simp [u₁, inv_mul_cancel₀ hz₁_1]
        have hw_eval : ∀ (α ξ : Module.Dual k (Fin 5 → k)) (x y : Fin 5 → k),
            wMap α ξ ![x, y] = α x * ξ y - α y * ξ x := fun α ξ x y => by
          change wedgeOne α (wedgeLinearForms (fun _ : Fin 1 => ξ)) ![x, y] = _
          rw [wedgeOne_apply, Fin.sum_univ_two]
          have hrem0 : (wedgeLinearForms (fun _ : Fin 1 => ξ)) (Fin.removeNth 0 ![x, y]) = ξ y := by
            change Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ y) = ξ y
            rw [Matrix.det_fin_one]; rfl
          have hrem1 : (wedgeLinearForms (fun _ : Fin 1 => ξ)) (Fin.removeNth 1 ![x, y]) = ξ x := by
            change Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ x) = ξ x
            rw [Matrix.det_fin_one]; rfl
          rw [hrem0, hrem1]; simp; ring
        have hξ₀_eq : ξ₀ = (ξ₀ u₀) • α₀ + (ξ₀ u₁) • α₁ := by
          apply LinearMap.ext; intro x
          let y := x - (α₀ x) • u₀ - (α₁ x) • u₁
          have hα₀y : α₀ y = 0 := by simp [y, h00, h01]
          have hα₁y : α₁ y = 0 := by simp [y, h10, h11]
          have heq_y : wMap α₀ ξ₀ ![u₀, y] = wMap α₁ ξ₁ ![u₀, y] := by rw [hξ₀, hξ₁]
          rw [hw_eval, hw_eval, h00, hα₀y, h10, hα₁y] at heq_y
          have hξ₀y : ξ₀ y = 0 := by simpa using heq_y
          have hsub : ξ₀ y = ξ₀ x - α₀ x * ξ₀ u₀ - α₁ x * ξ₀ u₁ := by
            simp [y, smul_eq_mul]
          rw [hξ₀y] at hsub
          change ξ₀ x = ξ₀ u₀ * α₀ x + ξ₀ u₁ * α₁ x
          rw [← sub_eq_zero]
          convert hsub.symm using 1
          ring
        rw [← hξ₀, hξ₀_eq, (wMap α₀).map_add, (wMap α₀).map_smul, (wMap α₀).map_smul]
        have hself0 : wMap α₀ α₀ = 0 := wedgeOne_self_oneForm α₀
        rw [hself0, smul_zero, zero_add, Submodule.mem_span_singleton]
        exact ⟨ξ₀ u₁, rfl⟩
      have hinf_dim : Module.finrank k ↥(W₀ ⊓ W₁) ≤ 1 := by
        calc Module.finrank k ↥(W₀ ⊓ W₁)
            ≤ Module.finrank k ↥(Submodule.span k {wMap α₀ α₁}) := Submodule.finrank_mono hinf_le
          _ ≤ ({wMap α₀ α₁} : Set _).toFinset.card := finrank_span_le_card _
          _ = 1 := by simp
      have hsup_dim : 7 ≤ Module.finrank k ↥(W₀ ⊔ W₁) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W₀ W₁
        omega
      have hβ₀_not_mem : β₀ ∉ W₀ ⊔ W₁ := by
        rw [Submodule.mem_sup]
        rintro ⟨_, ⟨ξ₀, rfl⟩, _, ⟨ξ₁, rfl⟩, hβ₀_sum⟩
        let K₀ := LinearMap.ker α₀
        have hK₀_dim : Module.finrank k K₀ = 4 := by
          obtain ⟨z, hz⟩ : ∃ z, α₀ z ≠ 0 := by
            by_contra hall; push Not at hall; exact hα₀_ne (LinearMap.ext hall)
          have hsurj : Function.Surjective α₀ :=
            fun c => ⟨(c * (α₀ z)⁻¹) • z, by simp [mul_assoc, inv_mul_cancel₀ hz]⟩
          have hrk := LinearMap.finrank_range_add_finrank_ker α₀
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self k,
            Module.finrank_fin_fun] at hrk
          change 1 + Module.finrank k K₀ = 5 at hrk
          omega
        let pairK : K₀ →ₗ[k] (Fin 2 → k) :=
          LinearMap.pi ![α₁.comp K₀.subtype, ξ₁.comp K₀.subtype]
        have hker_pair_pos : 1 ≤ Module.finrank k (LinearMap.ker pairK) := by
          have hrk := LinearMap.finrank_range_add_finrank_ker pairK
          have hr_le : Module.finrank k (LinearMap.range pairK) ≤ 2 := by
            calc Module.finrank k (LinearMap.range pairK)
                ≤ Module.finrank k (Fin 2 → k) := Submodule.finrank_le _
              _ = 2 := Module.finrank_fin_fun k
          omega
        have hker_pair_ne : LinearMap.ker pairK ≠ ⊥ := by
          intro hb; rw [hb, finrank_bot] at hker_pair_pos; omega
        obtain ⟨z, hz_pair, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_pair_ne
        have hz_α₁ : α₁ z.1 = 0 := congrFun hz_pair 0
        have hz_ξ₁ : ξ₁ z.1 = 0 := congrFun hz_pair 1
        have hz_ker_β₀ : z ∈ contractionKer (β₀.compLinearMap K₀.subtype) := by
          rw [mem_contractionKer_iff_curryLeft]
          ext y
          change β₀ (fun i => (Matrix.vecCons z y i).1) = 0
          rw [← hβ₀_sum, add_apply]
          have h_w0 : (wMap α₀ ξ₀) (fun i => (Matrix.vecCons z y i).1) = 0 := by
            change wedgeOne α₀ _ _ = 0
            rw [wedgeOne_apply]
            apply Finset.sum_eq_zero; intro i _
            have hk : α₀ (Matrix.vecCons z y i).1 = 0 := (Matrix.vecCons z y i).2
            rw [hk, mul_zero, zero_mul]
          have h_w1 : (wMap α₁ ξ₁) (fun i => (Matrix.vecCons z y i).1) = 0 := by
            change wedgeOne α₁ (wedgeLinearForms (fun _ : Fin 1 => ξ₁)) _ = 0
            rw [wedgeOne_apply, Fin.sum_univ_two]
            have hr1 : (wedgeLinearForms (fun _ : Fin 1 => ξ₁))
                (Fin.removeNth 1 fun i => (Matrix.vecCons z y i).1) = ξ₁ z.1 := by
              change Matrix.det (Matrix.of fun _ _ : Fin 1 => ξ₁ z.1) = ξ₁ z.1
              rw [Matrix.det_fin_one]; rfl
            have ha0 : α₁ ((fun i => (Matrix.vecCons z y i).1) 0) = α₁ z.1 := rfl
            rw [ha0, hz_α₁, hr1, hz_ξ₁]; ring
          rw [h_w0, h_w1, add_zero]
        rw [hker_β₀, Submodule.mem_bot] at hz_ker_β₀
        exact hz_ne hz_ker_β₀
      have hW₀_le : W₀ ≤ singleContractionSpan T := by
        rintro _ ⟨ξ, rfl⟩
        obtain ⟨v, hv⟩ := hspan_α₀ ξ
        rw [show wMap α₀ ξ = AlternatingMap.curryLeft τ₀ v from hv]
        exact Submodule.subset_span ⟨τ₀, hτ₀, v, rfl⟩
      have hW₁_le : W₁ ≤ singleContractionSpan T := by
        rintro _ ⟨ξ, rfl⟩
        obtain ⟨v, hv⟩ := hspan_α₁ ξ
        rw [show wMap α₁ ξ = AlternatingMap.curryLeft τ₁ v from hv]
        exact Submodule.subset_span ⟨τ₁, hτ₁, v, rfl⟩
      have hβ₀_mem : β₀ ∈ singleContractionSpan T :=
        Submodule.subset_span ⟨τ₀, hτ₀, u_β₀, hβ₀_cur⟩
      have hdisj_β : Disjoint (W₀ ⊔ W₁) (Submodule.span k {β₀}) := by
        rw [Submodule.disjoint_def]
        intro x hxW hxβ
        rw [Submodule.mem_span_singleton] at hxβ
        rcases hxβ with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; apply hβ₀_not_mem
          have := (W₀ ⊔ W₁).smul_mem c⁻¹ hxW
          rwa [inv_smul_smul₀ hc] at this
      have hβ₀_ne : β₀ ≠ 0 := fun h0 => hβ₀_not_mem (h0 ▸ (W₀ ⊔ W₁).zero_mem)
      have h8 : 8 ≤ Module.finrank k ↥(W₀ ⊔ W₁ ⊔ Submodule.span k {β₀}) := by
        have hs := Submodule.finrank_sup_add_finrank_inf_eq (W₀ ⊔ W₁) (Submodule.span k {β₀})
        rw [hdisj_β.eq_bot, finrank_bot, add_zero, finrank_span_singleton hβ₀_ne] at hs
        omega
      have hle_S2 : W₀ ⊔ W₁ ⊔ Submodule.span k {β₀} ≤ singleContractionSpan T :=
        sup_le (sup_le hW₀_le hW₁_le) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hβ₀_mem))
      have hS2_ge_8 : 8 ≤ Module.finrank k (singleContractionSpan T) :=
        h8.trans (Submodule.finrank_mono hle_S2)
      norm_num at hsmall
      omega
    · -- Subcase 4b: α₀, α₁ proportional → pencil of 2-forms on ker α₀ (dim 4)
      push Not at hli_α
      obtain ⟨a, b, hab, hnot_both⟩ := hli_α
      have hb_ne : b ≠ 0 := by
        intro hb0
        have hab' := hab
        rw [hb0, zero_smul, add_zero] at hab'
        exact hnot_both ((smul_eq_zero.mp hab').resolve_right hα₀_ne) hb0
      let c : k := - (b⁻¹ * a)
      have hα₁_eq : α₁ = c • α₀ := by
        have h1 : b • α₁ = - (a • α₀) := by
          rw [add_comm] at hab; exact eq_neg_of_add_eq_zero_left hab
        have h2 := congrArg (b⁻¹ • ·) h1
        rw [inv_smul_smul₀ hb_ne, smul_neg, smul_smul, ← neg_smul] at h2
        exact h2
      have hτ₁_eq' : τ₁ = wedgeOne α₀ (c • β₁) := by
        rw [hτ₁_eq, hα₁_eq, wedgeOne_smul_left, ← wedgeOne_smul_right]
      let K₀ := LinearMap.ker α₀
      have hK₀_le : Module.finrank k K₀ ≤ 4 := by
        obtain ⟨z, hz⟩ : ∃ z, α₀ z ≠ 0 := by
          by_contra hall; push Not at hall; exact hα₀_ne (LinearMap.ext hall)
        have hsurj : Function.Surjective α₀ :=
          fun r => ⟨(r * (α₀ z)⁻¹) • z, by simp [mul_assoc, inv_mul_cancel₀ hz]⟩
        have hrk := LinearMap.finrank_range_add_finrank_ker α₀
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self k,
          Module.finrank_fin_fun] at hrk
        change 1 + Module.finrank k K₀ = 5 at hrk
        omega
      let ω₀ := β₀.compLinearMap K₀.subtype
      let ω₁ := (c • β₁).compLinearMap K₀.subtype
      have hli_ω : ∀ p q : k, p • ω₀ + q • ω₁ = 0 → p = 0 ∧ q = 0 := by
        intro p q hpq
        have hrest0 : (p • β₀ + q • (c • β₁)).compLinearMap K₀.subtype = 0 := by
          ext x; exact congrFun (congrArg DFunLike.coe hpq) x
        have hw0 : wedgeOne α₀ (p • β₀ + q • (c • β₁)) = 0 :=
          (wedgeOne_eq_zero_iff_restrict_ker hα₀_ne _).mpr hrest0
        rw [wedgeOne_add_right, wedgeOne_smul_right, wedgeOne_smul_right,
          ← hτ₀_eq, ← hτ₁_eq'] at hw0
        exact hli p q hw0
      obtain ⟨p, q, hvol_ω⟩ := exists_volume_two_form_of_finrank_le_four hK₀_le ω₀ ω₁ hli_ω
      have hvol_3 : IsVolumeForm (p • τ₀ + q • τ₁) := by
        have heq_τ : p • τ₀ + q • τ₁ = wedgeOne α₀ (p • β₀ + q • (c • β₁)) := by
          rw [hτ₀_eq, hτ₁_eq', wedgeOne_add_right, wedgeOne_smul_right p, wedgeOne_smul_right q]
        rw [heq_τ]
        apply isVolumeForm_wedgeOne_of_restrict_ker hα₀_ne
        have hcomp : (p • β₀ + q • (c • β₁)).compLinearMap K₀.subtype = p • ω₀ + q • ω₁ := by
          ext x; rfl
        rwa [hcomp]
      exact hnovol' (p • τ₀ + q • τ₁) (T.add_mem (T.smul_mem p hτ₀) (T.smul_mem q hτ₁)) hvol_3

end BaseCases

/-! ### Base Change, Plücker Criterion, Descent, and Generic Contraction (`s ≥ 4`) -/

section PluckerAndBaseChange

universe u

private def monomMultilinear (E : Type u) [CommRing E] {n m : ℕ} (f : Fin m → Fin n) :
    MultilinearMap (RingHom.id E) (fun _ : Fin m => Fin n → E) E :=
  (MultilinearMap.mkPiAlgebra E (Fin m) E).compLinearMap
    (fun r => LinearMap.proj (R := E) (φ := fun _ : Fin n => E) (f r))

/-- Base change of an alternating `m`-form on `Fin n → k` to `Fin n → E` for any `k`-algebra `E`. -/
private noncomputable def baseChangeForm {k : Type u} [Field k]
    (E : Type u) [CommRing E] [Algebra k E] {n m : ℕ}
    (τ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) :
    (Fin n → E) [⋀^Fin m]→ₗ[E] E :=
  { ∑ f : Fin m → Fin n,
      algebraMap k E (τ (fun r => Pi.single (f r) 1)) • monomMultilinear E f with
    toFun := fun v =>
      (∑ f : Fin m → Fin n,
        algebraMap k E (τ (fun r => Pi.single (f r) 1)) • monomMultilinear E f) v
    map_eq_zero_of_eq' := fun v i j hv hij => by
      classical
      simp only [sum_apply, smul_apply, monomMultilinear,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        LinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_involution (fun f _ => f ∘ Equiv.swap i j) ?_ ?_
        (fun _ _ => Finset.mem_univ _) ?_
      · intro f _
        have hprod : (∏ r : Fin m, v r (f (Equiv.swap i j r))) = ∏ r : Fin m, v r (f r) := by
          rw [← Equiv.prod_comp (Equiv.swap i j) (fun r => v r (f (Equiv.swap i j r)))]
          refine Finset.prod_congr rfl fun r _ => ?_
          simp only [Equiv.swap_apply_self]
          by_cases hri : r = i
          · subst hri; simp [hv]
          · by_cases hrj : r = j
            · subst hrj; simp [hv]
            · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
        have hswap : τ (fun r => Pi.single (f (Equiv.swap i j r)) 1) =
            - τ (fun r => Pi.single (f r) 1) :=
          τ.map_swap (fun r => Pi.single (f r) 1) hij
        dsimp only [Function.comp_apply]
        rw [hprod, hswap, map_neg, neg_mul, add_neg_cancel]
      · intro f _ hne hfix
        have hfij : f i = f j := by
          have := congrFun hfix j
          simpa [Equiv.swap_apply_right] using this
        have h0 : τ (fun r => Pi.single (f r) 1) = 0 :=
          τ.map_eq_zero_of_eq _ (by simp [hfij]) hij
        exact absurd (by rw [h0, map_zero, zero_mul]) hne
      · intro f _
        ext r; simp }

private theorem baseChangeForm_apply {k : Type u} [Field k]
    (E : Type u) [CommRing E] [Algebra k E] {n m : ℕ}
    (τ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) (v : Fin m → (Fin n → E)) :
    baseChangeForm E τ v =
      ∑ f : Fin m → Fin n,
        algebraMap k E (τ (fun r => Pi.single (f r) 1)) * ∏ r : Fin m, v r (f r) := by
  simp [baseChangeForm, monomMultilinear, smul_eq_mul]

private theorem baseChangeForm_stdBasis {k : Type u} [Field k]
    (E : Type u) [CommRing E] [Algebra k E] {n m : ℕ}
    (τ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) (g : Fin m → Fin n) :
    baseChangeForm E τ (fun r => Pi.single (g r) (1 : E)) =
      algebraMap k E (τ (fun r => Pi.single (g r) 1)) := by
  classical
  rw [baseChangeForm_apply, Finset.sum_eq_single g]
  · have h1 : (∏ r : Fin m, (Pi.single (g r) (1 : E) : Fin n → E) (g r)) = 1 := by
      apply Finset.prod_eq_one; intro r _; simp
    rw [h1, mul_one]
  · intro f _ hfg
    have hex : ∃ r : Fin m, f r ≠ g r := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    have h0 : (∏ r : Fin m, (Pi.single (g r) (1 : E) : Fin n → E) (f r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ g) h

private theorem baseChangeForm_algebraMap {k : Type u} [Field k]
    (E : Type u) [CommRing E] [Algebra k E] {n m : ℕ}
    (τ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) (w : Fin m → (Fin n → k)) :
    baseChangeForm E τ (fun r a => algebraMap k E (w r a)) = algebraMap k E (τ w) := by
  let lhs : (Fin n → k) [⋀^Fin m]→ₗ[k] E :=
    { toFun := fun u => baseChangeForm E τ (fun r a => algebraMap k E (u r a))
      map_update_add' := fun u i x y => by
        have h : (fun r a => algebraMap k E (Function.update u i (x + y) r a)) =
            Function.update (fun r a => algebraMap k E (u r a)) i
              ((fun a => algebraMap k E (x a)) + (fun a => algebraMap k E (y a))) := by
          ext r a; by_cases hr : r = i <;> simp [hr]
        change baseChangeForm E τ (fun r a => algebraMap k E (Function.update u i (x + y) r a)) = _
        rw [h, (baseChangeForm E τ).map_update_add]
        congr 1
        · congr 1; ext r a; by_cases hr : r = i <;> simp [hr]
        · congr 1; ext r a; by_cases hr : r = i <;> simp [hr]
      map_update_smul' := fun u i c x => by
        have h1 : (fun r a => algebraMap k E (Function.update u i (c • x) r a)) =
            Function.update (fun r a => algebraMap k E (u r a)) i
              (algebraMap k E c • (fun a => algebraMap k E (x a))) := by
          ext r a; by_cases hr : r = i <;> simp [hr, Algebra.smul_def]
        have h2 : (fun r a => algebraMap k E (Function.update u i x r a)) =
            Function.update (fun r a => algebraMap k E (u r a)) i
              (fun a => algebraMap k E (x a)) := by
          ext r a; by_cases hr : r = i <;> simp [hr]
        change baseChangeForm E τ (fun r a => algebraMap k E (Function.update u i (c • x) r a)) =
          c • baseChangeForm E τ (fun r a => algebraMap k E (Function.update u i x r a))
        rw [h1, h2, (baseChangeForm E τ).map_update_smul, smul_eq_mul, Algebra.smul_def]
      map_eq_zero_of_eq' := fun u i j hu hij =>
        (baseChangeForm E τ).map_eq_zero_of_eq _ (by simp [hu]) hij }
  let rhs : (Fin n → k) [⋀^Fin m]→ₗ[k] E :=
    (Algebra.linearMap k E).compAlternatingMap τ
  have heq : lhs = rhs := by
    apply alternating_ext_stdBasis
    intro g
    change baseChangeForm E τ (fun r a => algebraMap k E ((Pi.single (g r) (1 : k) : Fin n → k) a)) =
      algebraMap k E (τ (fun r => Pi.single (g r) 1))
    have hsingle : (fun r a => algebraMap k E ((Pi.single (g r) (1 : k) : Fin n → k) a)) =
        (fun r => (Pi.single (g r) (1 : E) : Fin n → E)) := by
      ext r a; by_cases ha : a = g r <;> simp [ha]
    rw [hsingle, baseChangeForm_stdBasis]
  exact congrFun (congrArg DFunLike.coe heq) w

private theorem map_baseChangeForm {k : Type u} [Field k]
    {E₁ E₂ : Type u} [CommRing E₁] [Algebra k E₁] [CommRing E₂] [Algebra k E₂]
    (ψ : E₁ →+* E₂) (hψ : ∀ c : k, ψ (algebraMap k E₁ c) = algebraMap k E₂ c)
    {n m : ℕ} (τ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) (v : Fin m → (Fin n → E₁)) :
    ψ (baseChangeForm E₁ τ v) = baseChangeForm E₂ τ (fun r a => ψ (v r a)) := by
  simp only [baseChangeForm_apply, map_sum, map_mul, map_prod, hψ]

private theorem baseChangeForm_add {k : Type u} [Field k]
    (E : Type u) [CommRing E] [Algebra k E] {n m : ℕ}
    (τ₁ τ₂ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) :
    baseChangeForm E (τ₁ + τ₂) = baseChangeForm E τ₁ + baseChangeForm E τ₂ := by
  ext v
  simp [baseChangeForm_apply, add_mul, Finset.sum_add_distrib]

private theorem baseChangeForm_smul {k : Type u} [Field k]
    (E : Type u) [CommRing E] [Algebra k E] {n m : ℕ}
    (c : k) (τ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) :
    baseChangeForm E (c • τ) = algebraMap k E c • baseChangeForm E τ := by
  ext v
  simp only [baseChangeForm_apply, smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => by ring

/-- Base-changing a 2-generator subspace `T = span {τ₀, τ₁}` to an extension field `K` does not
increase `finrank (FormAlgebra T)`. -/
private theorem finrank_formAlgebra_baseChange_le {k : Type u} [Field k]
    (K : Type u) [Field K] [Algebra k K] {n s : ℕ}
    (τ₀ τ₁ : (Fin n → k) [⋀^Fin s]→ₗ[k] k) :
    Module.finrank K (FormAlgebra (Submodule.span K {baseChangeForm K τ₀, baseChangeForm K τ₁})) ≤
      Module.finrank k (FormAlgebra (Submodule.span k {τ₀, τ₁})) := by
  classical
  set T := Submodule.span k ({τ₀, τ₁} : Set ((Fin n → k) [⋀^Fin s]→ₗ[k] k))
  set T_K := Submodule.span K ({baseChangeForm K τ₀, baseChangeForm K τ₁} :
    Set ((Fin n → K) [⋀^Fin s]→ₗ[K] K))
  have : Module.Finite k (ExteriorAlgebra k (Fin n → k)) :=
    Module.Finite.of_basis (Pi.basisFun k (Fin n)).ExteriorAlgebra
  have : Module.Finite k (FormAlgebra T) := Module.Finite.quotient _ _
  have : Module.Finite K (ExteriorAlgebra K (Fin n → K)) :=
    Module.Finite.of_basis (Pi.basisFun K (Fin n)).ExteriorAlgebra
  have : Module.Finite K (FormAlgebra T_K) := Module.Finite.quotient _ _
  let jVec : (Fin n → k) →ₗ[k] (Fin n → K) :=
    { toFun := fun v a => algebraMap k K (v a)
      map_add' := fun u v => by ext a; simp
      map_smul' := fun c u => by ext a; simp [Algebra.smul_def] }
  let ι_alg : ExteriorAlgebra k (Fin n → k) →ₐ[k] ExteriorAlgebra K (Fin n → K) :=
    ExteriorAlgebra.lift k
      ⟨((ExteriorAlgebra.ι K).restrictScalars k).comp jVec,
        fun v => ExteriorAlgebra.ι_sq_zero (jVec v)⟩
  have hι_apply : ∀ v : Fin n → k, ι_alg (ExteriorAlgebra.ι k v) = ExteriorAlgebra.ι K (jVec v) :=
    fun v => ExteriorAlgebra.lift_ι_apply _ _ _ v
  have hι_multi : ∀ (m : ℕ) (w : Fin m → (Fin n → k)),
      ι_alg (ExteriorAlgebra.ιMulti k m w) = ExteriorAlgebra.ιMulti K m (jVec ∘ w) := by
    intro m
    induction m with
    | zero =>
      intro w
      rw [ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply, map_one]
    | succ m ih =>
      intro w
      conv_lhs => rw [← Fin.cons_self_tail w, ExteriorAlgebra.ιMulti_succ_apply]
      have hhead : Fin.cons (w 0) (Fin.tail w) 0 = w 0 := rfl
      have hvt : Matrix.vecTail (Fin.cons (w 0) (Fin.tail w)) = Fin.tail w := by ext i; rfl
      rw [map_mul, hhead, hvt, hι_apply, ih (Fin.tail w)]
      have hfw : jVec ∘ w = Fin.cons (jVec (w 0)) (jVec ∘ Fin.tail w) := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      conv_rhs => rw [hfw, ExteriorAlgebra.ιMulti_succ_apply]
      rfl
  have heval_alg : ∀ (τ : (Fin n → k) [⋀^Fin s]→ₗ[k] k) (z : ExteriorAlgebra k (Fin n → k)),
      formEval (baseChangeForm K τ) (ι_alg z) = algebraMap k K (formEval τ z) := by
    intro τ z
    have hz : z ∈ (⊤ : Submodule k (ExteriorAlgebra k (Fin n → k))) := trivial
    rw [← ExteriorAlgebra.ιMulti_span k] at hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun c a _ ha => by
        rw [map_smul, ← IsScalarTower.algebraMap_smul K c (ι_alg a),
          map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, ha]) hz
    rintro _ ⟨⟨m, w⟩, rfl⟩
    rw [hι_multi]
    by_cases hms : m = s
    · subst hms
      rw [formEval_ιMulti, formEval_ιMulti]
      exact baseChangeForm_algebraMap K τ w
    · rw [formEval_ιMulti_of_ne _ hms, formEval_ιMulti_of_ne _ hms, map_zero]
  have hspan_alg : Submodule.span K (Set.range ι_alg) = ⊤ := by
    have hall : ∀ y : ExteriorAlgebra K (Fin n → K),
        y ∈ Submodule.span K (Set.range ι_alg) := by
      intro y
      induction y using ExteriorAlgebra.induction with
      | algebraMap c =>
        rw [Algebra.algebraMap_eq_smul_one, ← map_one ι_alg]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩)
      | ι v =>
        have hv : v = ∑ a : Fin n, v a • jVec (Pi.single a (1 : k)) := by
          ext b
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jVec, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.single_apply]
          rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hab; simp [hab.symm]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [hv, map_sum]
        apply Submodule.sum_mem
        intro a _
        rw [map_smul, ← hι_apply]
        exact Submodule.smul_mem _ (v a) (Submodule.subset_span ⟨_, rfl⟩)
      | mul a b iha ihb =>
        refine Submodule.span_induction ?_
          (by rw [zero_mul]; exact Submodule.zero_mem _)
          (fun u₁ u₂ _ _ h₁ h₂ => by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
          (fun c u _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) iha
        rintro _ ⟨x₀, rfl⟩
        refine Submodule.span_induction ?_
          (by rw [mul_zero]; exact Submodule.zero_mem _)
          (fun v₁ v₂ _ _ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun c v _ hv => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv) ihb
        rintro _ ⟨y₀, rfl⟩
        rw [← map_mul]
        exact Submodule.subset_span ⟨x₀ * y₀, rfl⟩
      | add a b iha ihb => exact Submodule.add_mem _ iha ihb
    rw [eq_top_iff]
    exact fun y _ => hall y
  have hmap_ideal : ∀ x ∈ formIdealSubmodule T, ι_alg x ∈ formIdealSubmodule T_K := by
    intro x hx y τ' hτ'
    have hy : y ∈ Submodule.span K (Set.range ι_alg) := by rw [hspan_alg]; trivial
    refine Submodule.span_induction ?_
      (by rw [mul_zero, map_zero])
      (fun y₁ y₂ _ _ h₁ h₂ => by rw [mul_add, map_add, h₁, h₂, add_zero])
      (fun c y₁ _ h₁ => by rw [mul_smul_comm, map_smul, h₁, smul_zero]) hy
    rintro _ ⟨y₀, rfl⟩
    rw [← map_mul]
    refine Submodule.span_induction ?_
      (by rw [formEval_zero]; rfl)
      (fun η₁ η₂ _ _ h₁ h₂ => by rw [formEval_add, h₁, h₂, add_zero])
      (fun c η _ h₁ => by rw [formEval_smul, h₁, mul_zero]) hτ'
    rintro _ (rfl | hmem)
    · rw [heval_alg, hx y₀ τ₀ (Submodule.subset_span (Set.mem_insert _ _)), map_zero]
    · rw [Set.mem_singleton_iff.mp hmem, heval_alg,
        hx y₀ τ₁ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))), map_zero]
  let r := Module.finrank k (FormAlgebra T)
  let bQ : Module.Basis (Fin r) k (FormAlgebra T) := Module.finBasis k (FormAlgebra T)
  choose z hz using fun i : Fin r => Submodule.mkQ_surjective (formIdealSubmodule T) (bQ i)
  let qK : Fin r → FormAlgebra T_K := fun i => (formIdealSubmodule T_K).mkQ (ι_alg (z i))
  have hqK_span : Submodule.span K (Set.range qK) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | _ y =>
      have hy : y ∈ Submodule.span K (Set.range ι_alg) := by rw [hspan_alg]; trivial
      change (formIdealSubmodule T_K).mkQ y ∈ Submodule.span K (Set.range qK)
      refine Submodule.span_induction ?_ (by simp)
        (fun y₁ y₂ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c y₁ _ h₁ => by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hy
      rintro _ ⟨u, rfl⟩
      have hrepr := bQ.sum_repr ((formIdealSubmodule T).mkQ u)
      have hdiff_mem : u - ∑ i : Fin r, bQ.repr ((formIdealSubmodule T).mkQ u) i • z i ∈
          formIdealSubmodule T := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (formIdealSubmodule T).mkQ (u - ∑ i : Fin r, _ • z i) = 0
        rw [map_sub, map_sum]
        simp_rw [map_smul, hz]
        rw [hrepr, sub_self]
      have hK_mem := hmap_ideal _ hdiff_mem
      have hmk_eq : (formIdealSubmodule T_K).mkQ (ι_alg u) =
          ∑ i : Fin r, algebraMap k K (bQ.repr ((formIdealSubmodule T).mkQ u) i) • qK i := by
        rw [← sub_eq_zero]
        have h1 : ι_alg (u - ∑ i : Fin r, bQ.repr ((formIdealSubmodule T).mkQ u) i • z i) =
            ι_alg u - ∑ i : Fin r,
              algebraMap k K (bQ.repr ((formIdealSubmodule T).mkQ u) i) • ι_alg (z i) := by
          rw [map_sub, map_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, ← IsScalarTower.algebraMap_smul K _ (ι_alg (z i))]
        rw [h1] at hK_mem
        have hq0 : (formIdealSubmodule T_K).mkQ
            (ι_alg u - ∑ i : Fin r,
              algebraMap k K (bQ.repr ((formIdealSubmodule T).mkQ u) i) • ι_alg (z i)) = 0 := by
          rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [map_sub, map_sum] at hq0
        simpa [qK] using hq0
      rw [hmk_eq]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  calc Module.finrank K (FormAlgebra T_K)
      = Module.finrank K ↥(⊤ : Submodule K (FormAlgebra T_K)) := (finrank_top K _).symm
    _ = Module.finrank K ↥(Submodule.span K (Set.range qK)) := by rw [hqK_span]
    _ ≤ (Set.range qK).toFinset.card := finrank_span_le_card (R := K) _
    _ = Fintype.card (Set.range qK) := Set.toFinset_card _
    _ ≤ Fintype.card (Fin r) := Fintype.card_range_le qK
    _ = r := Fintype.card_fin r

/-! ### Plücker Quadratic Characterization of Volume Forms -/

private def pluckerFunctional {E : Type*} [CommRing E] {n r : ℕ}
    (α : (Fin n → E) [⋀^Fin (r + 1)]→ₗ[E] E) (z : Fin r → (Fin n → E)) :
    (Fin n → E) →ₗ[E] E :=
  { toFun := fun η => η z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } ∘ₗ α.curryLeft

private noncomputable def pluckerCoeff {E : Type*} [CommRing E] {n r : ℕ}
    (α β : (Fin n → E) [⋀^Fin (r + 1)]→ₗ[E] E)
    (g : Fin r → Fin n) (h : Fin (r + 2) → Fin n) : E :=
  wedgeOne (pluckerFunctional α (fun i => Pi.single (g i) 1)) β
    (fun j => Pi.single (h j) 1)

private theorem pluckerCoeff_explicit {E : Type*} [CommRing E] {n r : ℕ}
    (α β : (Fin n → E) [⋀^Fin (r + 1)]→ₗ[E] E)
    (g : Fin r → Fin n) (h : Fin (r + 2) → Fin n) :
    pluckerCoeff α β g h =
      ∑ j : Fin (r + 2), (-1 : E) ^ (j : ℕ) *
        α (Matrix.vecCons (Pi.single (h j) 1) (fun i => Pi.single (g i) 1)) *
        β (fun i => Pi.single (h (j.succAbove i)) 1) := by
  rw [pluckerCoeff, wedgeOne_apply]
  rfl

private theorem pluckerCoeff_quadratic {E : Type*} [CommRing E] {n r : ℕ}
    (α₀ α₁ : (Fin n → E) [⋀^Fin (r + 1)]→ₗ[E] E) (t : E)
    (g : Fin r → Fin n) (h : Fin (r + 2) → Fin n) :
    pluckerCoeff (α₀ + t • α₁) (α₀ + t • α₁) g h =
      pluckerCoeff α₀ α₀ g h +
      (pluckerCoeff α₀ α₁ g h + pluckerCoeff α₁ α₀ g h) * t +
      pluckerCoeff α₁ α₁ g h * t ^ 2 := by
  have hpf : pluckerFunctional (α₀ + t • α₁) (fun i => Pi.single (g i) 1) =
      pluckerFunctional α₀ (fun i => Pi.single (g i) 1) +
      t • pluckerFunctional α₁ (fun i => Pi.single (g i) 1) := by
    apply LinearMap.ext; intro v; rfl
  simp only [pluckerCoeff, hpf, wedgeOne_add_left, wedgeOne_smul_left,
    wedgeOne_add_right, wedgeOne_smul_right, add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Plücker Criterion**: A nonzero `(r + 1)`-form `α` on `Fin n → E` is a decomposable volume
form iff all its quadratic Plücker coordinates `pluckerCoeff α α g h` vanish. -/
private theorem isVolumeForm_iff_plucker {E : Type*} [Field E] {n r : ℕ}
    (α : (Fin n → E) [⋀^Fin (r + 1)]→ₗ[E] E) (hα : α ≠ 0) :
    IsVolumeForm α ↔
      ∀ (g : Fin r → Fin n) (h : Fin (r + 2) → Fin n), pluckerCoeff α α g h = 0 := by
  classical
  constructor
  · rintro ⟨_, φ, rfl⟩ g h
    have hcol_zero : ∀ col : Fin (r + 1), wedgeOne (φ col) (wedgeLinearForms φ) = 0 := by
      intro col
      rw [wedgeOne_wedgeLinearForms]
      ext w
      change Matrix.det (Matrix.of fun i j =>
        (Fin.cons (α := fun _ => (Fin n → E) →ₗ[E] E) (φ col) φ j) (w i)) = 0
      exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero col).symm (fun _ => rfl)
    let z : Fin r → (Fin n → E) := fun i => Pi.single (g i) 1
    let minor (col : Fin (r + 1)) : E :=
      (-1 : E) ^ (col : ℕ) *
        Matrix.det (Matrix.of fun i j : Fin r => φ (col.succAbove j) (z i))
    have hpf_sum : pluckerFunctional (wedgeLinearForms φ) z =
        ∑ col : Fin (r + 1), minor col • φ col := by
      apply LinearMap.ext; intro v
      change Matrix.det (Matrix.of fun row col => φ col (Matrix.vecCons v z row)) = _
      rw [Matrix.det_succ_row_zero]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, minor]
      refine Finset.sum_congr rfl fun col _ => ?_
      change (-1 : E) ^ (col : ℕ) * φ col v *
          Matrix.det (Matrix.of fun i j : Fin r => φ (col.succAbove j) (z i)) =
        (-1 : E) ^ (col : ℕ) *
          Matrix.det (Matrix.of fun i j : Fin r => φ (col.succAbove j) (z i)) * φ col v
      ring
    have hw_zero : wedgeOne (pluckerFunctional (wedgeLinearForms φ) z) (wedgeLinearForms φ) = 0 := by
      let wL : ((Fin n → E) →ₗ[E] E) →ₗ[E] ((Fin n → E) [⋀^Fin (r + 2)]→ₗ[E] E) :=
        { toFun := fun ξ => wedgeOne ξ (wedgeLinearForms φ)
          map_add' := fun ξ₁ ξ₂ => wedgeOne_add_left ξ₁ ξ₂ _
          map_smul' := fun c ξ => wedgeOne_smul_left c ξ _ }
      change wL (pluckerFunctional (wedgeLinearForms φ) z) = 0
      rw [hpf_sum, map_sum]
      apply Finset.sum_eq_zero
      intro col _
      rw [map_smul]
      change minor col • wedgeOne (φ col) (wedgeLinearForms φ) = 0
      rw [hcol_zero col, smul_zero]
    change wedgeOne (pluckerFunctional (wedgeLinearForms φ) z) (wedgeLinearForms φ) _ = 0
    rw [hw_zero]; rfl
  · intro hpl
    have hpl_z_basis : ∀ (z : Fin r → (Fin n → E)) (h : Fin (r + 2) → Fin n),
        wedgeOne (pluckerFunctional α z) α (fun j => Pi.single (h j) 1) = 0 := by
      intro z h
      have hexp : ∀ (k₀ : ℕ) (hk₀ : k₀ ≤ r) (w : Fin r → (Fin n → E)),
          (∀ i : Fin r, k₀ ≤ i.1 → ∃ a : Fin n, w i = Pi.single a 1) →
          wedgeOne (pluckerFunctional α w) α (fun j => Pi.single (h j) 1) = 0 := by
        intro k₀
        induction k₀ with
        | zero =>
          intro _ w hw
          choose g hg using fun i : Fin r => hw i (Nat.zero_le _)
          have hwg : w = fun i => Pi.single (g i) 1 := funext hg
          rw [hwg]; exact hpl g h
        | succ k₀ ih =>
          intro hk₀ w hw
          let idx : Fin r := ⟨k₀, hk₀⟩
          have hw_idx : w idx = ∑ a : Fin n, w idx a • (Pi.single a (1 : E) : Fin n → E) := by
            ext a; simp [Finset.sum_apply, Pi.single_apply]
          have hpf_upd : pluckerFunctional α w =
              ∑ a : Fin n, w idx a •
                pluckerFunctional α (Function.update w idx (Pi.single a 1)) := by
            apply LinearMap.ext; intro v
            change (α.curryLeft v) w = _
            have hupd : w = Function.update w idx
                (∑ a : Fin n, w idx a • (Pi.single a (1 : E) : Fin n → E)) := by
              ext i
              by_cases hi : i = idx
              · subst hi; rw [Function.update_self, ← hw_idx]
              · simp [Function.update_of_ne hi]
            conv_lhs => rw [hupd]
            rw [(α.curryLeft v).map_update_sum]
            simp only [LinearMap.sum_apply, LinearMap.smul_apply]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [(α.curryLeft v).map_update_smul]
            rfl
          let eval_h : ((Fin n → E) →ₗ[E] E) →ₗ[E] E :=
            { toFun := fun ξ => wedgeOne ξ α (fun j => Pi.single (h j) 1)
              map_add' := fun ξ₁ ξ₂ => by rw [wedgeOne_add_left]; rfl
              map_smul' := fun c ξ => by rw [wedgeOne_smul_left]; rfl }
          change eval_h (pluckerFunctional α w) = 0
          rw [hpf_upd, map_sum]
          apply Finset.sum_eq_zero
          intro a _
          rw [map_smul]
          have hz0 : eval_h (pluckerFunctional α (Function.update w idx (Pi.single a 1))) = 0 := by
            apply ih (Nat.le_of_succ_le hk₀)
            intro i hi
            by_cases h_eq : i = idx
            · subst h_eq; exact ⟨a, by simp⟩
            · rw [Function.update_of_ne h_eq]
              have hne_val : i.1 ≠ k₀ := fun he => h_eq (Fin.ext he)
              exact hw i (by omega)
          rw [hz0, smul_zero]
      exact hexp r le_rfl z (fun i hi => absurd i.2 (not_lt.mpr hi))
    have hpl_all : ∀ z : Fin r → (Fin n → E), wedgeOne (pluckerFunctional α z) α = 0 := by
      intro z
      apply alternating_ext_stdBasis
      intro h
      exact hpl_z_basis z h
    have hex_w : ∃ w : Fin (r + 1) → (Fin n → E), α w ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (AlternatingMap.ext hall)
    obtain ⟨w₀, hw₀⟩ := hex_w
    let e : Fin (r + 1) → (Fin n → E) := Function.update w₀ 0 ((α w₀)⁻¹ • w₀ 0)
    have he1 : α e = 1 := by
      dsimp [e]; rw [α.map_update_smul, Function.update_eq_self, smul_eq_mul, inv_mul_cancel₀ hw₀]
    let ψ : Fin (r + 1) → ((Fin n → E) →ₗ[E] E) :=
      fun j => ((-1 : E) ^ (j : ℕ)) • pluckerFunctional α (j.removeNth e)
    have hψ_apply : ∀ (j : Fin (r + 1)) (v : Fin n → E), ψ j v = α (Function.update e j v) := by
      intro j v
      have hins := α.map_insertNth j v (j.removeNth e)
      rw [Fin.insertNth_removeNth] at hins
      rw [hins]
      change (-1 : E) ^ (j : ℕ) * α (Matrix.vecCons v (j.removeNth e)) =
        ((-1 : ℤ) ^ (j : ℕ)) • α (Matrix.vecCons v (j.removeNth e))
      simp [zsmul_eq_mul]
    have hψ_e_same : ∀ j : Fin (r + 1), ψ j (e j) = 1 := fun j => by
      rw [hψ_apply, Function.update_eq_self, he1]
    have hψ_e_ne : ∀ {i j : Fin (r + 1)}, i ≠ j → ψ j (e i) = 0 := fun {i j} hij => by
      rw [hψ_apply]
      exact α.map_eq_zero_of_eq _ (i := i) (j := j)
        (by rw [Function.update_self, Function.update_of_ne hij]) hij
    have hψ_wedge : ∀ j : Fin (r + 1), wedgeOne (ψ j) α = 0 := fun j => by
      dsimp [ψ]
      rw [wedgeOne_smul_left, hpl_all (j.removeNth e), smul_zero]
    have hα_factor : ∀ j : Fin (r + 1), α = wedgeOne (ψ j) (α.curryLeft (e j)) := fun j => by
      have h1 : AlternatingMap.curryLeft (wedgeOne (ψ j) α) (e j) = 0 := by
        rw [hψ_wedge j]; rfl
      rw [curryLeft_wedgeOne, hψ_e_same j, one_smul] at h1
      exact sub_eq_zero.mp h1
    let L_ψ : (Fin n → E) →ₗ[E] (Fin (r + 1) → E) := LinearMap.pi ψ
    let K_ψ : Submodule E (Fin n → E) := LinearMap.ker L_ψ
    let proj : (Fin n → E) → (Fin n → E) := fun v => ∑ j : Fin (r + 1), ψ j v • e j
    have hsub_K : ∀ v : Fin n → E, v - proj v ∈ K_ψ := by
      intro v
      change L_ψ (v - proj v) = 0
      ext j
      change ψ j (v - ∑ i : Fin (r + 1), ψ i v • e i) = 0
      rw [map_sub, map_sum]
      rw [Finset.sum_eq_single j]
      · rw [map_smul, hψ_e_same j, smul_eq_mul, mul_one, sub_self]
      · intro i _ hij; rw [map_smul, hψ_e_ne hij, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hK_le : K_ψ ≤ contractionKer α := by
      intro u hu
      rw [mem_contractionKer_iff_curryLeft]
      ext w
      change α (Matrix.vecCons u w) = 0
      have hexp : ∀ (k₀ : ℕ) (hk₀ : k₀ ≤ r) (w' : Fin r → (Fin n → E)),
          (∀ i : Fin r, k₀ ≤ i.1 → w' i ∈ K_ψ ∨ ∃ j : Fin (r + 1), w' i = e j) →
          α (Matrix.vecCons u w') = 0 := by
        intro k₀
        induction k₀ with
        | zero =>
          intro _ w' hw'
          have hchoice : ∀ i : Fin r, ∃ j : Fin (r + 1), w' i ∈ K_ψ ∨ w' i = e j := by
            intro i
            rcases hw' i (Nat.zero_le _) with hK | ⟨j, hj⟩
            · exact ⟨0, Or.inl hK⟩
            · exact ⟨j, Or.inr hj⟩
          choose f hf using hchoice
          have hcard_lt : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (r + 1))).card := by
            calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin r)).card :=
                  Finset.card_image_le
              _ = r := Finset.card_fin r
              _ < r + 1 := Nat.lt_succ_self r
              _ = (Finset.univ : Finset (Fin (r + 1))).card := (Finset.card_fin (r + 1)).symm
          have hcompl : (Finset.univ.image f)ᶜ.Nonempty := by
            rw [← Finset.ne_empty_iff_nonempty]
            intro hemp
            have hadd := Finset.card_add_card_compl (Finset.univ.image f)
            rw [hemp, Finset.card_empty, add_zero] at hadd
            rw [Finset.card_univ] at hcard_lt
            omega
          obtain ⟨j₀, hj₀c⟩ := hcompl
          have hj₀_miss : ∀ i : Fin r, f i ≠ j₀ := fun i hi =>
            Finset.mem_compl.mp hj₀c (hi ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
          have hkill_all : ∀ p : Fin (r + 1), ψ j₀ (Matrix.vecCons u w' p) = 0 := by
            intro p
            refine Fin.cases ?_ (fun i => ?_) p
            · exact congrFun hu j₀
            · change ψ j₀ (w' i) = 0
              rcases hf i with hK | heq_e
              · exact congrFun hK j₀
              · rw [heq_e]; exact hψ_e_ne (hj₀_miss i)
          conv_lhs => rw [hα_factor j₀]
          rw [wedgeOne_apply]
          apply Finset.sum_eq_zero
          intro p _
          rw [hkill_all p, mul_zero, zero_mul]
        | succ k₀ ih =>
          intro hk₀ w' hw'
          let idx : Fin r := ⟨k₀, hk₀⟩
          have hsplit : w' idx = (w' idx - proj (w' idx)) +
              ∑ j : Fin (r + 1), ψ j (w' idx) • e j := by
            dsimp [proj]; abel
          change (α.curryLeft u) w' = 0
          have hupd : w' = Function.update w' idx
              ((w' idx - proj (w' idx)) + ∑ j : Fin (r + 1), ψ j (w' idx) • e j) := by
            ext i
            by_cases hi : i = idx
            · subst hi; rw [Function.update_self, ← hsplit]
            · simp [Function.update_of_ne hi]
          rw [hupd, (α.curryLeft u).map_update_add]
          have hleft0 : (α.curryLeft u) (Function.update w' idx (w' idx - proj (w' idx))) = 0 := by
            apply ih (Nat.le_of_succ_le hk₀)
            intro i hi
            by_cases h_eq : i = idx
            · subst h_eq; rw [Function.update_self]; exact Or.inl (hsub_K _)
            · rw [Function.update_of_ne h_eq]
              have hne_val : i.1 ≠ k₀ := fun he => h_eq (Fin.ext he)
              exact hw' i (by omega)
          rw [hleft0, zero_add, (α.curryLeft u).map_update_sum]
          apply Finset.sum_eq_zero
          intro j _
          rw [(α.curryLeft u).map_update_smul]
          have hright0 : (α.curryLeft u) (Function.update w' idx (e j)) = 0 := by
            apply ih (Nat.le_of_succ_le hk₀)
            intro i hi
            by_cases h_eq : i = idx
            · subst h_eq; rw [Function.update_self]; exact Or.inr ⟨j, rfl⟩
            · rw [Function.update_of_ne h_eq]
              have hne_val : i.1 ≠ k₀ := fun he => h_eq (Fin.ext he)
              exact hw' i (by omega)
          rw [hright0, smul_zero]
      exact hexp r le_rfl w (fun i hi => absurd i.2 (not_lt.mpr hi))
    have hL_surj : Function.Surjective L_ψ := by
      intro c
      refine ⟨∑ j : Fin (r + 1), c j • e j, ?_⟩
      ext i
      change ψ i (∑ j : Fin (r + 1), c j • e j) = c i
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul, hψ_e_same i, smul_eq_mul, mul_one]
      · intro j _ hji; rw [map_smul, hψ_e_ne hji, smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hdim_le : Module.finrank E ((Fin n → E) ⧸ contractionKer α) ≤ r + 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker L_ψ
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_fin_fun] at hrk
      change (r + 1) + Module.finrank E K_ψ = Module.finrank E (Fin n → E) at hrk
      rw [Module.finrank_fin_fun] at hrk
      have hq := Submodule.finrank_quotient_add_finrank (contractionKer α)
      rw [Module.finrank_fin_fun] at hq
      have hmono : Module.finrank E K_ψ ≤ Module.finrank E (contractionKer α) :=
        Submodule.finrank_mono hK_le
      omega
    have hdim_ge : r + 1 ≤ Module.finrank E ((Fin n → E) ⧸ contractionKer α) := by
      have hli_q : LinearIndependent E ((contractionKer α).mkQ ∘ e) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc j
        have hmem : ∑ i : Fin (r + 1), c i • e i ∈ contractionKer α := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change (contractionKer α).mkQ (∑ i : Fin (r + 1), c i • e i) = 0
          rw [map_sum]
          simpa [map_smul] using hc
        have h0 : α (Function.update e j (∑ i : Fin (r + 1), c i • e i)) = 0 :=
          apply_eq_zero_of_mem_contractionKer α _ j (by simpa using hmem)
        rw [← hψ_apply, map_sum, Finset.sum_eq_single j] at h0
        · rw [map_smul, hψ_e_same j, smul_eq_mul, mul_one] at h0; exact h0
        · intro i _ hij; rw [map_smul, hψ_e_ne hij, smul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hcard := hli_q.fintype_card_le_finrank
      rwa [Fintype.card_fin] at hcard
    exact (isVolumeForm_iff_finrank_effective_eq (Nat.succ_pos r) α hα).mpr
      (le_antisymm hdim_le hdim_ge)

/-- Nonzero scalar multiples of a volume form on `Fin n → E` are volume forms. -/
private theorem isVolumeForm_smul {E : Type*} [Field E] {n r : ℕ}
    {α : (Fin n → E) [⋀^Fin (r + 1)]→ₗ[E] E} (hvol : IsVolumeForm α) {c : E} (hc : c ≠ 0) :
    IsVolumeForm (c • α) := by
  have hne : c • α ≠ 0 := smul_ne_zero hc hvol.1
  rw [isVolumeForm_iff_plucker (c • α) hne]
  have hpl := (isVolumeForm_iff_plucker α hvol.1).mp hvol
  intro g h
  have heq : pluckerCoeff (c • α) (c • α) g h = c * c * pluckerCoeff α α g h := by
    simp only [pluckerCoeff_explicit, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq, hpl g h, mul_zero]

/-- Transfer of `IsVolumeForm` along any ring homomorphism between fields (which is automatically
injective) when standard-basis evaluations match. -/
private theorem isVolumeForm_iff_of_ringHom {L K : Type u} [Field L] [Field K]
    (ψ : L →+* K) {n r : ℕ}
    (α_L : (Fin n → L) [⋀^Fin (r + 1)]→ₗ[L] L)
    (α_K : (Fin n → K) [⋀^Fin (r + 1)]→ₗ[K] K)
    (hbasis : ∀ f : Fin (r + 1) → Fin n,
      α_K (fun i => Pi.single (f i) 1) = ψ (α_L (fun i => Pi.single (f i) 1))) :
    IsVolumeForm α_K ↔ IsVolumeForm α_L := by
  have hinj : Function.Injective ψ := ψ.injective
  have hne_iff : α_K ≠ 0 ↔ α_L ≠ 0 := by
    constructor
    · intro hneK h0L
      apply hneK
      apply alternating_ext_stdBasis
      intro f; rw [hbasis f, h0L]; simp
    · intro hneL h0K
      apply hneL
      apply alternating_ext_stdBasis
      intro f
      apply hinj
      rw [← hbasis f, h0K]; simp
  have hpl_map : ∀ (g : Fin r → Fin n) (h : Fin (r + 2) → Fin n),
      pluckerCoeff α_K α_K g h = ψ (pluckerCoeff α_L α_L g h) := by
    intro g h
    rw [pluckerCoeff_explicit, pluckerCoeff_explicit, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcons : ∀ (E : Type u) [Field E],
        Matrix.vecCons (Pi.single (h j) (1 : E) : Fin n → E)
          (fun i : Fin r => (Pi.single (g i) (1 : E) : Fin n → E)) =
        (fun i : Fin (r + 1) =>
          Pi.single ((Fin.cons (h j) g : Fin (r + 1) → Fin n) i) (1 : E)) := by
      intro E _; ext i a; refine Fin.cases rfl (fun _ => rfl) i
    rw [hcons K, hcons L, hbasis (Fin.cons (h j) g), hbasis (fun i => h (j.succAbove i))]
    simp [map_mul, map_pow]
  by_cases hαL : α_L = 0
  · have hαK : α_K = 0 := not_imp_not.mp hne_iff.mp hαL
    simp [IsVolumeForm, hαL, hαK]
  · have hαK : α_K ≠ 0 := hne_iff.mpr hαL
    rw [isVolumeForm_iff_plucker α_K hαK, isVolumeForm_iff_plucker α_L hαL]
    constructor
    · intro hK g h
      apply hinj
      rw [← hpl_map g h, hK g h, map_zero]
    · intro hL g h
      rw [hpl_map g h, hL g h, map_zero]

/-- **Plücker Descent**: Over an algebraically closed field `k` with `(2 : k) ≠ 0`, if a pencil
`span {τ₀, τ₁}` acquires a volume form `τ₀_L + t • τ₁_L` over ANY field extension `L / k`, then
`span {τ₀, τ₁}` already contains a volume form over `k`. -/
private theorem exists_volume_of_baseChange_volume
    {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {L : Type u} [Field L] [Algebra k L]
    {n r : ℕ} (τ₀ τ₁ : (Fin n → k) [⋀^Fin (r + 1)]→ₗ[k] k)
    (hli : ∀ a b : k, a • τ₀ + b • τ₁ = 0 → a = 0 ∧ b = 0)
    (t : L)
    (hvol : IsVolumeForm (baseChangeForm L τ₀ + t • baseChangeForm L τ₁)) :
    ∃ a b : k, IsVolumeForm (a • τ₀ + b • τ₁) := by
  by_cases hvol₁ : IsVolumeForm τ₁
  · refine ⟨0, 1, ?_⟩
    rw [zero_smul, one_smul, zero_add]; exact hvol₁
  · have hτ₁_ne : τ₁ ≠ 0 := fun h0 => one_ne_zero (hli 0 1 (by simp [h0])).2
    have hnot_all : ¬ ∀ (g : Fin r → Fin n) (h : Fin (r + 2) → Fin n),
        pluckerCoeff τ₁ τ₁ g h = 0 :=
      mt (isVolumeForm_iff_plucker τ₁ hτ₁_ne).mpr hvol₁
    push Not at hnot_all
    obtain ⟨g₀, h₀, ha₀_ne⟩ := hnot_all
    set a₀ : k := pluckerCoeff τ₁ τ₁ g₀ h₀
    set b₀ : k := pluckerCoeff τ₀ τ₁ g₀ h₀ + pluckerCoeff τ₁ τ₀ g₀ h₀
    set c₀ : k := pluckerCoeff τ₀ τ₀ g₀ h₀
    have hpl_L := (isVolumeForm_iff_plucker _ hvol.1).mp hvol g₀ h₀
    rw [pluckerCoeff_quadratic] at hpl_L
    have hcoeff_map : ∀ α β : (Fin n → k) [⋀^Fin (r + 1)]→ₗ[k] k,
        pluckerCoeff (baseChangeForm L α) (baseChangeForm L β) g₀ h₀ =
          algebraMap k L (pluckerCoeff α β g₀ h₀) := by
      intro α β
      rw [pluckerCoeff_explicit, pluckerCoeff_explicit, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcons : ∀ (E : Type u) [Field E],
          Matrix.vecCons (Pi.single (h₀ j) (1 : E) : Fin n → E)
            (fun i : Fin r => (Pi.single (g₀ i) (1 : E) : Fin n → E)) =
          (fun i : Fin (r + 1) =>
            Pi.single ((Fin.cons (h₀ j) g₀ : Fin (r + 1) → Fin n) i) (1 : E)) := by
        intro E _; ext i a; refine Fin.cases rfl (fun _ => rfl) i
      rw [hcons L, hcons k, baseChangeForm_stdBasis, baseChangeForm_stdBasis]
      simp [map_mul, map_pow]
    rw [hcoeff_map, hcoeff_map, hcoeff_map, hcoeff_map, ← map_add] at hpl_L
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (b₀ ^ 2 - 4 * a₀ * c₀) zero_lt_two
    have hsq : (2 * algebraMap k L a₀ * t + algebraMap k L b₀) ^ 2 =
        (algebraMap k L δ) ^ 2 := by
      have hδL : (algebraMap k L δ) ^ 2 =
          (algebraMap k L b₀) ^ 2 - 4 * algebraMap k L a₀ * algebraMap k L c₀ := by
        rw [← map_pow, hδ]; simp [map_sub, map_mul, map_pow, map_ofNat]
      rw [hδL]
      linear_combination (4 * algebraMap k L a₀) * hpl_L
    have h2a_ne : 2 * a₀ ≠ 0 := mul_ne_zero h2 ha₀_ne
    have h2aL_ne : 2 * algebraMap k L a₀ ≠ 0 := by
      have : algebraMap k L (2 * a₀) ≠ 0 :=
        (map_ne_zero_iff (algebraMap k L) (algebraMap k L).injective).mpr h2a_ne
      rwa [map_mul, map_ofNat] at this
    have ht_in_k : ∃ u₀ : k, t = algebraMap k L u₀ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · refine ⟨(δ - b₀) * (2 * a₀)⁻¹, ?_⟩
        rw [map_mul, map_sub, map_inv₀, map_mul, map_ofNat]
        apply mul_left_cancel₀ h2aL_ne
        calc (2 * algebraMap k L a₀) * t
            = algebraMap k L δ - algebraMap k L b₀ := eq_sub_of_add_eq hpos
          _ = (2 * algebraMap k L a₀) *
                ((algebraMap k L δ - algebraMap k L b₀) * (2 * algebraMap k L a₀)⁻¹) := by
                rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2aL_ne, mul_one]
      · refine ⟨(-δ - b₀) * (2 * a₀)⁻¹, ?_⟩
        rw [map_mul, map_sub, map_neg, map_inv₀, map_mul, map_ofNat]
        apply mul_left_cancel₀ h2aL_ne
        calc (2 * algebraMap k L a₀) * t
            = - algebraMap k L δ - algebraMap k L b₀ := eq_sub_of_add_eq hneg
          _ = (2 * algebraMap k L a₀) *
                ((- algebraMap k L δ - algebraMap k L b₀) * (2 * algebraMap k L a₀)⁻¹) := by
                rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2aL_ne, mul_one]
    obtain ⟨u₀, rfl⟩ := ht_in_k
    refine ⟨1, u₀, ?_⟩
    rw [one_smul]
    have hbc_eq : baseChangeForm L (τ₀ + u₀ • τ₁) =
        baseChangeForm L τ₀ + algebraMap k L u₀ • baseChangeForm L τ₁ := by
      rw [baseChangeForm_add, baseChangeForm_smul]
    rw [← hbc_eq] at hvol
    exact (isVolumeForm_iff_of_ringHom (algebraMap k L)
      (τ₀ + u₀ • τ₁) (baseChangeForm L (τ₀ + u₀ • τ₁))
      (fun f => baseChangeForm_stdBasis L (τ₀ + u₀ • τ₁) f)).mp hvol

/-- Generic contraction linear independence: if every nonzero `τ ∈ T` is effective over `k`
(`k` infinite), then `ι_x τ₀_K` and `ι_x τ₁_K` are linearly independent over
`K = AlgebraicClosure (FractionRing (MvPolynomial (Fin n) k))`. -/
private theorem generic_contraction_linearIndependent
    {k : Type u} [Field k] [IsAlgClosed k]
    {n l : ℕ} (hl : 1 ≤ l)
    (T : Submodule k ((Fin n → k) [⋀^Fin (l + 1)]→ₗ[k] k))
    (hker0 : commonContractionKer T = ⊥)
    (hsmall : Module.finrank k (FormAlgebra T) < 2 ^ (l + 1 + 1))
    (hnovol : ∀ η ∈ T, ¬ IsVolumeForm η)
    {τ₀ τ₁ : (Fin n → k) [⋀^Fin (l + 1)]→ₗ[k] k}
    (hτ₀ : τ₀ ∈ T) (hτ₁ : τ₁ ∈ T)
    (hli : ∀ a b : k, a • τ₀ + b • τ₁ = 0 → a = 0 ∧ b = 0) :
    let R := MvPolynomial (Fin n) k
    let F := FractionRing R
    let K := AlgebraicClosure F
    let x_F : Fin n → F := fun i => algebraMap R F (MvPolynomial.X i)
    let x_K : Fin n → K := fun i => algebraMap F K (x_F i)
    ∀ a b : K,
      a • ((baseChangeForm K τ₀).curryLeft x_K) +
        b • ((baseChangeForm K τ₁).curryLeft x_K) = 0 →
      a = 0 ∧ b = 0 := by
  classical
  intro R F K x_F x_K a b hab
  have hτ₀_ne : τ₀ ≠ 0 := fun h0 => one_ne_zero (hli 1 0 (by simp [h0])).1
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    apply hτ₀_ne
    ext v
    have hv0 : v 0 = 0 := funext fun i => i.elim0
    exact τ₀.map_coord_zero 0 hv0
  by_contra hnot0
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · exact Or.inr fun hb => hnot0 ⟨ha, hb⟩
    · exact Or.inl ha
  let ω₀_F : (Fin n → F) [⋀^Fin l]→ₗ[F] F := (baseChangeForm F τ₀).curryLeft x_F
  let ω₁_F : (Fin n → F) [⋀^Fin l]→ₗ[F] F := (baseChangeForm F τ₁).curryLeft x_F
  have hω_map : ∀ (τ : (Fin n → k) [⋀^Fin (l + 1)]→ₗ[k] k) (g : Fin l → Fin n),
      ((baseChangeForm K τ).curryLeft x_K) (fun r => Pi.single (g r) (1 : K)) =
        algebraMap F K (((baseChangeForm F τ).curryLeft x_F) (fun r => Pi.single (g r) (1 : F))) := by
    intro τ g
    have h1 := map_baseChangeForm (E₁ := F) (E₂ := K) (algebraMap F K)
      (fun c => (IsScalarTower.algebraMap_apply k F K c).symm) τ
      (Matrix.vecCons x_F (fun r => Pi.single (g r) (1 : F)))
    change baseChangeForm K τ (Matrix.vecCons x_K (fun r => Pi.single (g r) (1 : K))) =
      algebraMap F K (baseChangeForm F τ (Matrix.vecCons x_F (fun r => Pi.single (g r) (1 : F))))
    rw [h1]
    congr 1
    ext i j
    refine Fin.cases rfl (fun r => ?_) i
    by_cases hj : j = g r <;> simp [hj]
  have hdep_F : ∃ c d : F, (c ≠ 0 ∨ d ≠ 0) ∧ c • ω₀_F + d • ω₁_F = 0 := by
    by_cases hω₁ : ω₁_F = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hω₁]⟩
    · have hex_g : ∃ g₀ : Fin l → Fin n,
          ω₁_F (fun r => Pi.single (g₀ r) 1) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hω₁ (alternating_ext_stdBasis fun g => by rw [hall g]; rfl)
      obtain ⟨g₀, hg₀⟩ := hex_g
      have ha_ne : a ≠ 0 := by
        intro ha0
        have hb_ne : b ≠ 0 := by
          rcases hab_ne with ha | hb
          · exact absurd ha0 ha
          · exact hb
        have hev := congrFun (congrArg DFunLike.coe hab) (fun r => Pi.single (g₀ r) 1)
        simp only [ha0, zero_smul, zero_add, smul_apply, smul_eq_mul,
          zero_apply] at hev
        rw [hω_map τ₁ g₀] at hev
        have hmap_ne : algebraMap F K (ω₁_F (fun r => Pi.single (g₀ r) 1)) ≠ 0 :=
          (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr hg₀
        exact hb_ne ((mul_eq_zero.mp hev).resolve_right hmap_ne)
      let c_F : F := ω₁_F (fun r => Pi.single (g₀ r) 1)
      let d_F : F := - ω₀_F (fun r => Pi.single (g₀ r) 1)
      refine ⟨c_F, d_F, Or.inl hg₀, ?_⟩
      apply alternating_ext_stdBasis
      intro g
      simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
      apply (algebraMap F K).injective
      rw [map_zero, map_add, map_mul, map_mul]
      have hev_g := congrFun (congrArg DFunLike.coe hab) (fun r => Pi.single (g r) 1)
      have hev_g0 := congrFun (congrArg DFunLike.coe hab) (fun r => Pi.single (g₀ r) 1)
      simp only [add_apply, smul_apply, smul_eq_mul, zero_apply,
        hω_map τ₀, hω_map τ₁] at hev_g hev_g0
      dsimp [c_F, d_F]
      rw [map_neg]
      apply mul_left_cancel₀ ha_ne
      rw [mul_zero]
      linear_combination (algebraMap F K (ω₁_F (fun r => Pi.single (g₀ r) 1))) * hev_g -
        (algebraMap F K (ω₁_F (fun r => Pi.single (g r) 1))) * hev_g0
  obtain ⟨c_F, d_F, hcd_ne, hcd0⟩ := hdep_F
  obtain ⟨⟨p₁, q₁⟩, hpq₁⟩ := IsLocalization.surj (nonZeroDivisors R) c_F
  obtain ⟨⟨p₂, q₂⟩, hpq₂⟩ := IsLocalization.surj (nonZeroDivisors R) d_F
  have hq₁_ne : (q₁ : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q₁.2
  have hq₂_ne : (q₂ : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q₂.2
  have hq₁F_ne : algebraMap R F q₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hq₁_ne
  have hq₂F_ne : algebraMap R F q₂ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hq₂_ne
  let P : R := p₁ * q₂
  let Q : R := p₂ * q₁
  have hPQ_ne : P ≠ 0 ∨ Q ≠ 0 := by
    rcases hcd_ne with hc | hd
    · refine Or.inl (mul_ne_zero ?_ hq₂_ne)
      intro hp0; apply hc
      have : c_F * algebraMap R F q₁ = 0 := by rw [hpq₁, hp0, map_zero]
      exact (mul_eq_zero.mp this).resolve_right hq₁F_ne
    · refine Or.inr (mul_ne_zero ?_ hq₁_ne)
      intro hp0; apply hd
      have : d_F * algebraMap R F q₂ = 0 := by rw [hpq₂, hp0, map_zero]
      exact (mul_eq_zero.mp this).resolve_right hq₂F_ne
  let linPoly (τ : (Fin n → k) [⋀^Fin (l + 1)]→ₗ[k] k) (g : Fin l → Fin n) : R :=
    ∑ i : Fin n,
      MvPolynomial.C (τ (Matrix.vecCons (Pi.single i 1) (fun r => Pi.single (g r) 1))) *
        MvPolynomial.X i
  have hω_poly : ∀ (τ : (Fin n → k) [⋀^Fin (l + 1)]→ₗ[k] k) (g : Fin l → Fin n),
      ((baseChangeForm F τ).curryLeft x_F) (fun r => Pi.single (g r) 1) =
        algebraMap R F (linPoly τ g) := by
    intro τ g
    have hx_sum : x_F = ∑ i : Fin n, x_F i • (Pi.single i (1 : F) : Fin n → F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change baseChangeForm F τ (Matrix.vecCons x_F (fun r => Pi.single (g r) 1)) = _
    have hupd : Matrix.vecCons x_F (fun r => Pi.single (g r) (1 : F)) =
        Function.update (Matrix.vecCons 0 (fun r => Pi.single (g r) (1 : F))) 0
          (∑ i : Fin n, x_F i • (Pi.single i (1 : F) : Fin n → F)) := by
      ext r a; refine Fin.cases (by rw [Function.update_self, ← hx_sum]; rfl) (fun _ => rfl) r
    rw [hupd, (baseChangeForm F τ).map_update_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(baseChangeForm F τ).map_update_smul, smul_eq_mul, map_mul]
    have hcons_eq : Function.update (Matrix.vecCons (0 : Fin n → F) (fun r => Pi.single (g r) 1)) 0
        (Pi.single i (1 : F)) =
        (fun r : Fin (l + 1) =>
          Pi.single ((Fin.cons i g : Fin (l + 1) → Fin n) r) (1 : F)) := by
      ext r a; refine Fin.cases (by simp) (fun _ => rfl) r
    have hcons_k : Matrix.vecCons (Pi.single i (1 : k) : Fin n → k)
        (fun r => Pi.single (g r) (1 : k)) =
        (fun r : Fin (l + 1) =>
          Pi.single ((Fin.cons i g : Fin (l + 1) → Fin n) r) (1 : k)) := by
      ext r a; refine Fin.cases rfl (fun _ => rfl) r
    rw [hcons_eq, baseChangeForm_stdBasis, hcons_k]
    have hC : algebraMap R F
          (MvPolynomial.C (τ (fun r => Pi.single ((Fin.cons i g : Fin (l + 1) → Fin n) r) 1))) =
        algebraMap k F (τ (fun r => Pi.single ((Fin.cons i g : Fin (l + 1) → Fin n) r) 1)) :=
      (IsScalarTower.algebraMap_apply k R F _).symm
    rw [hC]; dsimp [x_F]; ring
  have hpoly_eq : ∀ g : Fin l → Fin n, P * linPoly τ₀ g + Q * linPoly τ₁ g = 0 := by
    intro g
    apply IsFractionRing.injective R F
    rw [map_zero, map_add, map_mul, map_mul]
    have hev := congrFun (congrArg DFunLike.coe hcd0) (fun r => Pi.single (g r) 1)
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply,
      ω₀_F, ω₁_F, hω_poly τ₀ g, hω_poly τ₁ g] at hev
    dsimp [P, Q]
    rw [map_mul, map_mul, ← hpq₁, ← hpq₂]
    linear_combination (algebraMap R F q₁ * algebraMap R F q₂) * hev
  let i0 : Fin n := ⟨0, hn_pos⟩
  have hX0_ne : (MvPolynomial.X i0 : R) ≠ 0 := MvPolynomial.X_ne_zero i0
  have hex_v : ∃ v : Fin n → k,
      v ≠ 0 ∧ (MvPolynomial.eval v P ≠ 0 ∨ MvPolynomial.eval v Q ≠ 0) := by
    rcases hPQ_ne with hP | hQ
    · have hprod_ne : MvPolynomial.X i0 * P ≠ 0 := mul_ne_zero hX0_ne hP
      have hnot_all : ¬ ∀ v : Fin n → k, MvPolynomial.eval v (MvPolynomial.X i0 * P) = 0 := by
        intro hall
        apply hprod_ne
        exact MvPolynomial.funext fun v => by rw [hall v, map_zero]
      push Not at hnot_all
      obtain ⟨v, hv⟩ := hnot_all
      rw [map_mul, MvPolynomial.eval_X] at hv
      refine ⟨v, ?_, Or.inl (right_ne_zero_of_mul hv)⟩
      intro hv0; apply left_ne_zero_of_mul hv; rw [hv0]; rfl
    · have hprod_ne : MvPolynomial.X i0 * Q ≠ 0 := mul_ne_zero hX0_ne hQ
      have hnot_all : ¬ ∀ v : Fin n → k, MvPolynomial.eval v (MvPolynomial.X i0 * Q) = 0 := by
        intro hall
        apply hprod_ne
        exact MvPolynomial.funext fun v => by rw [hall v, map_zero]
      push Not at hnot_all
      obtain ⟨v, hv⟩ := hnot_all
      rw [map_mul, MvPolynomial.eval_X] at hv
      refine ⟨v, ?_, Or.inr (right_ne_zero_of_mul hv)⟩
      intro hv0; apply left_ne_zero_of_mul hv; rw [hv0]; rfl
  obtain ⟨v, hv_ne, hvPQ⟩ := hex_v
  let a_k : k := MvPolynomial.eval v P
  let b_k : k := MvPolynomial.eval v Q
  let τ : (Fin n → k) [⋀^Fin (l + 1)]→ₗ[k] k := a_k • τ₀ + b_k • τ₁
  have hτT : τ ∈ T := T.add_mem (T.smul_mem a_k hτ₀) (T.smul_mem b_k hτ₁)
  have hτ_ne : τ ≠ 0 := by
    intro h0
    have ⟨ha0, hb0⟩ := hli a_k b_k h0
    rcases hvPQ with h | h <;> exact h (by assumption)
  have heval_lin : ∀ (η : (Fin n → k) [⋀^Fin (l + 1)]→ₗ[k] k) (g : Fin l → Fin n),
      MvPolynomial.eval v (linPoly η g) =
        (η.curryLeft v) (fun r => Pi.single (g r) 1) := by
    intro η g
    simp only [linPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hv_sum : v = ∑ i : Fin n, v i • (Pi.single i (1 : k) : Fin n → k) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change _ = η (Matrix.vecCons v (fun r => Pi.single (g r) 1))
    have hupd : Matrix.vecCons v (fun r => Pi.single (g r) (1 : k)) =
        Function.update (Matrix.vecCons 0 (fun r => Pi.single (g r) (1 : k))) 0
          (∑ i : Fin n, v i • (Pi.single i (1 : k) : Fin n → k)) := by
      ext r a; refine Fin.cases (by rw [Function.update_self, ← hv_sum]; rfl) (fun _ => rfl) r
    rw [hupd, η.map_update_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [η.map_update_smul, smul_eq_mul]
    have hc : Function.update (Matrix.vecCons (0 : Fin n → k) (fun r => Pi.single (g r) 1)) 0
        (Pi.single i 1) =
        Matrix.vecCons (Pi.single i 1) (fun r => Pi.single (g r) 1) := by
      ext r a; refine Fin.cases (by simp) (fun _ => rfl) r
    rw [hc, mul_comm]
  have hv_ker : v ∈ contractionKer τ := by
    rw [mem_contractionKer_iff_curryLeft]
    apply alternating_ext_stdBasis
    intro g
    have hev := congrArg (MvPolynomial.eval v) (hpoly_eq g)
    simp only [map_add, map_mul, map_zero, heval_lin] at hev
    simpa [τ, a_k, b_k] using hev
  have hbot := contractionKer_eq_bot_of_no_volume (by omega) T hker0 hsmall hnovol hτT hτ_ne
  rw [hbot, Submodule.mem_bot] at hv_ker
  exact hv_ne hv_ker

end PluckerAndBaseChange

/-! ### Derivations on Function Fields, Quadratic Extensions, and Inductive Step (`s ≥ 4`) -/

section DerivationsAndInduction

universe u

/-- Ring homomorphism `(p ↦ ⟨p, ∂_i p⟩)` from `MvPolynomial (Fin n) k` into the dual-number
algebra `QuadraticAlgebra F 0 0` over `F = FractionRing (MvPolynomial (Fin n) k)`. -/
private noncomputable def pderivDualBaseHom {k : Type u} [Field k] {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) k →+*
      QuadraticAlgebra (FractionRing (MvPolynomial (Fin n) k)) 0 0 where
  toFun p :=
    ⟨algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p,
      algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
        (MvPolynomial.pderiv i p)⟩
  map_one' := by
    ext
    · change algebraMap _ _ 1 = 1; exact map_one _
    · change algebraMap _ _ (MvPolynomial.pderiv i 1) = 0
      rw [Derivation.map_one_eq_zero, map_zero]
  map_mul' p q := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]; ring
  map_zero' := by
    ext
    · change algebraMap _ _ 0 = 0; exact map_zero _
    · change algebraMap _ _ (MvPolynomial.pderiv i 0) = 0; simp
  map_add' p q := by ext <;> simp

private theorem pderivDualBaseHom_isUnit {k : Type u} [Field k] {n : ℕ} (i : Fin n)
    (y : nonZeroDivisors (MvPolynomial (Fin n) k)) :
    IsUnit (pderivDualBaseHom i (y : MvPolynomial (Fin n) k)) := by
  have hy_ne : (y : MvPolynomial (Fin n) k) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
  have ha_ne : algebraMap (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k)) (y : MvPolynomial (Fin n) k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k)))).mpr hy_ne
  set a : FractionRing (MvPolynomial (Fin n) k) :=
    algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
      (y : MvPolynomial (Fin n) k)
  set b : FractionRing (MvPolynomial (Fin n) k) :=
    algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
      (MvPolynomial.pderiv i (y : MvPolynomial (Fin n) k))
  refine ⟨⟨⟨a, b⟩, ⟨a⁻¹, - (b * a⁻¹ * a⁻¹)⟩, ?_, ?_⟩, rfl⟩
  · ext
    · change a * a⁻¹ + 0 * b * -(b * a⁻¹ * a⁻¹) = 1
      simp [mul_inv_cancel₀ ha_ne]
    · change a * -(b * a⁻¹ * a⁻¹) + b * a⁻¹ + 0 * b * -(b * a⁻¹ * a⁻¹) = 0
      have : a * -(b * a⁻¹ * a⁻¹) = - (b * a⁻¹) := by
        calc a * -(b * a⁻¹ * a⁻¹) = - ((a * a⁻¹) * (b * a⁻¹)) := by ring
          _ = - (1 * (b * a⁻¹)) := by rw [mul_inv_cancel₀ ha_ne]
          _ = - (b * a⁻¹) := by ring
      rw [this]; ring
  · ext
    · change a⁻¹ * a + 0 * -(b * a⁻¹ * a⁻¹) * b = 1
      simp [inv_mul_cancel₀ ha_ne]
    · change a⁻¹ * b + -(b * a⁻¹ * a⁻¹) * a + 0 * -(b * a⁻¹ * a⁻¹) * b = 0
      have : -(b * a⁻¹ * a⁻¹) * a = - (a⁻¹ * b) := by
        calc -(b * a⁻¹ * a⁻¹) * a = - ((a⁻¹ * a) * (a⁻¹ * b)) := by ring
          _ = - (1 * (a⁻¹ * b)) := by rw [inv_mul_cancel₀ ha_ne]
          _ = - (a⁻¹ * b) := by ring
      rw [this]; ring

/-- Ring homomorphism lifting `algebraMap R F` and `MvPolynomial.pderiv i` into the dual-number
algebra `QuadraticAlgebra F 0 0` over `F = FractionRing (MvPolynomial (Fin n) k)`. -/
private noncomputable def pderivDualHom {k : Type u} [Field k] {n : ℕ} (i : Fin n) :
    FractionRing (MvPolynomial (Fin n) k) →+*
      QuadraticAlgebra (FractionRing (MvPolynomial (Fin n) k)) 0 0 :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) k))
    (pderivDualBaseHom_isUnit i)

private theorem pderivDualHom_algebraMap {k : Type u} [Field k] {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) k) :
    pderivDualHom i (algebraMap (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k)) p) = pderivDualBaseHom i p :=
  IsLocalization.lift_eq (pderivDualBaseHom_isUnit i) p

private theorem pderivDualHom_re {k : Type u} [Field k] {n : ℕ} (i : Fin n)
    (z : FractionRing (MvPolynomial (Fin n) k)) :
    (pderivDualHom i z).re = z := by
  let reHom : QuadraticAlgebra (FractionRing (MvPolynomial (Fin n) k)) 0 0 →+*
      FractionRing (MvPolynomial (Fin n) k) :=
    { toFun := fun w => w.re
      map_one' := rfl
      map_mul' := fun u v => by simp
      map_zero' := rfl
      map_add' := fun u v => rfl }
  have heq : reHom.comp (pderivDualHom i) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin n) k))
    apply RingHom.ext
    intro p
    change (pderivDualHom i (algebraMap _ _ p)).re = algebraMap _ _ p
    rw [pderivDualHom_algebraMap]
    rfl
  exact RingHom.congr_fun heq z

/-- Partial coordinate derivation `∂ / ∂X_i` on `F = FractionRing (MvPolynomial (Fin n) k)`. -/
private noncomputable def pderivF {k : Type u} [Field k] {n : ℕ} (i : Fin n) :
    Derivation k (FractionRing (MvPolynomial (Fin n) k))
      (FractionRing (MvPolynomial (Fin n) k)) where
  toFun z := (pderivDualHom i z).im
  map_add' z w := by
    change (pderivDualHom i (z + w)).im = (pderivDualHom i z).im + (pderivDualHom i w).im
    rw [map_add]; rfl
  map_smul' c z := by
    have hcz : c • z =
        algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
          (MvPolynomial.C c) * z := by
      rw [Algebra.smul_def,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k)
          (FractionRing (MvPolynomial (Fin n) k)) c]
      rfl
    have hC : pderivDualHom i
          (algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))
            (MvPolynomial.C c)) =
        ⟨algebraMap k (FractionRing (MvPolynomial (Fin n) k)) c, 0⟩ := by
      rw [pderivDualHom_algebraMap]
      ext
      · exact (IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k)
          (FractionRing (MvPolynomial (Fin n) k)) c).symm
      · change algebraMap _ _ (MvPolynomial.pderiv i (algebraMap k (MvPolynomial (Fin n) k) c)) = 0
        rw [Derivation.map_algebraMap, map_zero]
    change (pderivDualHom i (c • z)).im = c • (pderivDualHom i z).im
    rw [hcz, map_mul, hC]
    simp [Algebra.smul_def]
  map_one_eq_zero' := by
    change (pderivDualHom i 1).im = 0
    rw [map_one]; rfl
  leibniz' u v := by
    change (pderivDualHom i (u * v)).im =
      u • (pderivDualHom i v).im + v • (pderivDualHom i u).im
    rw [map_mul]
    simp [pderivDualHom_re, smul_eq_mul]
    ring

private theorem pderivF_apply_X {k : Type u} [Field k] {n : ℕ} (i j : Fin n) :
    pderivF i (algebraMap (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k)) (MvPolynomial.X j)) =
      if i = j then 1 else 0 := by
  change (pderivDualHom i (algebraMap _ _ (MvPolynomial.X j))).im = _
  rw [pderivDualHom_algebraMap]
  change algebraMap _ _ (MvPolynomial.pderiv i (MvPolynomial.X j)) = _
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]

/-- Extension of a `k`-derivation `D` on `F` to the quadratic extension
`QuadraticAlgebra F Δ 0` (`ω² = Δ`) when `2 ≠ 0` and `Δ ≠ 0`, via `D(ω) = D(Δ) / (2 ω) =
(D(Δ) / (2 Δ)) ω`. -/
private noncomputable def pderivQuad {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]
    {Δ : F} (h2F : (2 : F) ≠ 0) (hΔ : Δ ≠ 0) (D : Derivation k F F) :
    Derivation k (QuadraticAlgebra F Δ 0) (QuadraticAlgebra F Δ 0) where
  toFun z := ⟨D z.re, D z.im + z.im * D Δ * (2 * Δ)⁻¹⟩
  map_add' z w := by
    ext
    · simp [map_add]
    · simp [map_add]; ring
  map_smul' c z := by
    ext
    · change D (c • z.re) = c • D z.re
      exact D.map_smul c z.re
    · change D (c • z.im) + (c • z.im) * D Δ * (2 * Δ)⁻¹ =
        c • (D z.im + z.im * D Δ * (2 * Δ)⁻¹)
      rw [D.map_smul]
      simp only [Algebra.smul_def]
      ring
  map_one_eq_zero' := by
    ext
    · change D 1 = 0; exact D.map_one_eq_zero
    · change D 0 + 0 * D Δ * (2 * Δ)⁻¹ = 0; simp
  leibniz' z w := by
    have h2Δ : (2 * Δ) * (2 * Δ)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero h2F hΔ)
    ext
    · change D (z.re * w.re + Δ * z.im * w.im) =
        (z * ⟨D w.re, D w.im + w.im * D Δ * (2 * Δ)⁻¹⟩ +
          w * ⟨D z.re, D z.im + z.im * D Δ * (2 * Δ)⁻¹⟩).re
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, map_add, Derivation.leibniz,
        smul_eq_mul]
      linear_combination - (z.im * w.im * D Δ) * h2Δ
    · change D (z.re * w.im + z.im * w.re + 0 * z.im * w.im) +
          (z.re * w.im + z.im * w.re + 0 * z.im * w.im) * D Δ * (2 * Δ)⁻¹ =
        (z * ⟨D w.re, D w.im + w.im * D Δ * (2 * Δ)⁻¹⟩ +
          w * ⟨D z.re, D z.im + z.im * D Δ * (2 * Δ)⁻¹⟩).im
      simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, zero_mul, add_zero,
        map_add, Derivation.leibniz, smul_eq_mul]
      ring

/-! ### Coefficient Differentiation of Alternating Forms and Generic Contraction Decomposability -/

private theorem derivation_prod {k : Type u} [Field k] {L : Type u} [CommRing L] [Algebra k L]
    (D : Derivation k L L) :
    ∀ {d : ℕ} (f : Fin d → L),
      D (∏ c : Fin d, f c) =
        ∑ c₀ : Fin d, ∏ c : Fin d, (if c = c₀ then D (f c) else f c)
  | 0, f => by simp
  | d + 1, f => by
      rw [Fin.prod_univ_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        derivation_prod D (fun c : Fin d => f c.succ), Fin.sum_univ_succ]
      have h0 : (∏ c : Fin (d + 1), (if c = 0 then D (f c) else f c)) =
          D (f 0) * ∏ c : Fin d, f c.succ := by
        rw [Fin.prod_univ_succ]
        simp [Fin.succ_ne_zero]
      have hsucc : ∀ i : Fin d,
          (∏ c : Fin (d + 1), (if c = i.succ then D (f c) else f c)) =
            f 0 * ∏ c : Fin d, (if c = i then D (f c.succ) else f c.succ) := by
        intro i
        rw [Fin.prod_univ_succ]
        simp [(Fin.succ_ne_zero i).symm, Fin.succ_inj]
      rw [h0]
      simp_rw [hsucc, ← Finset.mul_sum]
      ring

private theorem derivation_det {k : Type u} [Field k] {L : Type u} [CommRing L] [Algebra k L]
    (D : Derivation k L L) {d : ℕ} (M : Matrix (Fin d) (Fin d) L) :
    D M.det =
      ∑ c₀ : Fin d,
        (Matrix.of fun r c : Fin d => if c = c₀ then D (M r c) else M r c).det := by
  simp only [Matrix.det_apply, Units.smul_def, map_sum, map_zsmul, derivation_prod,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  rfl

private def derivDual {k : Type u} [Field k] {L : Type u} [CommRing L] [Algebra k L] {n : ℕ}
    (D : Derivation k L L) (ξ : (Fin n → L) →ₗ[L] L) : (Fin n → L) →ₗ[L] L :=
  ∑ i : Fin n,
    D (ξ (Pi.single i 1)) • LinearMap.proj (R := L) (φ := fun _ : Fin n => L) i

private theorem derivDual_stdBasis {k : Type u} [Field k] {L : Type u} [CommRing L] [Algebra k L]
    {n : ℕ} (D : Derivation k L L) (ξ : (Fin n → L) →ₗ[L] L) (j : Fin n) :
    derivDual D ξ (Pi.single j 1) = D (ξ (Pi.single j 1)) := by
  classical
  simp only [derivDual, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

private noncomputable def derivForm {k : Type u} [Field k] {L : Type u} [CommRing L] [Algebra k L]
    {n d : ℕ} (D : Derivation k L L) (ω : (Fin n → L) [⋀^Fin d]→ₗ[L] L) :
    (Fin n → L) [⋀^Fin d]→ₗ[L] L :=
  { ∑ f : Fin d → Fin n,
      D (ω (fun r => Pi.single (f r) 1)) • monomMultilinear L f with
    toFun := fun v =>
      (∑ f : Fin d → Fin n,
        D (ω (fun r => Pi.single (f r) 1)) • monomMultilinear L f) v
    map_eq_zero_of_eq' := fun v i j hv hij => by
      classical
      simp only [sum_apply, smul_apply, monomMultilinear,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        LinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_involution (fun f _ => f ∘ Equiv.swap i j) ?_ ?_
        (fun _ _ => Finset.mem_univ _) ?_
      · intro f _
        have hprod : (∏ r : Fin d, v r (f (Equiv.swap i j r))) = ∏ r : Fin d, v r (f r) := by
          rw [← Equiv.prod_comp (Equiv.swap i j) (fun r => v r (f (Equiv.swap i j r)))]
          refine Finset.prod_congr rfl fun r _ => ?_
          simp only [Equiv.swap_apply_self]
          by_cases hri : r = i
          · subst hri; simp [hv]
          · by_cases hrj : r = j
            · subst hrj; simp [hv]
            · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
        have hswap : ω (fun r => Pi.single (f (Equiv.swap i j r)) 1) =
            - ω (fun r => Pi.single (f r) 1) :=
          ω.map_swap (fun r => Pi.single (f r) 1) hij
        dsimp only [Function.comp_apply]
        rw [hprod, hswap, map_neg, neg_mul, add_neg_cancel]
      · intro f _ hne hfix
        have hfij : f i = f j := by
          have := congrFun hfix j
          simpa [Equiv.swap_apply_right] using this
        have h0 : ω (fun r => Pi.single (f r) 1) = 0 :=
          ω.map_eq_zero_of_eq _ (by simp [hfij]) hij
        exact absurd (by rw [h0, map_zero, zero_mul]) hne
      · intro f _
        ext r; simp }

private theorem derivForm_stdBasis {k : Type u} [Field k] {L : Type u} [CommRing L] [Algebra k L]
    {n d : ℕ} (D : Derivation k L L) (ω : (Fin n → L) [⋀^Fin d]→ₗ[L] L)
    (g : Fin d → Fin n) :
    derivForm D ω (fun r => Pi.single (g r) 1) = D (ω (fun r => Pi.single (g r) 1)) := by
  classical
  change (∑ f : Fin d → Fin n,
      D (ω (fun r => Pi.single (f r) 1)) • monomMultilinear L f)
      (fun r => Pi.single (g r) 1) = _
  simp only [sum_apply, smul_apply, monomMultilinear,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single g]
  · have h1 : (∏ r : Fin d, (Pi.single (g r) (1 : L) : Fin n → L) (g r)) = 1 := by
      apply Finset.prod_eq_one; intro r _; simp
    rw [h1, mul_one]
  · intro f _ hfg
    have hex : ∃ r : Fin d, f r ≠ g r := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    have h0 : (∏ r : Fin d, (Pi.single (g r) (1 : L) : Fin n → L) (f r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ g) h

private theorem derivForm_wedgeLinearForms {k : Type u} [Field k]
    {L : Type u} [Field L] [Algebra k L] {n d : ℕ}
    (D : Derivation k L L) (φ : Fin d → ((Fin n → L) →ₗ[L] L)) :
    derivForm D (wedgeLinearForms φ) =
      ∑ c₀ : Fin d,
        wedgeLinearForms (fun c => if c = c₀ then derivDual D (φ c) else φ c) := by
  classical
  apply alternating_ext_stdBasis
  intro g
  rw [derivForm_stdBasis]
  change D (Matrix.of fun r c : Fin d => φ c (Pi.single (g r) 1)).det =
    (∑ c₀ : Fin d,
      wedgeLinearForms (fun c => if c = c₀ then derivDual D (φ c) else φ c))
      (fun r => Pi.single (g r) 1)
  rw [derivation_det]
  have hsum_apply : ∀ (s : Finset (Fin d))
      (F_s : Fin d → ((Fin n → L) [⋀^Fin d]→ₗ[L] L)) (w : Fin d → (Fin n → L)),
      (∑ c₀ ∈ s, F_s c₀) w = ∑ c₀ ∈ s, F_s c₀ w := by
    intro s F_s w
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  change (Matrix.of fun r c : Fin d =>
      if c = c₀ then D (φ c (Pi.single (g r) 1)) else φ c (Pi.single (g r) 1)).det =
    (Matrix.of fun r c : Fin d =>
      (if c = c₀ then derivDual D (φ c) else φ c) (Pi.single (g r) 1)).det
  congr 1
  ext r c
  by_cases hc : c = c₀
  · subst hc; simp [derivDual_stdBasis]
  · simp [hc]

/-- Core geometric proposition for `s = m + 3 ≥ 4` (`l = m + 2 ≥ 3`): if `τ = τ₀_L + t • τ₁_L`
on `Fin n → L` has decomposable generic contraction `ι_x τ` where coordinate derivations
`∂_i` satisfy `∂_i (x_j) = δ_{ij}`, then `τ` itself is a decomposable volume form over `L`. -/
private theorem isVolumeForm_of_generic_contraction
    {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]
    {n m : ℕ} (hm : 1 ≤ m)
    (τ₀ τ₁ : (Fin n → k) [⋀^Fin (m + 3)]→ₗ[k] k)
    (x : Fin n → L) (t : L)
    (dL : Fin n → Derivation k L L)
    (hdx : ∀ i j : Fin n, dL i (x j) = if i = j then 1 else 0)
    (hvol : IsVolumeForm ((baseChangeForm L τ₀ + t • baseChangeForm L τ₁).curryLeft x)) :
    IsVolumeForm (baseChangeForm L τ₀ + t • baseChangeForm L τ₁) := by
  classical
  set τ : (Fin n → L) [⋀^Fin (m + 3)]→ₗ[L] L :=
    baseChangeForm L τ₀ + t • baseChangeForm L τ₁
  rcases hvol with ⟨hα_ne, φ, hφ⟩
  set Z : Submodule L (Fin n → L) := contractionKer (wedgeLinearForms φ)
  have hα_w_ne : wedgeLinearForms φ ≠ 0 := hφ ▸ hα_ne
  obtain ⟨hLφ_surj, hLφ_ker⟩ := wedgeLinearForms_pi_surj_and_ker φ hα_w_ne
  let L_φ : (Fin n → L) →ₗ[L] (Fin (m + 2) → L) := LinearMap.pi φ
  have hLφ_ker' : LinearMap.ker L_φ = Z := hLφ_ker
  have hmem_Z_iff : ∀ u : Fin n → L, u ∈ Z ↔ ∀ c : Fin (m + 2), φ c u = 0 := by
    intro u
    rw [← hLφ_ker', LinearMap.mem_ker]
    exact ⟨fun h c => congrFun h c, fun h => funext h⟩
  let dt : (Fin n → L) →ₗ[L] L :=
    ∑ i : Fin n, dL i t • LinearMap.proj (R := L) (φ := fun _ : Fin n => L) i
  have hdt_apply : ∀ y : Fin n → L, dt y = ∑ i : Fin n, y i * dL i t := by
    intro y
    simp only [dt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcur_expand : ∀ (η : (Fin n → k) [⋀^Fin (m + 3)]→ₗ[k] k) (u : Fin n → L)
      (g : Fin (m + 2) → Fin n),
      ((baseChangeForm L η).curryLeft u) (fun r => Pi.single (g r) 1) =
        ∑ i : Fin n, u i *
          algebraMap k L
            (η (fun r => Pi.single ((Fin.cons i g : Fin (m + 3) → Fin n) r) 1)) := by
    intro η u g
    have hu_sum : u = ∑ i : Fin n, u i • (Pi.single i (1 : L) : Fin n → L) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change baseChangeForm L η (Matrix.vecCons u (fun r => Pi.single (g r) 1)) = _
    have hupd : Matrix.vecCons u (fun r => Pi.single (g r) (1 : L)) =
        Function.update (Matrix.vecCons 0 (fun r => Pi.single (g r) (1 : L))) 0
          (∑ i : Fin n, u i • (Pi.single i (1 : L) : Fin n → L)) := by
      ext r a; refine Fin.cases (by rw [Function.update_self, ← hu_sum]; rfl) (fun _ => rfl) r
    rw [hupd, (baseChangeForm L η).map_update_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(baseChangeForm L η).map_update_smul, smul_eq_mul]
    have hcons : Function.update (Matrix.vecCons (0 : Fin n → L) (fun r => Pi.single (g r) 1)) 0
        (Pi.single i (1 : L)) =
        (fun r : Fin (m + 3) =>
          Pi.single ((Fin.cons i g : Fin (m + 3) → Fin n) r) (1 : L)) := by
      ext r a; refine Fin.cases (by simp) (fun _ => rfl) r
    rw [hcons, baseChangeForm_stdBasis]
  have hderiv_cur : ∀ y ∈ LinearMap.ker dt,
      derivForm (∑ i : Fin n, y i • dL i) (τ.curryLeft x) = τ.curryLeft y := by
    intro y hy
    set Dy : Derivation k L L := ∑ i : Fin n, y i • dL i
    have hDy_apply : ∀ a : L, Dy a = ∑ i : Fin n, y i * dL i a := by
      intro a
      have hsum : ∀ (s : Finset (Fin n)),
          (∑ i ∈ s, y i • dL i) a = ∑ i ∈ s, y i * dL i a := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, smul_apply, smul_eq_mul, ih]
      exact hsum Finset.univ
    have hDy_t : Dy t = 0 := by
      rw [hDy_apply, ← hdt_apply]; exact hy
    have hDy_x : ∀ j : Fin n, Dy (x j) = y j := by
      intro j
      rw [hDy_apply, Finset.sum_eq_single j]
      · simp [hdx j j]
      · intro i _ hij; simp [hdx i j, hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    apply alternating_ext_stdBasis
    intro g
    rw [derivForm_stdBasis]
    have hexp_u : ∀ u : Fin n → L,
        (τ.curryLeft u) (fun r => Pi.single (g r) 1) =
          (∑ i : Fin n, u i *
            algebraMap k L
              (τ₀ (fun r => Pi.single ((Fin.cons i g : Fin (m + 3) → Fin n) r) 1))) +
          t * (∑ i : Fin n, u i *
            algebraMap k L
              (τ₁ (fun r => Pi.single ((Fin.cons i g : Fin (m + 3) → Fin n) r) 1))) := by
      intro u
      change ((baseChangeForm L τ₀).curryLeft u + t • (baseChangeForm L τ₁).curryLeft u)
          (fun r => Pi.single (g r) 1) = _
      rw [add_apply, smul_apply, smul_eq_mul, hcur_expand τ₀ u g, hcur_expand τ₁ u g]
    rw [hexp_u x, hexp_u y, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDy_t,
      mul_zero, add_zero]
    have hsum_d : ∀ c : Fin n → k,
        Dy (∑ i : Fin n, x i * algebraMap k L (c i)) =
          ∑ i : Fin n, y i * algebraMap k L (c i) := by
      intro c
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_algebraMap,
        mul_zero, zero_add, hDy_x i, mul_comm]
    rw [hsum_d, hsum_d]
  have hsum_apply : ∀ (s : Finset (Fin (m + 2)))
      (F_s : Fin (m + 2) → ((Fin n → L) [⋀^Fin (m + 2)]→ₗ[L] L))
      (w : Fin (m + 2) → (Fin n → L)),
      (∑ c₀ ∈ s, F_s c₀) w = ∑ c₀ ∈ s, F_s c₀ w := by
    intro s F_s w
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  have hker_dt_vanish : ∀ y ∈ LinearMap.ker dt, ∀ z₀ ∈ Z, ∀ z₁ ∈ Z,
      ∀ u : Fin m → (Fin n → L),
        τ (Matrix.vecCons y (Matrix.vecCons z₀ (Matrix.vecCons z₁ u))) = 0 := by
    intro y hy z₀ hz₀ z₁ hz₁ u
    set Dy : Derivation k L L := ∑ i : Fin n, y i • dL i
    have hlhs : τ (Matrix.vecCons y (Matrix.vecCons z₀ (Matrix.vecCons z₁ u))) =
        (derivForm Dy (wedgeLinearForms φ)) (Matrix.vecCons z₀ (Matrix.vecCons z₁ u)) := by
      rw [← hφ, hderiv_cur y hy]; rfl
    rw [hlhs, derivForm_wedgeLinearForms, hsum_apply]
    apply Finset.sum_eq_zero
    intro c₀ _
    let φ' : Fin (m + 2) → ((Fin n → L) →ₗ[L] L) :=
      fun c => if c = c₀ then derivDual Dy (φ c) else φ c
    set w : Fin (m + 2) → (Fin n → L) := Matrix.vecCons z₀ (Matrix.vecCons z₁ u)
    change (wedgeLinearForms φ') w = 0
    have hrow0_zero_vanish : ∀ w' : Fin (m + 2) → (Fin n → L),
        (∀ c : Fin (m + 2), φ' c (w' 0) = 0) → (wedgeLinearForms φ') w' = 0 := by
      intro w' hw'0
      change (Matrix.of fun r c : Fin (m + 2) => φ' c (w' r)).det = 0
      rw [Matrix.det_succ_row_zero]
      apply Finset.sum_eq_zero
      intro c _
      have h0c : (Matrix.of fun r c : Fin (m + 2) => φ' c (w' r)) 0 c = 0 := hw'0 c
      rw [h0c, mul_zero, zero_mul]
    have hz₀_c : ∀ c : Fin (m + 2), c ≠ c₀ → φ' c z₀ = 0 := by
      intro c hc; simp [φ', hc, (hmem_Z_iff z₀).mp hz₀ c]
    have hz₁_c : ∀ c : Fin (m + 2), c ≠ c₀ → φ' c z₁ = 0 := by
      intro c hc; simp [φ', hc, (hmem_Z_iff z₁).mp hz₁ c]
    by_cases ha0 : φ' c₀ z₀ = 0
    · apply hrow0_zero_vanish w
      intro c
      by_cases hc : c = c₀
      · subst hc; exact ha0
      · exact hz₀_c c hc
    · let lam : L := φ' c₀ z₁ * (φ' c₀ z₀)⁻¹
      let z₁' : Fin n → L := z₁ - lam • z₀
      have hz₁'_all : ∀ c : Fin (m + 2), φ' c z₁' = 0 := by
        intro c
        simp only [z₁', map_sub, map_smul, smul_eq_mul]
        by_cases hc : c = c₀
        · subst hc
          dsimp [lam]
          rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one, sub_self]
        · rw [hz₁_c c hc, hz₀_c c hc, mul_zero, sub_zero]
      let i0 : Fin (m + 2) := 0
      let i1 : Fin (m + 2) := (0 : Fin (m + 1)).succ
      have h01_ne : i0 ≠ i1 := (Fin.succ_ne_zero _).symm
      have hw_upd : w = Function.update (Function.update w i1 z₁') i1 (z₁' + lam • z₀) := by
        ext r a
        by_cases hr : r = i1
        · subst hr
          have : z₁' + lam • z₀ = z₁ := sub_add_cancel z₁ (lam • z₀)
          rw [Function.update_self, this]
          rfl
        · simp [Function.update_of_ne hr]
      have hsame0 : (wedgeLinearForms φ') (Function.update (Function.update w i1 z₁') i1 z₀) = 0 := by
        rw [Function.update_idem]
        exact (wedgeLinearForms φ').map_eq_zero_of_eq _ (i := i0) (j := i1)
          (by rw [Function.update_of_ne h01_ne, Function.update_self]; rfl) h01_ne
      have hfirst0 : (wedgeLinearForms φ') (Function.update w i1 z₁') = 0 := by
        let w_sw := (Function.update w i1 z₁') ∘ Equiv.swap i0 i1
        have hsw := (wedgeLinearForms φ').map_swap (Function.update w i1 z₁') h01_ne
        have hsw0 : (wedgeLinearForms φ') w_sw = 0 := by
          apply hrow0_zero_vanish w_sw
          intro c
          have hw0 : w_sw 0 = z₁' := by
            change Function.update w i1 z₁' (Equiv.swap i0 i1 i0) = z₁'
            rw [Equiv.swap_apply_left, Function.update_self]
          rw [hw0]
          exact hz₁'_all c
        rw [hsw0] at hsw
        exact neg_eq_zero.mp hsw.symm
      conv_lhs => rw [hw_upd]
      rw [(wedgeLinearForms φ').map_update_add, (wedgeLinearForms φ').map_update_smul,
        Function.update_idem, hfirst0, hsame0, smul_zero, add_zero]
  have hZ_isotropic : ∀ z₀ ∈ Z, ∀ z₁ ∈ Z, (τ.curryLeft z₀).curryLeft z₁ = 0 := by
    intro z₀ hz₀ z₁ hz₁
    set η : (Fin n → L) [⋀^Fin (m + 1)]→ₗ[L] L := (τ.curryLeft z₀).curryLeft z₁
    have hker_le : LinearMap.ker dt ≤ contractionKer η := by
      intro y hy
      rw [mem_contractionKer_iff_curryLeft]
      ext u
      change τ (Matrix.vecCons z₀ (Matrix.vecCons z₁ (Matrix.vecCons y u))) = 0
      let v₁ : Fin (m + 3) → (Fin n → L) :=
        Matrix.vecCons y (Matrix.vecCons z₀ (Matrix.vecCons z₁ u))
      let v₂ : Fin (m + 3) → (Fin n → L) :=
        Matrix.vecCons z₀ (Matrix.vecCons y (Matrix.vecCons z₁ u))
      let v₃ : Fin (m + 3) → (Fin n → L) :=
        Matrix.vecCons z₀ (Matrix.vecCons z₁ (Matrix.vecCons y u))
      have hv₁0 : τ v₁ = 0 := hker_dt_vanish y hy z₀ hz₀ z₁ hz₁ u
      let j0 : Fin (m + 3) := 0
      let j1 : Fin (m + 3) := (0 : Fin (m + 2)).succ
      let j2 : Fin (m + 3) := (0 : Fin (m + 1)).succ.succ
      have hj01 : j0 ≠ j1 := (Fin.succ_ne_zero _).symm
      have hj12 : j1 ≠ j2 := fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h).symm
      have hcomp21 : v₂ ∘ Equiv.swap j0 j1 = v₁ := by
        ext i a
        refine Fin.cases ?_ (fun p => Fin.cases ?_ (fun q => ?_) p) i
        · change v₂ (Equiv.swap j0 j1 j0) a = y a
          rw [Equiv.swap_apply_left]; rfl
        · change v₂ (Equiv.swap j0 j1 j1) a = z₀ a
          rw [Equiv.swap_apply_right]; rfl
        · have hne0 : q.succ.succ ≠ j0 := Fin.succ_ne_zero _
          have hne1 : q.succ.succ ≠ j1 := fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          rfl
      have hv₂0 : τ v₂ = 0 := by
        have hsw := τ.map_swap v₂ hj01
        rw [hcomp21, hv₁0] at hsw
        exact neg_eq_zero.mp hsw.symm
      have hcomp32 : v₃ ∘ Equiv.swap j1 j2 = v₂ := by
        ext i a
        refine Fin.cases ?_ (fun p => Fin.cases ?_ (fun q => Fin.cases ?_ (fun r => ?_) q) p) i
        · have hne1 : j0 ≠ j1 := hj01
          have hne2 : j0 ≠ j2 := (Fin.succ_ne_zero _).symm
          change v₃ (Equiv.swap j1 j2 j0) a = z₀ a
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; rfl
        · change v₃ (Equiv.swap j1 j2 j1) a = y a
          rw [Equiv.swap_apply_left]; rfl
        · change v₃ (Equiv.swap j1 j2 j2) a = z₁ a
          rw [Equiv.swap_apply_right]; rfl
        · have hne1 : r.succ.succ.succ ≠ j1 :=
            fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
          have hne2 : r.succ.succ.succ ≠ j2 :=
            fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp (Fin.succ_inj.mp h))
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rfl
      have hsw := τ.map_swap v₃ hj12
      rw [hcomp32, hv₂0] at hsw
      exact neg_eq_zero.mp hsw.symm
    ext w
    rw [zero_apply]
    let i0 : Fin (m + 1) := 0
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    by_cases hdt0 : dt (w i0) = 0
    · exact apply_eq_zero_of_mem_contractionKer η w i0 (hker_le hdt0)
    · let lam : L := dt (w i1) * (dt (w i0))⁻¹
      let w1' : Fin n → L := w i1 - lam • w i0
      have hw1'_ker : w1' ∈ LinearMap.ker dt := by
        change dt (w i1 - lam • w i0) = 0
        rw [map_sub, map_smul, smul_eq_mul]
        dsimp [lam]
        rw [mul_assoc, inv_mul_cancel₀ hdt0, mul_one, sub_self]
      have hw_upd : w = Function.update (Function.update w i1 w1') i1 (w1' + lam • w i0) := by
        ext r a
        by_cases hr : r = i1
        · subst hr
          have : w1' + lam • w i0 = w i1 := sub_add_cancel (w i1) (lam • w i0)
          rw [Function.update_self, this]
        · simp [Function.update_of_ne hr]
      have hfirst0 : η (Function.update w i1 w1') = 0 :=
        apply_eq_zero_of_mem_contractionKer η (Function.update w i1 w1') i1
          (by rw [Function.update_self]; exact hker_le hw1'_ker)
      have hsame0 : η (Function.update (Function.update w i1 w1') i1 (w i0)) = 0 := by
        rw [Function.update_idem]
        exact η.map_eq_zero_of_eq _ (i := i0) (j := i1)
          (by rw [Function.update_of_ne hi01, Function.update_self]) hi01
      conv_lhs => rw [hw_upd]
      rw [η.map_update_add, η.map_update_smul, Function.update_idem, hfirst0, hsame0,
        smul_zero, add_zero]
  have htwo_Z_zero : ∀ (v : Fin (m + 3) → (Fin n → L)) (i j : Fin (m + 3)),
      i ≠ j → v i ∈ Z → v j ∈ Z → τ v = 0 := by
    intro v i j hij hvi hvj
    have hins1 := τ.map_insertNth i (v i) (i.removeNth v)
    rw [Fin.insertNth_removeNth, Function.update_eq_self] at hins1
    rw [hins1]
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    let u := i.removeNth v
    have huj' : u j' ∈ Z := by
      change v (i.succAbove j') ∈ Z; rwa [hj']
    have hins2 := (τ.curryLeft (v i)).map_insertNth j' (u j') (j'.removeNth u)
    rw [Fin.insertNth_removeNth, Function.update_eq_self] at hins2
    change ((-1 : ℤ) ^ (i : ℕ)) • (τ.curryLeft (v i)) u = 0
    rw [hins2]
    change ((-1 : ℤ) ^ (i : ℕ)) • ((-1 : ℤ) ^ (j' : ℕ)) •
      (((τ.curryLeft (v i)).curryLeft (u j')) (j'.removeNth u)) = 0
    rw [hZ_isotropic (v i) hvi (u j') huj', zero_apply, smul_zero, smul_zero]
  obtain ⟨σ, hσ⟩ := L_φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hLφ_surj)
  have hLφ_σ : ∀ c : Fin (m + 2) → L, L_φ (σ c) = c := fun c => LinearMap.congr_fun hσ c
  let a : Fin (m + 2) → (Fin n → L) := fun j => σ (Pi.single j 1)
  have hφ_a : ∀ c j : Fin (m + 2), φ c (a j) = (Pi.single j (1 : L) : Fin (m + 2) → L) c := by
    intro c j; exact congrFun (hLφ_σ (Pi.single j 1)) c
  have hw_a_one : wedgeLinearForms φ a = 1 := by
    change (Matrix.of fun r c : Fin (m + 2) => φ c (a r)).det = 1
    rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 2)))]
    · simp [hφ_a]
    · intro π _ hπ
      have hex : ∃ c : Fin (m + 2), π c ≠ c := by
        by_contra hall; push Not at hall; exact hπ (Equiv.ext hall)
      obtain ⟨c₀, hc₀⟩ := hex
      have h0 : (∏ c : Fin (m + 2), φ c (a (π c))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c₀)
          (by rw [hφ_a]; simp [hc₀.symm])
      change Equiv.Perm.sign π • (∏ c : Fin (m + 2), φ c (a (π c))) = 0
      rw [h0, smul_zero]
    · intro h; exact absurd (Finset.mem_univ 1) h
  have hcur_af : ∀ (z : Fin n → L) (f : Fin (m + 2) → Fin (m + 2)),
      (τ.curryLeft z) (a ∘ f) = ((τ.curryLeft z) a) * (wedgeLinearForms φ) (a ∘ f) := by
    intro z f
    by_cases hf : Function.Injective f
    · let π : Equiv.Perm (Fin (m + 2)) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      have haf : a ∘ f = a ∘ π := rfl
      rw [haf, (τ.curryLeft z).map_perm, (wedgeLinearForms φ).map_perm, hw_a_one]
      simp [Units.smul_def, zsmul_eq_mul, mul_comm]
    · simp only [Function.Injective] at hf
      push Not at hf
      obtain ⟨r₁, r₂, h12, hne⟩ := hf
      have hw0 : (wedgeLinearForms φ) (a ∘ f) = 0 :=
        (wedgeLinearForms φ).map_eq_zero_of_eq (a ∘ f) (by simp [h12]) hne
      have ht0 : (τ.curryLeft z) (a ∘ f) = 0 :=
        (τ.curryLeft z).map_eq_zero_of_eq (a ∘ f) (by simp [h12]) hne
      rw [ht0, hw0, mul_zero]
  let p : (Fin n → L) →ₗ[L] (Fin n → L) := σ.comp L_φ
  have hp_sum : ∀ u : Fin n → L, p u = ∑ j : Fin (m + 2), φ j u • a j := by
    intro u
    have hLu : L_φ u = ∑ j : Fin (m + 2), φ j u • (Pi.single j (1 : L) : Fin (m + 2) → L) := by
      ext j; simp [L_φ, Finset.sum_apply, Pi.single_apply]
    change σ (L_φ u) = _
    rw [hLu, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul σ (φ j u) _
  have hsub_Z : ∀ u : Fin n → L, u - p u ∈ Z := by
    intro u
    rw [← hLφ_ker', LinearMap.mem_ker, map_sub]
    change L_φ u - L_φ (σ (L_φ u)) = 0
    rw [hLφ_σ, sub_self]
  have hp_z : ∀ z ∈ Z, p z = 0 := by
    intro z hz
    rw [← hLφ_ker', LinearMap.mem_ker] at hz
    change σ (L_φ z) = 0
    rw [hz, map_zero]
  have hp_a : ∀ j : Fin (m + 2), p (a j) = a j := by
    intro j
    change σ (L_φ (σ (Pi.single j 1))) = σ (Pi.single j 1)
    rw [hLφ_σ]
  let eval_a : ((Fin n → L) [⋀^Fin (m + 2)]→ₗ[L] L) →ₗ[L] L :=
    { toFun := fun η => η a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ : (Fin n → L) →ₗ[L] L := eval_a.comp (τ.curryLeft.comp (LinearMap.id - p))
  have hψ_z : ∀ z ∈ Z, ψ z = (τ.curryLeft z) a := by
    intro z hz
    change (τ.curryLeft (z - p z)) a = _
    rw [hp_z z hz, sub_zero]
  have hψ_a : ∀ j : Fin (m + 2), ψ (a j) = 0 := by
    intro j
    change (τ.curryLeft (a j - p (a j))) a = 0
    rw [hp_a j, sub_self, map_zero, zero_apply]
  have hτ_eq_wedge : τ = wedgeOne ψ (wedgeLinearForms φ) := by
    rw [← sub_eq_zero]
    set diff := τ - wedgeOne ψ (wedgeLinearForms φ)
    ext v
    rw [zero_apply]
    have hexp : ∀ (k₀ : ℕ) (hk₀ : k₀ ≤ m + 3) (w : Fin (m + 3) → (Fin n → L)),
        (∀ r : Fin (m + 3), k₀ ≤ r.1 → w r ∈ Z ∨ ∃ j : Fin (m + 2), w r = a j) →
        diff w = 0 := by
      intro k₀
      induction k₀ with
      | zero =>
        intro _ w hw
        let S : Finset (Fin (m + 3)) := Finset.univ.filter fun r => w r ∈ Z
        by_cases hS2 : 2 ≤ S.card
        · have h1lt : 1 < S.card := by omega
          obtain ⟨r₁, hr₁, r₂, hr₂, hr_ne⟩ := Finset.one_lt_card.mp h1lt
          have hwr₁ : w r₁ ∈ Z := (Finset.mem_filter.mp hr₁).2
          have hwr₂ : w r₂ ∈ Z := (Finset.mem_filter.mp hr₂).2
          have hτ0 : τ w = 0 := htwo_Z_zero w r₁ r₂ hr_ne hwr₁ hwr₂
          have hw0 : (wedgeOne ψ (wedgeLinearForms φ)) w = 0 := by
            rw [wedgeOne_apply]
            apply Finset.sum_eq_zero
            intro k _
            have hex_r : ∃ r : Fin (m + 3), r ≠ k ∧ w r ∈ Z := by
              by_cases hrk : r₁ = k
              · subst hrk; exact ⟨r₂, hr_ne.symm, hwr₂⟩
              · exact ⟨r₁, hrk, hwr₁⟩
            obtain ⟨r, hrk, hwr⟩ := hex_r
            obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hrk
            have hrem0 : (wedgeLinearForms φ) (k.removeNth w) = 0 :=
              apply_eq_zero_of_mem_contractionKer (wedgeLinearForms φ) (k.removeNth w) idx
                (by change w (k.succAbove idx) ∈ Z; rwa [hidx])
            rw [hrem0, mul_zero]
          change τ w - (wedgeOne ψ (wedgeLinearForms φ)) w = 0
          rw [hτ0, hw0, sub_self]
        · by_cases hS0 : S.card = 0
          · have hSno : ∀ r : Fin (m + 3), w r ∉ Z := by
              intro r hrZ
              have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrZ⟩
              have hpos : 0 < S.card := Finset.card_pos.mpr ⟨r, hmem⟩
              omega
            choose f hf using fun r : Fin (m + 3) =>
              (hw r (Nat.zero_le _)).resolve_left (hSno r)
            have hnot_inj : ¬ Function.Injective f := by
              intro hinj
              have hcard := Fintype.card_le_of_injective f hinj
              rw [Fintype.card_fin, Fintype.card_fin] at hcard
              omega
            simp only [Function.Injective] at hnot_inj
            push Not at hnot_inj
            obtain ⟨r₁, r₂, h12, hr_ne⟩ := hnot_inj
            exact diff.map_eq_zero_of_eq w (by rw [hf r₁, hf r₂, h12]) hr_ne
          · have hS1 : S.card = 1 := by omega
            obtain ⟨k₀_idx, hk₀_set⟩ := Finset.card_eq_one.mp hS1
            have hk₀_Z : w k₀_idx ∈ Z := by
              have : k₀_idx ∈ S := by rw [hk₀_set]; exact Finset.mem_singleton_self _
              exact (Finset.mem_filter.mp this).2
            have hother_notZ : ∀ k : Fin (m + 3), k ≠ k₀_idx → w k ∉ Z := by
              intro k hk hZ
              have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hZ⟩
              rw [hk₀_set, Finset.mem_singleton] at this
              exact hk this
            choose f hf using fun idx : Fin (m + 2) =>
              (hw (k₀_idx.succAbove idx) (Nat.zero_le _)).resolve_left
                (hother_notZ (k₀_idx.succAbove idx) (Fin.succAbove_ne k₀_idx idx))
            have hrem_eq : k₀_idx.removeNth w = a ∘ f := funext hf
            have hτ_val : τ w =
                (-1 : L) ^ (k₀_idx : ℕ) * ψ (w k₀_idx) *
                  (wedgeLinearForms φ) (k₀_idx.removeNth w) := by
              have hins := τ.map_insertNth k₀_idx (w k₀_idx) (k₀_idx.removeNth w)
              rw [Fin.insertNth_removeNth, Function.update_eq_self] at hins
              rw [hins]
              change ((-1 : ℤ) ^ (k₀_idx : ℕ)) • (τ.curryLeft (w k₀_idx)) (k₀_idx.removeNth w) = _
              rw [hrem_eq, hcur_af (w k₀_idx) f, ← hψ_z (w k₀_idx) hk₀_Z]
              simp [zsmul_eq_mul, mul_assoc]
            have hw_val : (wedgeOne ψ (wedgeLinearForms φ)) w =
                (-1 : L) ^ (k₀_idx : ℕ) * ψ (w k₀_idx) *
                  (wedgeLinearForms φ) (k₀_idx.removeNth w) := by
              rw [wedgeOne_apply, Finset.sum_eq_single k₀_idx]
              · intro k _ hk
                obtain ⟨j, hj⟩ := (hw k (Nat.zero_le _)).resolve_left (hother_notZ k hk)
                rw [hj, hψ_a j, mul_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ k₀_idx) h
            change τ w - (wedgeOne ψ (wedgeLinearForms φ)) w = 0
            rw [hτ_val, hw_val, sub_self]
      | succ k₀ ih =>
        intro hk₀ w hw
        let idx : Fin (m + 3) := ⟨k₀, hk₀⟩
        have hsplit : w idx = (w idx - p (w idx)) + ∑ j : Fin (m + 2), φ j (w idx) • a j := by
          rw [← hp_sum (w idx)]; abel
        have hupd : w = Function.update w idx
            ((w idx - p (w idx)) + ∑ j : Fin (m + 2), φ j (w idx) • a j) := by
          ext r b
          by_cases hr : r = idx
          · subst hr; rw [Function.update_self, ← hsplit]
          · simp [Function.update_of_ne hr]
        rw [hupd, diff.map_update_add]
        have hleft0 : diff (Function.update w idx (w idx - p (w idx))) = 0 := by
          apply ih (Nat.le_of_succ_le hk₀)
          intro r hr
          by_cases h_eq : r = idx
          · subst h_eq; rw [Function.update_self]; exact Or.inl (hsub_Z _)
          · rw [Function.update_of_ne h_eq]
            have hne_val : r.1 ≠ k₀ := fun he => h_eq (Fin.ext he)
            exact hw r (by omega)
        rw [hleft0, zero_add, diff.map_update_sum]
        apply Finset.sum_eq_zero
        intro j _
        rw [diff.map_update_smul]
        have hright0 : diff (Function.update w idx (a j)) = 0 := by
          apply ih (Nat.le_of_succ_le hk₀)
          intro r hr
          by_cases h_eq : r = idx
          · subst h_eq; rw [Function.update_self]; exact Or.inr ⟨j, rfl⟩
          · rw [Function.update_of_ne h_eq]
            have hne_val : r.1 ≠ k₀ := fun he => h_eq (Fin.ext he)
            exact hw r (by omega)
        rw [hright0, smul_zero]
    exact hexp (m + 3) le_rfl v (fun r hr => absurd r.2 (not_lt.mpr hr))
  have hτ_ne : τ ≠ 0 := fun h0 => hα_ne (by rw [h0]; rfl)
  refine ⟨hτ_ne, Fin.cons (α := fun _ => (Fin n → L) →ₗ[L] L) ψ φ, ?_⟩
  rw [hτ_eq_wedge, wedgeOne_wedgeLinearForms]

/-! ### Quadratic Plücker Field Reduction and Strong Induction on `s` -/

private theorem volume_from_normalized_generic_contraction
    {k : Type u} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {n m : ℕ} (hm : 1 ≤ m)
    (τ₀ τ₁ : (Fin n → k) [⋀^Fin (m + 3)]→ₗ[k] k)
    (hli : ∀ a b : k, a • τ₀ + b • τ₁ = 0 → a = 0 ∧ b = 0)
    (t : AlgebraicClosure (FractionRing (MvPolynomial (Fin n) k)))
    (hω₀_K_ne :
      let R := MvPolynomial (Fin n) k
      let F := FractionRing R
      let K := AlgebraicClosure F
      let x_K : Fin n → K := fun i => algebraMap F K (algebraMap R F (MvPolynomial.X i))
      ((baseChangeForm K τ₀).curryLeft x_K) ≠ 0)
    (hvol_K :
      let R := MvPolynomial (Fin n) k
      let F := FractionRing R
      let K := AlgebraicClosure F
      let x_K : Fin n → K := fun i => algebraMap F K (algebraMap R F (MvPolynomial.X i))
      IsVolumeForm (((baseChangeForm K τ₀).curryLeft x_K) +
        t • ((baseChangeForm K τ₁).curryLeft x_K))) :
    ∃ a b : k, IsVolumeForm (a • τ₀ + b • τ₁) := by
  classical
  let R := MvPolynomial (Fin n) k
  let F := FractionRing R
  let K := AlgebraicClosure F
  let x_F : Fin n → F := fun i => algebraMap R F (MvPolynomial.X i)
  let x_K : Fin n → K := fun i => algebraMap F K (x_F i)
  let ω₀_F : (Fin n → F) [⋀^Fin (m + 2)]→ₗ[F] F := (baseChangeForm F τ₀).curryLeft x_F
  let ω₁_F : (Fin n → F) [⋀^Fin (m + 2)]→ₗ[F] F := (baseChangeForm F τ₁).curryLeft x_F
  let ω₀_K : (Fin n → K) [⋀^Fin (m + 2)]→ₗ[K] K := (baseChangeForm K τ₀).curryLeft x_K
  let ω₁_K : (Fin n → K) [⋀^Fin (m + 2)]→ₗ[K] K := (baseChangeForm K τ₁).curryLeft x_K
  have hω_basis : ∀ (τ : (Fin n → k) [⋀^Fin (m + 3)]→ₗ[k] k) (f : Fin (m + 2) → Fin n),
      ((baseChangeForm K τ).curryLeft x_K) (fun i => Pi.single (f i) (1 : K)) =
        algebraMap F K
          (((baseChangeForm F τ).curryLeft x_F) (fun i => Pi.single (f i) (1 : F))) := by
    intro τ f
    have h1 := map_baseChangeForm (E₁ := F) (E₂ := K) (algebraMap F K)
      (fun c => (IsScalarTower.algebraMap_apply k F K c).symm) τ
      (Matrix.vecCons x_F (fun i => Pi.single (f i) (1 : F)))
    change baseChangeForm K τ (Matrix.vecCons x_K (fun i => Pi.single (f i) (1 : K))) =
      algebraMap F K (baseChangeForm F τ (Matrix.vecCons x_F (fun i => Pi.single (f i) (1 : F))))
    rw [h1]
    congr 1
    ext i j
    refine Fin.cases rfl (fun r => ?_) i
    by_cases hj : j = f r <;> simp [hj]
  have hfrom_F : ∀ t_F : F, IsVolumeForm (ω₀_F + t_F • ω₁_F) →
      ∃ a b : k, IsVolumeForm (a • τ₀ + b • τ₁) := by
    intro t_F hvol_F
    have hcur_eq : ω₀_F + t_F • ω₁_F =
        (baseChangeForm F τ₀ + t_F • baseChangeForm F τ₁).curryLeft x_F :=
      AlternatingMap.ext fun _ => rfl
    rw [hcur_eq] at hvol_F
    have hvol_τF := isVolumeForm_of_generic_contraction hm τ₀ τ₁ x_F t_F
      (fun i => pderivF i) (fun i j => pderivF_apply_X i j) hvol_F
    exact exists_volume_of_baseChange_volume h2 τ₀ τ₁ hli t_F hvol_τF
  have hrange_F : (∃ t_F : F, t = algebraMap F K t_F) →
      ∃ a b : k, IsVolumeForm (a • τ₀ + b • τ₁) := by
    rintro ⟨t_F, rfl⟩
    apply hfrom_F t_F
    exact (isVolumeForm_iff_of_ringHom (algebraMap F K)
      (ω₀_F + t_F • ω₁_F) (ω₀_K + algebraMap F K t_F • ω₁_K) (fun f => by
        simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_mul]
        rw [hω_basis τ₀ f, hω_basis τ₁ f])).mp hvol_K
  have hpl_map : ∀ (α_F β_F : (Fin n → F) [⋀^Fin (m + 2)]→ₗ[F] F)
      (α_K β_K : (Fin n → K) [⋀^Fin (m + 2)]→ₗ[K] K),
      (∀ f : Fin (m + 2) → Fin n,
        α_K (fun i => Pi.single (f i) 1) = algebraMap F K (α_F (fun i => Pi.single (f i) 1))) →
      (∀ f : Fin (m + 2) → Fin n,
        β_K (fun i => Pi.single (f i) 1) = algebraMap F K (β_F (fun i => Pi.single (f i) 1))) →
      ∀ (g : Fin (m + 1) → Fin n) (h : Fin (m + 3) → Fin n),
        pluckerCoeff α_K β_K g h = algebraMap F K (pluckerCoeff α_F β_F g h) := by
    intro α_F β_F α_K β_K hα hβ g h
    rw [pluckerCoeff_explicit, pluckerCoeff_explicit, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcons : ∀ (E : Type u) [Field E],
        Matrix.vecCons (Pi.single (h j) (1 : E) : Fin n → E)
          (fun i : Fin (m + 1) => (Pi.single (g i) (1 : E) : Fin n → E)) =
        (fun i : Fin (m + 2) =>
          Pi.single ((Fin.cons (h j) g : Fin (m + 2) → Fin n) i) (1 : E)) := by
      intro E _; ext i a; refine Fin.cases rfl (fun _ => rfl) i
    rw [hcons K, hcons F, hα (Fin.cons (h j) g), hβ (fun i => h (j.succAbove i))]
    simp [map_mul, map_pow]
  let aF (g : Fin (m + 1) → Fin n) (h : Fin (m + 3) → Fin n) : F := pluckerCoeff ω₁_F ω₁_F g h
  let bF (g : Fin (m + 1) → Fin n) (h : Fin (m + 3) → Fin n) : F :=
    pluckerCoeff ω₀_F ω₁_F g h + pluckerCoeff ω₁_F ω₀_F g h
  let cF (g : Fin (m + 1) → Fin n) (h : Fin (m + 3) → Fin n) : F := pluckerCoeff ω₀_F ω₀_F g h
  have hquad : ∀ (g : Fin (m + 1) → Fin n) (h : Fin (m + 3) → Fin n),
      algebraMap F K (cF g h) + algebraMap F K (bF g h) * t +
        algebraMap F K (aF g h) * t ^ 2 = 0 := by
    intro g h
    have hpl := (isVolumeForm_iff_plucker (ω₀_K + t • ω₁_K) hvol_K.1).mp hvol_K g h
    rw [pluckerCoeff_quadratic,
      hpl_map ω₀_F ω₀_F ω₀_K ω₀_K (hω_basis τ₀) (hω_basis τ₀),
      hpl_map ω₀_F ω₁_F ω₀_K ω₁_K (hω_basis τ₀) (hω_basis τ₁),
      hpl_map ω₁_F ω₀_F ω₁_K ω₀_K (hω_basis τ₁) (hω_basis τ₀),
      hpl_map ω₁_F ω₁_F ω₁_K ω₁_K (hω_basis τ₁) (hω_basis τ₁),
      ← map_add] at hpl
    exact hpl
  by_cases hex_ab : ∃ (g : Fin (m + 1) → Fin n) (h : Fin (m + 3) → Fin n),
      aF g h ≠ 0 ∨ bF g h ≠ 0
  · obtain ⟨g₀, h₀, hab₀⟩ := hex_ab
    set a₀ : F := aF g₀ h₀
    set b₀ : F := bF g₀ h₀
    set c₀ : F := cF g₀ h₀
    have hquad₀ : algebraMap F K c₀ + algebraMap F K b₀ * t + algebraMap F K a₀ * t ^ 2 = 0 :=
      hquad g₀ h₀
    by_cases ha₀ : a₀ = 0
    · have hb₀ : b₀ ≠ 0 := hab₀.resolve_left (not_not.mpr ha₀)
      have hb₀_K : algebraMap F K b₀ ≠ 0 :=
        (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr hb₀
      apply hrange_F
      refine ⟨- c₀ * b₀⁻¹, ?_⟩
      rw [ha₀, map_zero, zero_mul, add_zero] at hquad₀
      rw [map_mul, map_neg, map_inv₀]
      apply mul_left_cancel₀ hb₀_K
      calc algebraMap F K b₀ * t = - algebraMap F K c₀ := eq_neg_of_add_eq_zero_right hquad₀
        _ = algebraMap F K b₀ * (- algebraMap F K c₀ * (algebraMap F K b₀)⁻¹) := by
            rw [mul_comm, mul_assoc, inv_mul_cancel₀ hb₀_K, mul_one]
    · have h2F : (2 : F) ≠ 0 := by
        have : algebraMap k F (2 : k) ≠ 0 :=
          (map_ne_zero_iff (algebraMap k F) (algebraMap k F).injective).mpr h2
        rwa [map_ofNat] at this
      have h2a_ne : 2 * a₀ ≠ 0 := mul_ne_zero h2F ha₀
      have h2aK_ne : 2 * algebraMap F K a₀ ≠ 0 := by
        have : algebraMap F K (2 * a₀) ≠ 0 :=
          (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr h2a_ne
        rwa [map_mul, map_ofNat] at this
      set Δ : F := b₀ ^ 2 - 4 * a₀ * c₀
      set s_K : K := 2 * algebraMap F K a₀ * t + algebraMap F K b₀
      have hs_sq : s_K ^ 2 = algebraMap F K Δ := by
        have hΔK : algebraMap F K Δ =
            (algebraMap F K b₀) ^ 2 - 4 * algebraMap F K a₀ * algebraMap F K c₀ := by
          simp [Δ, map_sub, map_mul, map_pow, map_ofNat]
        rw [hΔK]
        dsimp [s_K]
        linear_combination (4 * algebraMap F K a₀) * hquad₀
      have ht_s : t = (s_K - algebraMap F K b₀) * (2 * algebraMap F K a₀)⁻¹ := by
        dsimp [s_K]
        rw [add_sub_cancel_right, mul_comm (2 * algebraMap F K a₀) t, mul_assoc,
          mul_inv_cancel₀ h2aK_ne, mul_one]
      by_cases hsq : IsSquare Δ
      · obtain ⟨r, hr⟩ := hsq
        have hsr : s_K ^ 2 = (algebraMap F K r) ^ 2 := by
          rw [hs_sq, hr, map_mul, sq]
        apply hrange_F
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsr with hpos | hneg
        · refine ⟨(r - b₀) * (2 * a₀)⁻¹, ?_⟩
          rw [ht_s, hpos, map_mul, map_sub, map_inv₀, map_mul, map_ofNat]
        · refine ⟨(-r - b₀) * (2 * a₀)⁻¹, ?_⟩
          rw [ht_s, hneg, map_mul, map_sub, map_neg, map_inv₀, map_mul, map_ofNat]
      · have hΔ_ne : Δ ≠ 0 := fun h0 => hsq ⟨0, by rw [h0, mul_zero]⟩
        have : Fact (¬ IsSquare Δ) := ⟨hsq⟩
        let L := QuadraticAlgebra F Δ 0
        let embQuad : L →+* K :=
          { toFun := fun z => algebraMap F K z.re + algebraMap F K z.im * s_K
            map_one' := by
              change algebraMap F K 1 + algebraMap F K 0 * s_K = 1
              rw [map_one, map_zero, zero_mul, add_zero]
            map_mul' := fun z w => by
              have hss : s_K * s_K = algebraMap F K Δ := by rw [← sq, hs_sq]
              change algebraMap F K (z.re * w.re + Δ * z.im * w.im) +
                  algebraMap F K (z.re * w.im + z.im * w.re + 0 * z.im * w.im) * s_K =
                (algebraMap F K z.re + algebraMap F K z.im * s_K) *
                  (algebraMap F K w.re + algebraMap F K w.im * s_K)
              simp only [zero_mul, add_zero, map_add, map_mul]
              linear_combination (algebraMap F K z.im * algebraMap F K w.im) * hss.symm
            map_zero' := by
              change algebraMap F K 0 + algebraMap F K 0 * s_K = 0
              rw [map_zero, zero_mul, add_zero]
            map_add' := fun z w => by
              change algebraMap F K (z.re + w.re) + algebraMap F K (z.im + w.im) * s_K =
                (algebraMap F K z.re + algebraMap F K z.im * s_K) +
                  (algebraMap F K w.re + algebraMap F K w.im * s_K)
              simp only [map_add]
              ring }
        have hemb_F : ∀ u : F, embQuad (algebraMap F L u) = algebraMap F K u := by
          intro u
          change algebraMap F K (algebraMap F L u).re +
              algebraMap F K (algebraMap F L u).im * s_K = _
          rw [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
            map_zero, zero_mul, add_zero]
        have hemb_k : ∀ c : k, embQuad (algebraMap k L c) = algebraMap k K c := by
          intro c
          rw [IsScalarTower.algebraMap_apply k F L c, hemb_F,
            ← IsScalarTower.algebraMap_apply k F K c]
        let x_L : Fin n → L := fun i => algebraMap F L (x_F i)
        let t_L : L := ⟨- b₀ * (2 * a₀)⁻¹, (2 * a₀)⁻¹⟩
        have hemb_t : embQuad t_L = t := by
          change algebraMap F K (- b₀ * (2 * a₀)⁻¹) +
              algebraMap F K ((2 * a₀)⁻¹) * s_K = t
          rw [ht_s, map_mul, map_neg, map_inv₀, map_mul, map_ofNat]
          ring
        let ω₀_L : (Fin n → L) [⋀^Fin (m + 2)]→ₗ[L] L := (baseChangeForm L τ₀).curryLeft x_L
        let ω₁_L : (Fin n → L) [⋀^Fin (m + 2)]→ₗ[L] L := (baseChangeForm L τ₁).curryLeft x_L
        have hωL_basis : ∀ (τ : (Fin n → k) [⋀^Fin (m + 3)]→ₗ[k] k) (f : Fin (m + 2) → Fin n),
            ((baseChangeForm K τ).curryLeft x_K) (fun i => Pi.single (f i) (1 : K)) =
              embQuad (((baseChangeForm L τ).curryLeft x_L)
                (fun i => Pi.single (f i) (1 : L))) := by
          intro τ f
          have h1 := map_baseChangeForm (E₁ := L) (E₂ := K) embQuad hemb_k τ
            (Matrix.vecCons x_L (fun i => Pi.single (f i) (1 : L)))
          change baseChangeForm K τ (Matrix.vecCons x_K (fun i => Pi.single (f i) (1 : K))) =
            embQuad (baseChangeForm L τ (Matrix.vecCons x_L (fun i => Pi.single (f i) (1 : L))))
          rw [h1]
          congr 1
          ext i j
          refine Fin.cases (hemb_F (x_F j)).symm (fun r => ?_) i
          by_cases hj : j = f r <;> simp [hj]
        have hvol_L : IsVolumeForm (ω₀_L + t_L • ω₁_L) :=
          (isVolumeForm_iff_of_ringHom embQuad (ω₀_L + t_L • ω₁_L) (ω₀_K + t • ω₁_K)
            (fun f => by
              simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_mul, hemb_t]
              rw [hωL_basis τ₀ f, hωL_basis τ₁ f])).mp hvol_K
        have hcur_L : ω₀_L + t_L • ω₁_L =
            (baseChangeForm L τ₀ + t_L • baseChangeForm L τ₁).curryLeft x_L :=
          AlternatingMap.ext fun _ => rfl
        rw [hcur_L] at hvol_L
        let dL : Fin n → Derivation k L L := fun i => pderivQuad h2F hΔ_ne (pderivF i)
        have hdx_L : ∀ i j : Fin n, dL i (x_L j) = if i = j then 1 else 0 := by
          intro i j
          change (⟨pderivF i (algebraMap F L (x_F j)).re,
            pderivF i (algebraMap F L (x_F j)).im +
              (algebraMap F L (x_F j)).im * pderivF i Δ * (2 * Δ)⁻¹⟩ : L) = _
          rw [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
            map_zero, zero_mul, zero_mul, add_zero, pderivF_apply_X i j]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        have hvol_τL :=
          isVolumeForm_of_generic_contraction hm τ₀ τ₁ x_L t_L dL hdx_L hvol_L
        exact exists_volume_of_baseChange_volume h2 τ₀ τ₁ hli t_L hvol_τL
  · push Not at hex_ab
    have hcF_zero : ∀ (g : Fin (m + 1) → Fin n) (h : Fin (m + 3) → Fin n),
        pluckerCoeff ω₀_F ω₀_F g h = 0 := by
      intro g h
      have hq := hquad g h
      rw [(hex_ab g h).1, (hex_ab g h).2, map_zero, zero_mul, zero_mul, add_zero, add_zero] at hq
      exact (algebraMap F K).injective (by rw [hq, map_zero])
    have hω₀_F_ne : ω₀_F ≠ 0 := by
      intro h0
      have h0' : (baseChangeForm F τ₀).curryLeft x_F = 0 := h0
      apply hω₀_K_ne
      apply alternating_ext_stdBasis
      intro f
      rw [hω_basis τ₀ f, h0', zero_apply, map_zero, zero_apply]
    have hvol_ω₀_F : IsVolumeForm ω₀_F :=
      (isVolumeForm_iff_plucker ω₀_F hω₀_F_ne).mpr hcF_zero
    apply hfrom_F 0
    rwa [zero_smul, add_zero]

private theorem pencil_contains_volume_coord :
    ∀ (s : ℕ), 1 ≤ s →
      ∀ {k : Type u} [Field k] [IsAlgClosed k], (2 : k) ≠ 0 →
        ∀ (n : ℕ) (T : Submodule k ((Fin n → k) [⋀^Fin s]→ₗ[k] k)),
          Module.finrank k T = 2 →
          Module.finrank k (FormAlgebra T) < 2 ^ (s + 1) →
          ∃ τ ∈ T, IsVolumeForm τ := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs k _ _ h2 n₀ T₀ hT₀ hsmall₀
    obtain ⟨n, T, hker0, hT_eq, hsmall_eq, hlift⟩ := reduce_to_effective_coord hs T₀
    rw [hT₀] at hT_eq
    rw [← hsmall_eq] at hsmall₀
    apply hlift
    by_cases hs1 : s = 1
    · subst hs1; exact case_s_eq_one T hT_eq
    · by_cases hs2 : s = 2
      · subst hs2; exact case_s_eq_two T hker0 hT_eq hsmall₀
      · by_cases hs3 : s = 3
        · subst hs3; exact case_s_eq_three T hker0 hT_eq hsmall₀
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m + 3 := ⟨s - 3, by omega⟩
          have hm : 1 ≤ m := by omega
          classical
          by_contra hnovol
          have hnovol' : ∀ η ∈ T, ¬ IsVolumeForm η := fun η hη h => hnovol ⟨η, hη, h⟩
          obtain ⟨τ₀, τ₁, hτ₀, hτ₁, hli, hspan⟩ := exists_basis_pair T hT_eq
          let R := MvPolynomial (Fin n) k
          let F := FractionRing R
          let K := AlgebraicClosure F
          let x_F : Fin n → F := fun i => algebraMap R F (MvPolynomial.X i)
          let x_K : Fin n → K := fun i => algebraMap F K (x_F i)
          let τ₀_K := baseChangeForm K τ₀
          let τ₁_K := baseChangeForm K τ₁
          let T_K : Submodule K ((Fin n → K) [⋀^Fin (m + 3)]→ₗ[K] K) :=
            Submodule.span K {τ₀_K, τ₁_K}
          let ω₀_K : (Fin n → K) [⋀^Fin (m + 2)]→ₗ[K] K := τ₀_K.curryLeft x_K
          let ω₁_K : (Fin n → K) [⋀^Fin (m + 2)]→ₗ[K] K := τ₁_K.curryLeft x_K
          let T' : Submodule K ((Fin n → K) [⋀^Fin (m + 2)]→ₗ[K] K) :=
            T_K.map (contractAt x_K)
          have hT'_span : T' = Submodule.span K {ω₀_K, ω₁_K} := by
            dsimp [T', T_K]
            rw [Submodule.map_span, Set.image_pair]
            rfl
          have hli_K : ∀ a b : K, a • ω₀_K + b • ω₁_K = 0 → a = 0 ∧ b = 0 :=
            generic_contraction_linearIndependent (l := m + 2) (by omega)
              T hker0 hsmall₀ hnovol' hτ₀ hτ₁ hli
          have hω₀_K_ne : ω₀_K ≠ 0 := fun h0 => one_ne_zero (hli_K 1 0 (by simp [h0])).1
          have hω₁_K_ne : ω₁_K ≠ 0 := fun h0 => one_ne_zero (hli_K 0 1 (by simp [h0])).2
          have hT'_dim : Module.finrank K T' = 2 := by
            let pair : Fin 2 → ((Fin n → K) [⋀^Fin (m + 2)]→ₗ[K] K) := ![ω₀_K, ω₁_K]
            have hli_pair : LinearIndependent K pair := by
              rw [Fintype.linearIndependent_iff]
              intro g hg i
              rw [Fin.sum_univ_two] at hg
              have ⟨hg0, hg1⟩ := hli_K (g 0) (g 1) hg
              fin_cases i
              · exact hg0
              · exact hg1
            have hrange_pair : Set.range pair = {ω₀_K, ω₁_K} := by
              ext η
              simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
                Set.mem_singleton_iff, pair]
              tauto
            rw [hT'_span, ← hrange_pair,
              Module.finrank_eq_card_basis (Module.Basis.span hli_pair), Fintype.card_fin]
          have hT'_small : Module.finrank K (FormAlgebra T') < 2 ^ (m + 2 + 1) := by
            have h1 : 2 * Module.finrank K (FormAlgebra T') ≤
                Module.finrank K (FormAlgebra T_K) :=
              two_mul_finrank_contraction_le T_K x_K
            have h2_le : Module.finrank K (FormAlgebra T_K) ≤
                Module.finrank k (FormAlgebra T) := by
              rw [hspan]; exact finrank_formAlgebra_baseChange_le K τ₀ τ₁
            have hpow : (2 : ℕ) ^ (m + 3 + 1) = 2 * 2 ^ (m + 2 + 1) := by ring
            have hsmall' : Module.finrank k (FormAlgebra T) < 2 * 2 ^ (m + 2 + 1) := by
              rwa [hpow] at hsmall₀
            omega
          have h2_K : (2 : K) ≠ 0 := by
            have : algebraMap k K (2 : k) ≠ 0 :=
              (map_ne_zero_iff (algebraMap k K) (algebraMap k K).injective).mpr h2
            rwa [map_ofNat] at this
          obtain ⟨α', hα'T', hvol_α'⟩ :=
            ih (m + 2) (by omega) (by omega) h2_K n T' hT'_dim hT'_small
          rw [hT'_span, Submodule.mem_span_pair] at hα'T'
          obtain ⟨a, b, rfl⟩ := hα'T'
          by_cases ha : a = 0
          · subst ha
            rw [zero_smul, zero_add] at hvol_α'
            have hb : b ≠ 0 := fun hb0 => hvol_α'.1 (by simp [hb0])
            have hvol_1 : IsVolumeForm (ω₁_K + (0 : K) • ω₀_K) := by
              rw [zero_smul, add_zero]
              have := isVolumeForm_smul (r := m + 1) hvol_α' (inv_ne_zero hb)
              rwa [inv_smul_smul₀ hb] at this
            have hli_swap : ∀ p q : k, p • τ₁ + q • τ₀ = 0 → p = 0 ∧ q = 0 :=
              fun p q hpq => (hli q p (by rw [add_comm (q • τ₀) (p • τ₁)]; exact hpq)).symm
            obtain ⟨b_k, a_k, hvol_k⟩ :=
              volume_from_normalized_generic_contraction h2 hm τ₁ τ₀ hli_swap 0 hω₁_K_ne hvol_1
            exact hnovol ⟨b_k • τ₁ + a_k • τ₀,
              T.add_mem (T.smul_mem b_k hτ₁) (T.smul_mem a_k hτ₀), hvol_k⟩
          · have hvol_0 : IsVolumeForm (ω₀_K + (a⁻¹ * b) • ω₁_K) := by
              have hsc := isVolumeForm_smul (r := m + 1) hvol_α' (inv_ne_zero ha)
              have heq : a⁻¹ • (a • ω₀_K + b • ω₁_K) = ω₀_K + (a⁻¹ * b) • ω₁_K := by
                rw [smul_add, inv_smul_smul₀ ha, smul_smul]
              rwa [heq] at hsc
            obtain ⟨a_k, b_k, hvol_k⟩ :=
              volume_from_normalized_generic_contraction h2 hm τ₀ τ₁ hli (a⁻¹ * b) hω₀_K_ne hvol_0
            exact hnovol ⟨a_k • τ₀ + b_k • τ₁,
              T.add_mem (T.smul_mem a_k hτ₀) (T.smul_mem b_k hτ₁), hvol_k⟩

end DerivationsAndInduction

end PencilVolume

/-- **Theorem 9.1 (`pen:pencil:volume`).** Over an algebraically closed field `k` of
characteristic ≠ 2, any two-dimensional subspace `T` of alternating `s`-forms (`s ≥ 1`) whose
exterior quotient algebra has dimension `< 2^(s + 1)` contains a decomposable volume form. -/
theorem pencil_contains_volume {k : Type*} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {s : ℕ} (hs : 1 ≤ s)
    (T : Submodule k (V [⋀^Fin s]→ₗ[k] k))
    (hT : Module.finrank k T = 2)
    (hsmall : Module.finrank k (FormAlgebra T) < 2 ^ (s + 1)) :
    ∃ τ ∈ T, IsVolumeForm τ := by
  obtain ⟨n, T', _, hT'_eq, hsmall'_eq, hlift⟩ :=
    PencilVolume.reduce_to_effective_coord hs T
  rw [hT] at hT'_eq
  rw [← hsmall'_eq] at hsmall
  exact hlift (PencilVolume.pencil_contains_volume_coord s hs h2 n T' hT'_eq hsmall)

end CarlssonTopLength
