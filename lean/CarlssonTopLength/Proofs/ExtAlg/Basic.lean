-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.ExtAlg.Core
public import CarlssonTopLength.Proofs.ExtAlg.ThreeForms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace CarlssonTopLength

section EffectiveBound

private theorem mem_contractionKer_two_iff {k : Type*} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] (ω : V [⋀^Fin 2]→ₗ[k] k) (v : V) :
    v ∈ contractionKer ω ↔ ∀ y : V, ω ![v, y] = 0 := by
  rw [mem_contractionKer_iff_curryLeft]
  constructor
  · intro h y
    have hy := congrFun (congrArg DFunLike.coe h) (fun _ : Fin 1 => y)
    have hc : Matrix.vecCons v (fun _ : Fin 1 => y) = ![v, y] := by
      ext i; fin_cases i <;> rfl
    simpa [hc] using hy
  · intro h
    ext u
    have hc : Matrix.vecCons v u = ![v, u 0] := by
      ext i; fin_cases i <;> rfl
    simpa [hc] using h (u 0)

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
      let α_v : D →ₗ[k] k :=
        { toFun := fun x => ω ![x, v]
          map_add' := fun x y => by
            have h1 : (![x + y, v] : Fin 2 → D) = Function.update ![x, v] 0 (x + y) := by
              ext i; fin_cases i <;> rfl
            have h0 : Function.update ![x, v] 0 x = ![x, v] := by ext i; fin_cases i <;> rfl
            have h2 : Function.update ![x, v] 0 y = ![y, v] := by ext i; fin_cases i <;> rfl
            rw [h1, ω.map_update_add, h0, h2]
          map_smul' := fun c x => by
            have h1 : (![c • x, v] : Fin 2 → D) = Function.update ![x, v] 0 (c • x) := by
              ext i; fin_cases i <;> rfl
            have h0 : Function.update ![x, v] 0 x = ![x, v] := by ext i; fin_cases i <;> rfl
            rw [h1, ω.map_update_smul, h0]; rfl }
      let α_u : D →ₗ[k] k :=
        { toFun := fun x => ω ![u, x]
          map_add' := fun x y => by
            have h1 : (![u, x + y] : Fin 2 → D) = Function.update ![u, x] 1 (x + y) := by
              ext i; fin_cases i <;> rfl
            have h0 : Function.update ![u, x] 1 x = ![u, x] := by ext i; fin_cases i <;> rfl
            have h2 : Function.update ![u, x] 1 y = ![u, y] := by ext i; fin_cases i <;> rfl
            rw [h1, ω.map_update_add, h0, h2]
          map_smul' := fun c x => by
            have h1 : (![u, c • x] : Fin 2 → D) = Function.update ![u, x] 1 (c • x) := by
              ext i; fin_cases i <;> rfl
            have h0 : Function.update ![u, x] 1 x = ![u, x] := by ext i; fin_cases i <;> rfl
            rw [h1, ω.map_update_smul, h0]; rfl }
      have hvu : α_v u = 1 := huv1
      have hvv : α_v v = 0 := ω.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)
      have huu : α_u u = 0 := ω.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
      have huv : α_u v = 1 := huv1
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
            · exact hz v
            · change ω ![u, z] = 0; rw [hswap u z, hz u, neg_zero]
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
          have hzv : ω ![z, v] = 0 := congrFun hzL 0
          have hzu : ω ![z, u] = 0 := by
            have : ω ![u, z] = 0 := congrFun hzL 1
            rw [hswap z u, this, neg_zero]
          have hyW : y - σ (L y) ∈ W := by
            change L (y - σ (L y)) = 0
            rw [map_sub, hLσ (L y), sub_self]
          have hy_eq : y = (y - σ (L y)) + (L y 0 • u + L y 1 • v) := by
            change y = (y - (L y 0 • u + L y 1 • v)) + (L y 0 • u + L y 1 • v)
            rw [sub_add_cancel]
          have h1 : ω ![z, y - σ (L y)] = 0 := by
            have h := hz_ker' ⟨y - σ (L y), hyW⟩
            have hc : (fun i => (W.subtype (![⟨z, hzW⟩, ⟨y - σ (L y), hyW⟩] i))) = ![z, y - σ (L y)] := by
              ext i; fin_cases i <;> rfl
            change ω (fun i => W.subtype (![⟨z, hzW⟩, ⟨y - σ (L y), hyW⟩] i)) = 0 at h
            rwa [hc] at h
          have h2 : ω ![z, L y 0 • u + L y 1 • v] = 0 := by
            have hlin : ω ![z, L y 0 • u + L y 1 • v] =
                L y 0 * ω ![z, u] + L y 1 * ω ![z, v] := by
              have hu1 : (![z, L y 0 • u + L y 1 • v] : Fin 2 → D) =
                  Function.update ![z, L y 0 • u] 1 (L y 0 • u + L y 1 • v) := by
                ext i; fin_cases i <;> rfl
              have hu0 : Function.update ![z, L y 0 • u] 1 (L y 0 • u) = ![z, L y 0 • u] := by
                ext i; fin_cases i <;> rfl
              have hu2 : Function.update ![z, L y 0 • u] 1 (L y 1 • v) =
                  Function.update ![z, v] 1 (L y 1 • v) := by ext i; fin_cases i <;> rfl
              have hu3 : (![z, L y 0 • u] : Fin 2 → D) = Function.update ![z, u] 1 (L y 0 • u) := by
                ext i; fin_cases i <;> rfl
              have hu4 : Function.update ![z, u] 1 u = ![z, u] := by ext i; fin_cases i <;> rfl
              have hu5 : Function.update ![z, v] 1 v = ![z, v] := by ext i; fin_cases i <;> rfl
              rw [hu1, ω.map_update_add, hu0, hu2, hu3,
                AlternatingMap.map_update_smul ω ![z, u] 1 (L y 0) u,
                AlternatingMap.map_update_smul ω ![z, v] 1 (L y 1) v, hu4, hu5]
              rfl
            rw [hlin, hzu, hzv, mul_zero, mul_zero, add_zero]
          have hsum : ω ![z, y] = ω ![z, y - σ (L y)] + ω ![z, L y 0 • u + L y 1 • v] := by
            conv_lhs => rw [hy_eq]
            have hu1 : (![z, (y - σ (L y)) + (L y 0 • u + L y 1 • v)] : Fin 2 → D) =
                Function.update ![z, y - σ (L y)] 1 ((y - σ (L y)) + (L y 0 • u + L y 1 • v)) := by
              ext i; fin_cases i <;> rfl
            have hu0 : Function.update ![z, y - σ (L y)] 1 (y - σ (L y)) = ![z, y - σ (L y)] := by
              ext i; fin_cases i <;> rfl
            have hu2 : Function.update ![z, y - σ (L y)] 1 (L y 0 • u + L y 1 • v) =
                ![z, L y 0 • u + L y 1 • v] := by
              ext i; fin_cases i <;> rfl
            rw [hu1, ω.map_update_add, hu0, hu2]
          change ω ![z, y] = 0
          rw [hsum, h1, h2, add_zero]
      have hker_dim : Module.finrank k (contractionKer ω) = Module.finrank k (contractionKer ω_W) := by
        rw [hker_eq]
        exact Submodule.finrank_map_subtype_eq W _
      have hqD := Submodule.finrank_quotient_add_finrank (contractionKer ω)
      have hqW := Submodule.finrank_quotient_add_finrank (contractionKer ω_W)
      have hevW := ih (Module.finrank k W) (by omega) rfl ω_W
      have hq_eq : Module.finrank k (D ⧸ contractionKer ω) =
          Module.finrank k (W ⧸ contractionKer ω_W) + 2 := by omega
      rw [hq_eq]
      exact hevW.add ⟨1, rfl⟩

/-- Any nonzero alternating `m`-form on an `(m + 1)`-dimensional space has nontrivial
contraction kernel (`contractionKer α ≠ ⊥`). -/
private theorem not_isEffective_of_finrank_eq_succ {k : Type*} [Field k]
    {U : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U]
    {m : ℕ} (hdim : Module.finrank k U = m + 1)
    (α : U [⋀^Fin m]→ₗ[k] k) (hα : α ≠ 0) :
    ¬ IsEffective α := by
  intro heff
  let b : Module.Basis (Fin (m + 1)) k U := Module.finBasisOfFinrankEq k U hdim
  -- For each i : Fin (m + 1), permCons i maps 0 ↦ i and r.succ ↦ i.succAbove r
  have hcons_inj : ∀ i : Fin (m + 1), Function.Injective (Fin.cons i i.succAbove) := by
    intro i x y
    refine Fin.cases ?_ (fun r1 => ?_) x <;> refine Fin.cases ?_ (fun r2 => ?_) y <;> intro hxy
    · rfl
    · exact absurd hxy.symm (Fin.succAbove_ne i r2)
    · exact absurd hxy (Fin.succAbove_ne i r1)
    · exact congrArg Fin.succ (Fin.succAbove_right_injective hxy)
  let permCons (i : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective (Fin.cons i i.succAbove) (Finite.injective_iff_bijective.mp (hcons_inj i))
  let v : U :=
    ∑ i : Fin (m + 1), (((Equiv.Perm.sign (permCons i) : ℤ) : k) * α (b ∘ i.succAbove)) • b i
  have hcurry_eq : b.det.curryLeft v = α := by
    apply b.ext_alternating
    intro f hinj
    have hcard_img : (Finset.univ.image f).card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hcompl_card : (Finset.univ.image f)ᶜ.card = 1 := by
      have hadd := Finset.card_add_card_compl (Finset.univ.image f)
      rw [Fintype.card_fin] at hadd; omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl_card
    have hj_not : ∀ r : Fin m, f r ≠ j := by
      intro r hr
      have hmem : j ∈ Finset.univ.image f := hr ▸ Finset.mem_image_of_mem f (Finset.mem_univ r)
      have hmemc : j ∈ (Finset.univ.image f)ᶜ := by rw [hj]; exact Finset.mem_singleton_self j
      exact Finset.mem_compl.mp hmemc hmem
    -- Relate f to j.succAbove via a permutation ρ : Equiv.Perm (Fin m)
    have hmem_compl_j : ∀ x : Fin (m + 1), x ∈ Finset.univ.image f ↔ x ≠ j := by
      intro x
      have : x ∈ Finset.univ.image f ↔ x ∉ (Finset.univ.image f)ᶜ := by simp
      rw [this, hj, Finset.mem_singleton]
    have hrange_succAbove : ∀ r : Fin m, j.succAbove r ∈ Finset.univ.image f := fun r =>
      (hmem_compl_j _).mpr (Fin.succAbove_ne j r)
    let Simg := Finset.univ.image f
    let e1 : Fin m ≃ Simg := Equiv.ofBijective (fun r => ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => hinj (Subtype.mk.inj h), by rw [Fintype.card_fin, Fintype.card_coe, hcard_img]⟩)
    let e2 : Fin m ≃ Simg := Equiv.ofBijective (fun r => ⟨j.succAbove r, hrange_succAbove r⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.succAbove_right_injective (Subtype.mk.inj h), by rw [Fintype.card_fin, Fintype.card_coe, hcard_img]⟩)
    let ρ : Equiv.Perm (Fin m) := e1.trans e2.symm
    have hf_eq : f = j.succAbove ∘ ρ := by
      funext r
      change f r = j.succAbove (e2.symm (e1 r))
      exact congrArg (fun x : Simg => x.1) (e2.apply_symm_apply (e1 r)).symm
    have hcomp : b ∘ f = (b ∘ j.succAbove) ∘ ρ := by rw [hf_eq]; rfl
    change b.det.curryLeft v (b ∘ f) = α (b ∘ f)
    rw [hcomp, (b.det.curryLeft v).map_perm, α.map_perm]
    congr 1
    -- Now evaluate b.det.curryLeft v (b ∘ j.succAbove) = α (b ∘ j.succAbove)
    have hsum_apply : (b.det.curryLeft v) (b ∘ j.succAbove) =
        ∑ i : Fin (m + 1), (((Equiv.Perm.sign (permCons i) : ℤ) : k) * α (b ∘ i.succAbove)) *
          b.det (Matrix.vecCons (b i) (b ∘ j.succAbove)) := by
      simp only [v, map_sum, map_smul]
      have happ : ∀ (S : Finset (Fin (m + 1))),
          (∑ i ∈ S, (((Equiv.Perm.sign (permCons i) : ℤ) : k) * α (b ∘ i.succAbove)) • b.det.curryLeft (b i)) (b ∘ j.succAbove) =
          ∑ i ∈ S, (((Equiv.Perm.sign (permCons i) : ℤ) : k) * α (b ∘ i.succAbove)) *
            b.det (Matrix.vecCons (b i) (b ∘ j.succAbove)) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ihs =>
          rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply, smul_eq_mul, ihs]; rfl
      exact happ Finset.univ
    rw [hsum_apply, Finset.sum_eq_single j]
    · have hvec : Matrix.vecCons (b j) (b ∘ j.succAbove) = b ∘ permCons j := by
        ext r; refine Fin.cases rfl (fun _ => rfl) r
      rw [hvec, b.det.map_perm, Module.Basis.det_self, Units.smul_def, zsmul_eq_mul, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (permCons j)) with h | h <;> simp [h]
    · intro i _ hij
      have hi_mem : i ∈ Finset.univ.image j.succAbove := by
        have : i ≠ j := hij
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq this
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi_mem
      have h0 : b.det (Matrix.vecCons (b i) (b ∘ j.succAbove)) = 0 :=
        b.det.map_eq_zero_of_eq _ (i := 0) (j := r.succ)
          (by simp [Matrix.vecCons, hr]) (Fin.succ_ne_zero r).symm
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hv_ne : v ≠ 0 := by
    intro hv0; apply hα; rw [← hcurry_eq, hv0, map_zero]
  have hv_ker : v ∈ contractionKer α := by
    cases m with
    | zero =>
      intro y
      have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k U)) := trivial
      rw [← ExteriorAlgebra.ιMulti_span k] at hy
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
        (fun c _ _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hy
      rintro _ ⟨⟨n, w⟩, rfl⟩
      have hmul : ExteriorAlgebra.ι k v * ExteriorAlgebra.ιMulti k n w =
          ExteriorAlgebra.ιMulti k (n + 1) (Fin.cons v w) := by
        rw [ExteriorAlgebra.ιMulti_succ_apply]; rfl
      rw [hmul]
      exact formEval_ιMulti_of_ne α (Nat.succ_ne_zero n) _
    | succ m' =>
      rw [mem_contractionKer_iff_curryLeft, ← hcurry_eq]
      exact ThreeForms.curryLeft_self b.det v
  rw [heff, Submodule.mem_bot] at hv_ker
  exact hv_ne hv_ker

/-- Effective dimension bound over any infinite field `k` (strong induction on `s`). -/
private theorem finrank_effective_le_two_mul_infinite {k : Type*} [Field k] [Infinite k] :
    ∀ (s : ℕ) {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
      (τ : V [⋀^Fin s]→ₗ[k] k),
      τ ≠ 0 → IsEffective τ →
      Module.finrank k (SingleFormAlgebra τ) < 2 ^ (s + 1) →
      Module.finrank k V ≤ 2 * s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro V _ _ _ τ hτ heff hsmall
    match s with
    | 0 =>
      have htop : contractionKer τ = ⊤ := by
        rw [eq_top_iff]; intro v _ y
        have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
        rw [← ExteriorAlgebra.ιMulti_span k] at hy
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
          (fun c _ _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hy
        rintro _ ⟨⟨n, w⟩, rfl⟩
        have hmul : ExteriorAlgebra.ι k v * ExteriorAlgebra.ιMulti k n w =
            ExteriorAlgebra.ιMulti k (n + 1) (Fin.cons v w) := by
          rw [ExteriorAlgebra.ιMulti_succ_apply]; rfl
        rw [hmul]; exact formEval_ιMulti_of_ne τ (Nat.succ_ne_zero n) _
      have hbot : (⊤ : Submodule k V) = ⊥ := htop.symm.trans heff
      have h0 : Module.finrank k V = 0 := by
        rw [← finrank_top k V, hbot, finrank_bot]
      omega
    | 1 =>
      let f : V →ₗ[k] k :=
        { toFun := fun v => τ (fun _ => v)
          map_add' := fun u v => by
            have h1 : (fun _ : Fin 1 => u + v) = Function.update (fun _ : Fin 1 => u) 0 (u + v) := by
              ext i; fin_cases i; rfl
            have h2 : Function.update (fun _ : Fin 1 => u) 0 v = (fun _ : Fin 1 => v) := by
              ext i; fin_cases i; rfl
            rw [h1, τ.map_update_add, Function.update_eq_self, h2]
          map_smul' := fun c v => by
            have h1 : (fun _ : Fin 1 => c • v) = Function.update (fun _ : Fin 1 => v) 0 (c • v) := by
              ext i; fin_cases i; rfl
            rw [h1, τ.map_update_smul, Function.update_eq_self]; rfl }
      have hker : LinearMap.ker f = ⊥ := by
        rw [← heff]; ext v
        rw [LinearMap.mem_ker, mem_contractionKer_iff_curryLeft]
        constructor
        · intro hv; ext w
          have hc : Matrix.vecCons v w = (fun _ : Fin 1 => v) := by ext i; fin_cases i; rfl
          change τ (Matrix.vecCons v w) = 0; rw [hc]; exact hv
        · intro hv
          have h0 := congrFun (congrArg DFunLike.coe hv) Fin.elim0
          have hc : Matrix.vecCons v Fin.elim0 = (fun _ : Fin 1 => v) := by ext i; fin_cases i; rfl
          change τ (fun _ : Fin 1 => v) = 0; rw [← hc]; exact h0
      have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_self] at hle
      omega
    | 2 =>
      -- Degree 0 (dim 1) + degree 1 (dim finrank V) + degree 2 (dim 1) ≤ finrank (SingleFormAlgebra τ) < 8
      have h2_plus : Module.finrank k V + 2 ≤ Module.finrank k (SingleFormAlgebra τ) := by
        have hex : ∃ w : Fin 2 → V, τ w ≠ 0 := by
          by_contra hall; push Not at hall; exact hτ (AlternatingMap.ext hall)
        obtain ⟨w, hw⟩ := hex
        let bV : Module.Basis (Fin (Module.finrank k V)) k V := Module.finBasis k V
        let T := Submodule.span k ({τ} : Set (V [⋀^Fin 2]→ₗ[k] k))
        let Idx := Unit ⊕ Fin (Module.finrank k V) ⊕ Unit
        let elem : Idx → ExteriorAlgebra k V
          | Sum.inl () => 1
          | Sum.inr (Sum.inl i) => ExteriorAlgebra.ι k (bV i)
          | Sum.inr (Sum.inr ()) => ExteriorAlgebra.ιMulti k 2 w
        let mkElem : Idx → SingleFormAlgebra τ := fun x => Submodule.Quotient.mk (elem x)
        have hli : LinearIndependent k mkElem := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hmem : ∑ x : Idx, g x • elem x ∈ formIdealSubmodule T := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change (formIdealSubmodule T).mkQ (∑ x : Idx, g x • elem x) = 0
            rw [map_sum]
            simpa [mkElem, map_smul] using hg
          have hι_pow1 : ∀ u : V, ExteriorAlgebra.ι k u ∈ ⋀[k]^1 V := fun u => by
            refine ExteriorAlgebra.ιMulti_range k 1 ⟨![u], ?_⟩
            rw [ExteriorAlgebra.ιMulti_succ_apply]
            have h0 : Matrix.vecTail ![u] = ![] := by ext i; exact i.elim0
            rw [h0, ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl
          have hsplit : ∑ x : Idx, g x • elem x =
              g (Sum.inl ()) • (1 : ExteriorAlgebra k V) +
              ExteriorAlgebra.ι k (∑ i : Fin (Module.finrank k V), g (Sum.inr (Sum.inl i)) • bV i) +
              g (Sum.inr (Sum.inr ())) • ExteriorAlgebra.ιMulti k 2 w := by
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
              Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit), map_sum]
            simp only [elem, map_smul, add_assoc]
          rw [hsplit] at hmem
          have hev := (mem_formIdealSubmodule_singleton τ _).mp hmem
          -- Degree 2: test against 1
          have hg2 : g (Sum.inr (Sum.inr ())) = 0 := by
            have h0 := hev 1
            rw [mul_one, map_add, map_add, map_smul, map_smul] at h0
            have hdeg0 : formEval τ (1 : ExteriorAlgebra k V) = 0 :=
              formEval_eq_zero_of_mem_exteriorPower_ne τ (by omega : 0 ≠ 2)
                (ExteriorAlgebra.ιMulti_range k 0 ⟨Fin.elim0, ExteriorAlgebra.ιMulti_zero_apply _⟩)
            have hdeg1 : formEval τ (ExteriorAlgebra.ι k (∑ i, g (Sum.inr (Sum.inl i)) • bV i)) = 0 :=
              formEval_eq_zero_of_mem_exteriorPower_ne τ (by omega : 1 ≠ 2) (hι_pow1 _)
            rw [hdeg0, hdeg1, smul_zero, zero_add, zero_add, formEval_ιMulti, smul_eq_mul] at h0
            exact (mul_eq_zero.mp h0).resolve_right hw
          -- Degree 0: test against ιMulti 2 w
          have hg0 : g (Sum.inl ()) = 0 := by
            have h0 := hev (ExteriorAlgebra.ιMulti k 2 w)
            rw [add_mul, add_mul, map_add, map_add, smul_mul_assoc, smul_mul_assoc, one_mul,
              map_smul, map_smul] at h0
            have hdeg3 : formEval τ (ExteriorAlgebra.ι k (∑ i, g (Sum.inr (Sum.inl i)) • bV i) *
                ExteriorAlgebra.ιMulti k 2 w) = 0 :=
              formEval_eq_zero_of_mem_exteriorPower_ne τ (by omega : 1 + 2 ≠ 2)
                (SetLike.GradedMul.mul_mem (hι_pow1 _)
                  (ExteriorAlgebra.ιMulti_range k 2 ⟨w, rfl⟩))
            have hdeg4 : formEval τ (ExteriorAlgebra.ιMulti k 2 w * ExteriorAlgebra.ιMulti k 2 w) = 0 :=
              formEval_eq_zero_of_mem_exteriorPower_ne τ (by omega : 2 + 2 ≠ 2)
                (SetLike.GradedMul.mul_mem (ExteriorAlgebra.ιMulti_range k 2 ⟨w, rfl⟩)
                  (ExteriorAlgebra.ιMulti_range k 2 ⟨w, rfl⟩))
            rw [hdeg3, hdeg4, smul_zero, add_zero, add_zero, formEval_ιMulti, smul_eq_mul] at h0
            exact (mul_eq_zero.mp h0).resolve_right hw
          -- Degree 1: remaining vector is in contractionKer τ = ⊥!
          have hv_eq0 : ∑ i : Fin (Module.finrank k V), g (Sum.inr (Sum.inl i)) • bV i = 0 := by
            rw [hg0, hg2, zero_smul, zero_smul, zero_add, add_zero] at hev
            have hv_ker : ∑ i : Fin (Module.finrank k V), g (Sum.inr (Sum.inl i)) • bV i ∈ contractionKer τ := hev
            rwa [heff, Submodule.mem_bot] at hv_ker
          have hg1 := Fintype.linearIndependent_iff.mp bV.linearIndependent _ hv_eq0
          intro x
          rcases x with ⟨⟩ | (i | ⟨⟩)
          · exact hg0
          · exact hg1 i
          · exact hg2
        have : Module.Finite k (ExteriorAlgebra k V) :=
          Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
        have : Module.Finite k (SingleFormAlgebra τ) := Module.Finite.quotient _ _
        have hle := hli.fintype_card_le_finrank
        simp only [Idx, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hle
        omega
      have hev := even_finrank_quotient_contractionKer_two (Module.finrank k V) rfl τ
      rw [heff] at hev
      have hquot : Module.finrank k (V ⧸ (⊥ : Submodule k V)) = Module.finrank k V := by
        have h := Submodule.finrank_quotient_add_finrank (⊥ : Submodule k V)
        rw [finrank_bot, add_zero] at h; exact h
      rw [hquot] at hev
      rcases hev with ⟨m, hm⟩
      omega
    | m' + 3 =>
      -- s = m' + 3 = (m' + 2) + 1; define B : V →ₗ[k] (V →ₗ[k] (V [⋀^Fin (m' + 1)]→ₗ[k] k))
      let B : V →ₗ[k] (V →ₗ[k] (V [⋀^Fin (m' + 1)]→ₗ[k] k)) :=
        { toFun := fun x => ThreeForms.contractForm (τ.curryLeft x)
          map_add' := fun x y => by ext u w; simp [ThreeForms.contractForm]
          map_smul' := fun c x => by ext u w; simp [ThreeForms.contractForm] }
      obtain ⟨x, hmax⟩ := ThreeForms.exists_max_rank B
      let Z : Submodule k V := LinearMap.ker (B x)
      have hZ_eq : Z = contractionKer (τ.curryLeft x) := ThreeForms.ker_contractForm (τ.curryLeft x)
      have hfv : ∀ u : V, ∀ z ∈ Z, B u z ∈ LinearMap.range (B x) :=
        fun u _ hz => ThreeForms.first_variation_range B x hmax u hz
      have hZ_iso : IsIsotropic τ Z := by
        rw [ThreeForms.isIsotropic_iff_curryLeft₂]
        intro z1 hz1 z2 hz2
        ext w
        let u : V := w 0
        let w' : Fin m' → V := Fin.tail w
        have hw_eq : w = Matrix.vecCons u w' := (Fin.cons_self_tail w).symm
        rw [hw_eq]
        change (((τ.curryLeft z1).curryLeft z2).curryLeft u) w' = 0
        have h1 : ((τ.curryLeft z1).curryLeft z2).curryLeft u =
            - (((τ.curryLeft z1).curryLeft u).curryLeft z2) :=
          ThreeForms.curryLeft_swap (τ.curryLeft z1) z2 u
        have h2 : (τ.curryLeft z1).curryLeft u = - ((τ.curryLeft u).curryLeft z1) :=
          ThreeForms.curryLeft_swap τ z1 u
        have h3 : ((τ.curryLeft z1).curryLeft z2).curryLeft u =
            ((τ.curryLeft u).curryLeft z1).curryLeft z2 := by
          rw [h1, h2]; ext t; simp [neg_neg]
        obtain ⟨v, hv⟩ := hfv u z1 hz1
        have hbu : (τ.curryLeft u).curryLeft z1 = (τ.curryLeft x).curryLeft v := hv.symm
        have h4 : ((τ.curryLeft x).curryLeft v).curryLeft z2 =
            - (((τ.curryLeft x).curryLeft z2).curryLeft v) :=
          ThreeForms.curryLeft_swap (τ.curryLeft x) v z2
        have hz2_zero : (τ.curryLeft x).curryLeft z2 = 0 := hz2
        rw [h3, hbu, h4, hz2_zero]
        simp
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hBx0 : B x = 0 := by rw [hx0, map_zero]
        have hB_all0 : ∀ y : V, B y = 0 := by
          intro y
          have hle := hmax y
          rw [hBx0, LinearMap.range_zero, finrank_bot] at hle
          have hbot : LinearMap.range (B y) = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
          ext v w
          have hmem : B y v ∈ (⊥ : Submodule k _) := hbot ▸ LinearMap.mem_range_self (B y) v
          rw [Submodule.mem_bot] at hmem
          exact congrFun (congrArg DFunLike.coe hmem) w
        apply hτ
        ext u
        have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe (hB_all0 (u 0))) (u 1)))
          (Fin.tail (Fin.tail u))
        have hu_eq : Matrix.vecCons (u 0) (Matrix.vecCons (u 1) (Fin.tail (Fin.tail u))) = u := by
          ext i
          refine Fin.cases rfl (fun i1 => ?_) i
          refine Fin.cases rfl (fun i2 => rfl) i1
        simpa [B, ThreeForms.contractForm, hu_eq] using h0
      let α : V [⋀^Fin (m' + 2)]→ₗ[k] k := τ.curryLeft x
      have hα_ne : α ≠ 0 := by
        intro hα0
        have hx_ker : x ∈ contractionKer τ := (mem_contractionKer_iff_curryLeft τ x).mpr hα0
        rw [heff, Submodule.mem_bot] at hx_ker
        exact hx_ne hx_ker
      have hx_mem_Z : x ∈ Z := by
        change (τ.curryLeft x).curryLeft x = 0
        exact ThreeForms.curryLeft_self τ x
      have hZ_le2 : Module.finrank k Z ≤ 2 := by
        by_contra hgt
        have hZ3 : 3 ≤ Module.finrank k Z := by omega
        let TZ := Z.map (ThreeForms.contractForm τ)
        have hcf_inj : Function.Injective (ThreeForms.contractForm τ) := by
          rw [← LinearMap.ker_eq_bot, ThreeForms.ker_contractForm, heff]
        have hTZ3 : 3 ≤ Module.finrank k TZ := by
          let toTZ : Z →ₗ[k] TZ :=
            { toFun := fun v => ⟨ThreeForms.contractForm τ v.1, ⟨v.1, v.2, rfl⟩⟩
              map_add' := fun _ _ => Subtype.ext (map_add (ThreeForms.contractForm τ) _ _)
              map_smul' := fun c _ => Subtype.ext (map_smul (ThreeForms.contractForm τ) c _) }
          have hbij : Function.Bijective toTZ :=
            ⟨fun a b h => Subtype.ext (hcf_inj (congrArg Subtype.val h)),
             fun ⟨_, ⟨v, hv, rfl⟩⟩ => ⟨⟨v, hv⟩, rfl⟩⟩
          rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective toTZ hbij)]
          exact hZ3
        have hTZ_small : Module.finrank k (FormAlgebra TZ) < 2 ^ (m' + 3) := by
          have h2le : 2 * Module.finrank k (FormAlgebra TZ) ≤ Module.finrank k (SingleFormAlgebra τ) :=
            ThreeForms.two_mul_finrank_isotropic_contraction_le τ Z hZ_iso
          have hpow : 2 ^ (m' + 3 + 1) = 2 * 2 ^ (m' + 3) := by rw [pow_succ, mul_comm]
          omega
        have hdimQ := ThreeForms.finrank_quotient_commonContractionKer_eq_of_three_forms
          (by omega : 1 ≤ m' + 2) TZ hTZ3 hTZ_small
        have hcomm_eq : commonContractionKer TZ = Z := by
          apply le_antisymm
          · intro v hv
            rw [hZ_eq]
            rw [commonContractionKer, Submodule.mem_iInf] at hv
            exact hv ⟨α, ⟨x, hx_mem_Z, rfl⟩⟩
          · intro v hv
            rw [commonContractionKer, Submodule.mem_iInf]
            rintro ⟨_, ⟨z', hz', rfl⟩⟩ y
            change formEval (τ.curryLeft z') (ExteriorAlgebra.ι k v * y) = 0
            rw [← formEval_ι_mul, ← mul_assoc]
            exact hZ_iso z' hz' v hv y
        rw [hcomm_eq] at hdimQ
        obtain ⟨σ, hσ⟩ := (contractionKer α).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
        obtain ⟨hα'_eff, hα'_dim⟩ := ThreeForms.descend_singleForm α σ hσ
        have hα'_ne : α.compLinearMap σ ≠ 0 := by
          intro h0
          apply hα_ne
          have h0alg : Module.finrank k (SingleFormAlgebra (α.compLinearMap σ)) = 0 := by
            rw [h0]
            have htop : formIdealSubmodule (Submodule.span k ({(0 : (V ⧸ contractionKer α) [⋀^Fin (m' + 2)]→ₗ[k] k)} : Set _)) = ⊤ := by
              rw [eq_top_iff]; intro u _ w η hη
              rw [Submodule.mem_span_singleton] at hη
              rcases hη with ⟨c, rfl⟩
              rw [smul_zero, formEval_zero]; rfl
            change Module.finrank k (ExteriorAlgebra k _ ⧸ formIdealSubmodule _) = 0
            rw [htop]
            have : Subsingleton (ExteriorAlgebra k (V ⧸ contractionKer α) ⧸ (⊤ : Submodule k _)) :=
              Submodule.Quotient.subsingleton_iff.mpr rfl
            exact Module.finrank_zero_of_subsingleton
          rw [h0alg] at hα'_dim
          -- SingleFormAlgebra α has finrank ≥ 1 since α ≠ 0!
          have hex : ∃ w : Fin (m' + 2) → V, α w ≠ 0 := by
            by_contra hall; push Not at hall; exact hα_ne (AlternatingMap.ext hall)
          obtain ⟨w, hw⟩ := hex
          have hne0 : (Submodule.Quotient.mk (1 : ExteriorAlgebra k V) : SingleFormAlgebra α) ≠ 0 := by
            intro hq0
            rw [Submodule.Quotient.mk_eq_zero] at hq0
            have := (mem_formIdealSubmodule_singleton α 1).mp hq0 (ExteriorAlgebra.ιMulti k (m' + 2) w)
            rw [one_mul, formEval_ιMulti] at this
            exact hw this
          have : Module.Finite k (ExteriorAlgebra k V) :=
            Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
          have : Module.Finite k (SingleFormAlgebra α) := Module.Finite.quotient _ _
          have hpos : 0 < Module.finrank k (SingleFormAlgebra α) :=
            Module.finrank_pos_iff.mpr ⟨⟨_, 0, hne0⟩⟩
          omega
        have hdimQ' : Module.finrank k (V ⧸ contractionKer α) = (m' + 2) + 1 := by
          rw [← hZ_eq]; exact hdimQ
        exact not_isEffective_of_finrank_eq_succ hdimQ' (α.compLinearMap σ) hα'_ne hα'_eff
      -- Descend α to V ⧸ contractionKer α (= V ⧸ Z) and apply IH at m' + 2!
      obtain ⟨σ, hσ⟩ := (contractionKer α).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
      obtain ⟨hα'_eff, hα'_dim⟩ := ThreeForms.descend_singleForm α σ hσ
      have hα'_small : Module.finrank k (SingleFormAlgebra (α.compLinearMap σ)) < 2 ^ (m' + 2 + 1) := by
        rw [hα'_dim]
        have h2le := two_mul_finrank_contraction_le (Submodule.span k ({τ} : Set _)) x
        have hmap : (Submodule.span k ({τ} : Set _)).map (contractAt x) = Submodule.span k ({α} : Set _) := by
          rw [Submodule.map_span, Set.image_singleton]; rfl
        rw [hmap] at h2le
        change 2 * Module.finrank k (SingleFormAlgebra α) ≤ Module.finrank k (SingleFormAlgebra τ) at h2le
        have hpow : 2 ^ (m' + 3 + 1) = 2 * 2 ^ (m' + 2 + 1) := by rw [pow_succ, mul_comm]
        omega
      have hα'_ne : α.compLinearMap σ ≠ 0 := by
        intro h0
        have h0alg : Module.finrank k (SingleFormAlgebra (α.compLinearMap σ)) = 0 := by
          rw [h0]
          have htop : formIdealSubmodule (Submodule.span k ({(0 : (V ⧸ contractionKer α) [⋀^Fin (m' + 2)]→ₗ[k] k)} : Set _)) = ⊤ := by
            rw [eq_top_iff]; intro u _ w η hη
            rw [Submodule.mem_span_singleton] at hη
            rcases hη with ⟨c, rfl⟩
            rw [smul_zero, formEval_zero]; rfl
          change Module.finrank k (ExteriorAlgebra k _ ⧸ formIdealSubmodule _) = 0
          rw [htop]
          have : Subsingleton (ExteriorAlgebra k (V ⧸ contractionKer α) ⧸ (⊤ : Submodule k _)) :=
            Submodule.Quotient.subsingleton_iff.mpr rfl
          exact Module.finrank_zero_of_subsingleton
        rw [h0alg] at hα'_dim
        have hex : ∃ w : Fin (m' + 2) → V, α w ≠ 0 := by
          by_contra hall; push Not at hall; exact hα_ne (AlternatingMap.ext hall)
        obtain ⟨w, hw⟩ := hex
        have hne0 : (Submodule.Quotient.mk (1 : ExteriorAlgebra k V) : SingleFormAlgebra α) ≠ 0 := by
          intro hq0
          rw [Submodule.Quotient.mk_eq_zero] at hq0
          have := (mem_formIdealSubmodule_singleton α 1).mp hq0 (ExteriorAlgebra.ιMulti k (m' + 2) w)
          rw [one_mul, formEval_ιMulti] at this
          exact hw this
        have : Module.Finite k (ExteriorAlgebra k V) :=
          Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
        have : Module.Finite k (SingleFormAlgebra α) := Module.Finite.quotient _ _
        have hpos : 0 < Module.finrank k (SingleFormAlgebra α) :=
          Module.finrank_pos_iff.mpr ⟨⟨_, 0, hne0⟩⟩
        omega
      have hih := ih (m' + 2) (by omega) (α.compLinearMap σ) hα'_ne hα'_eff hα'_small
      have hq := Submodule.finrank_quotient_add_finrank (contractionKer α)
      rw [← hZ_eq] at hq hih
      omega

private noncomputable def monomMultilinear {E : Type*} [CommRing E] {n m : ℕ}
    (f : Fin m → Fin n) :
    MultilinearMap (RingHom.id E) (fun _ : Fin m => Fin n → E) E :=
  (MultilinearMap.mkPiAlgebra E (Fin m) E).compLinearMap
    (fun r => LinearMap.proj (R := E) (φ := fun _ : Fin n => E) (f r))

private noncomputable def baseChangeForm {k : Type*} [Field k]
    (E : Type*) [CommRing E] [Algebra k E] {n m : ℕ}
    (τ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) :
    (Fin n → E) [⋀^Fin m]→ₗ[E] E :=
  { ∑ f : Fin m → Fin n,
      algebraMap k E (τ (fun r => Pi.single (f r) 1)) • monomMultilinear (E := E) f with
    toFun := fun v =>
      (∑ f : Fin m → Fin n,
        algebraMap k E (τ (fun r => Pi.single (f r) 1)) • monomMultilinear (E := E) f) v
    map_eq_zero_of_eq' := fun v i j hv hij => by
      classical
      simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, monomMultilinear,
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

private theorem baseChangeForm_apply {k : Type*} [Field k]
    (E : Type*) [CommRing E] [Algebra k E] {n m : ℕ}
    (τ : (Fin n → k) [⋀^Fin m]→ₗ[k] k) (v : Fin m → (Fin n → E)) :
    baseChangeForm E τ v =
      ∑ f : Fin m → Fin n,
        algebraMap k E (τ (fun r => Pi.single (f r) 1)) * ∏ r : Fin m, v r (f r) := by
  simp [baseChangeForm, monomMultilinear, smul_eq_mul]

private theorem baseChangeForm_stdBasis {k : Type*} [Field k]
    (E : Type*) [CommRing E] [Algebra k E] {n m : ℕ}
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

private theorem baseChangeForm_algebraMap {k : Type*} [Field k]
    (E : Type*) [CommRing E] [Algebra k E] {n m : ℕ}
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
  let rhs : (Fin n → k) [⋀^Fin m]→ₗ[k] E := (Algebra.linearMap k E).compAlternatingMap τ
  have heq : lhs = rhs := by
    apply (Pi.basisFun k (Fin n)).ext_alternating
    intro g _
    have hcomp : (Pi.basisFun k (Fin n)) ∘ g = fun r => (Pi.single (g r) (1 : k) : Fin n → k) := by
      ext r a; simp
    change lhs ((Pi.basisFun k (Fin n)) ∘ g) = rhs ((Pi.basisFun k (Fin n)) ∘ g)
    rw [hcomp]
    change baseChangeForm E τ (fun r a => algebraMap k E ((Pi.single (g r) (1 : k) : Fin n → k) a)) =
      algebraMap k E (τ (fun r => Pi.single (g r) 1))
    have hsingle : (fun r a => algebraMap k E ((Pi.single (g r) (1 : k) : Fin n → k) a)) =
        (fun r => (Pi.single (g r) (1 : E) : Fin n → E)) := by
      ext r a; by_cases ha : a = g r <;> simp [ha]
    rw [hsingle, baseChangeForm_stdBasis]
  exact congrFun (congrArg DFunLike.coe heq) w

/-- Effective dimension bound (Section 6.1 auxiliary bound): over a field of char ≠ 2,
if `τ` is a nonzero alternating `s`-form on its effective space `D` with `dim M(τ) < 2^(s+1)`,
then `dim D ≤ 2 * s`. -/
theorem finrank_effective_le_two_mul {k : Type*} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] (h2 : (2 : k) ≠ 0)
    {s : ℕ} (τ : V [⋀^Fin s]→ₗ[k] k) (hτ : τ ≠ 0) (heff : IsEffective τ)
    (hsmall : Module.finrank k (SingleFormAlgebra τ) < 2 ^ (s + 1)) :
    Module.finrank k V ≤ 2 * s := by
  classical
  let _ := h2
  -- Handle s = 0 directly
  cases s with
  | zero =>
    have htop : contractionKer τ = ⊤ := by
      rw [eq_top_iff]; intro v _ y
      have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
      rw [← ExteriorAlgebra.ιMulti_span k] at hy
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
        (fun c _ _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hy
      rintro _ ⟨⟨n, w⟩, rfl⟩
      have hmul : ExteriorAlgebra.ι k v * ExteriorAlgebra.ιMulti k n w =
          ExteriorAlgebra.ιMulti k (n + 1) (Fin.cons v w) := by
        rw [ExteriorAlgebra.ιMulti_succ_apply]; rfl
      rw [hmul]; exact formEval_ιMulti_of_ne τ (Nat.succ_ne_zero n) _
    have hbot : (⊤ : Submodule k V) = ⊥ := htop.symm.trans heff
    rw [← finrank_top k V, hbot, finrank_bot]
  | succ m =>
    -- Transfer to Fin n → k via basis of V
    set n := Module.finrank k V
    let bV : Module.Basis (Fin n) k V := Module.finBasis k V
    let eV : (Fin n → k) ≃ₗ[k] V := bV.equivFun.symm
    let τ_pi : (Fin n → k) [⋀^Fin (m + 1)]→ₗ[k] k := τ.compLinearMap eV.toLinearMap
    let liftE : ExteriorAlgebra k (Fin n → k) →ₐ[k] ExteriorAlgebra k V :=
      ExteriorAlgebra.lift k ⟨ExteriorAlgebra.ι k ∘ₗ eV.toLinearMap, fun x => ExteriorAlgebra.ι_sq_zero _⟩
    let liftEsym : ExteriorAlgebra k V →ₐ[k] ExteriorAlgebra k (Fin n → k) :=
      ExteriorAlgebra.lift k ⟨ExteriorAlgebra.ι k ∘ₗ eV.symm.toLinearMap, fun x => ExteriorAlgebra.ι_sq_zero _⟩
    have hliftE_ιMulti : ∀ (r : ℕ) (w : Fin r → (Fin n → k)),
        liftE (ExteriorAlgebra.ιMulti k r w) = ExteriorAlgebra.ιMulti k r (eV ∘ w) := by
      intro r w; induction r with
      | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
      | succ r ih =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul, ih]
        simp [liftE]; rfl
    have hlift_inv1 : ∀ x : ExteriorAlgebra k (Fin n → k), liftEsym (liftE x) = x := by
      intro x
      have hx : x ∈ (⊤ : Submodule k (ExteriorAlgebra k (Fin n → k))) := trivial
      rw [← ExteriorAlgebra.ιMulti_span k] at hx
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add, map_add, ha, hb])
        (fun _ _ _ ha => by rw [map_smul, map_smul, ha]) hx
      rintro _ ⟨⟨r, w⟩, rfl⟩
      dsimp only
      rw [hliftE_ιMulti]
      induction r with
      | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
      | succ r ih =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul]
        have htail : Matrix.vecTail (eV ∘ w) = eV ∘ Matrix.vecTail w := rfl
        rw [htail, ih]
        simp [liftEsym, ExteriorAlgebra.ιMulti_succ_apply]
    have hlift_inv2 : ∀ y : ExteriorAlgebra k V, liftE (liftEsym y) = y := by
      intro y
      have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
      rw [← ExteriorAlgebra.ιMulti_span k] at hy
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add, map_add, ha, hb])
        (fun _ _ _ ha => by rw [map_smul, map_smul, ha]) hy
      rintro _ ⟨⟨r, w⟩, rfl⟩
      dsimp only
      induction r with
      | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
      | succ r ih =>
        rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, map_mul, ih]
        simp [liftE, liftEsym]
    have hformEval_liftE : ∀ x : ExteriorAlgebra k (Fin n → k), formEval τ (liftE x) = formEval τ_pi x := by
      intro x
      have hx : x ∈ (⊤ : Submodule k (ExteriorAlgebra k (Fin n → k))) := trivial
      rw [← ExteriorAlgebra.ιMulti_span k] at hx
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add, map_add, map_add, ha, hb])
        (fun _ _ _ ha => by rw [map_smul, map_smul, map_smul, ha]) hx
      rintro _ ⟨⟨r, w⟩, rfl⟩
      rw [hliftE_ιMulti]
      by_cases hr : r = m + 1
      · subst hr; rw [formEval_ιMulti, formEval_ιMulti]; rfl
      · rw [formEval_ιMulti_of_ne τ hr, formEval_ιMulti_of_ne τ_pi hr]
    have hτ_pi_ne : τ_pi ≠ 0 := by
      intro h0; apply hτ; ext w
      have hw : τ_pi (eV.symm ∘ w) = 0 := by rw [h0]; rfl
      simpa [τ_pi, Function.comp_def] using hw
    have hτ_pi_eff : IsEffective τ_pi := by
      rw [IsEffective, eq_bot_iff]; intro v hv
      rw [Submodule.mem_bot]
      have hev : eV v ∈ contractionKer τ := by
        intro y
        rw [← hlift_inv2 y]
        have h1 : ExteriorAlgebra.ι k (eV v) * liftE (liftEsym y) = liftE (ExteriorAlgebra.ι k v * liftEsym y) := by
          rw [map_mul]; simp [liftE]
        rw [h1, hformEval_liftE]
        exact hv (liftEsym y)
      rw [heff, Submodule.mem_bot] at hev
      exact eV.injective (by simpa using hev)
    have hτ_pi_dim : Module.finrank k (SingleFormAlgebra τ_pi) = Module.finrank k (SingleFormAlgebra τ) := by
      let Ipi := formIdealSubmodule (Submodule.span k ({τ_pi} : Set _))
      let Iτ := formIdealSubmodule (Submodule.span k ({τ} : Set _))
      let f1 : SingleFormAlgebra τ_pi →ₗ[k] SingleFormAlgebra τ :=
        Submodule.liftQ Ipi (Iτ.mkQ.comp liftE.toLinearMap) (by
          intro x hx
          rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, mem_formIdealSubmodule_singleton]
          rw [mem_formIdealSubmodule_singleton] at hx
          intro y
          rw [← hlift_inv2 y, ← map_mul, hformEval_liftE]
          exact hx (liftEsym y))
      let f2 : SingleFormAlgebra τ →ₗ[k] SingleFormAlgebra τ_pi :=
        Submodule.liftQ Iτ (Ipi.mkQ.comp liftEsym.toLinearMap) (by
          intro y hy
          rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, mem_formIdealSubmodule_singleton]
          rw [mem_formIdealSubmodule_singleton] at hy
          intro x
          rw [← hformEval_liftE, map_mul, hlift_inv2]
          exact hy (liftE x))
      let eAlg : SingleFormAlgebra τ_pi ≃ₗ[k] SingleFormAlgebra τ :=
        LinearEquiv.ofLinearMap f1 f2
          (LinearMap.ext fun q => by
            obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            change f1 (f2 (Iτ.mkQ y)) = Iτ.mkQ y
            simp only [f1, f2, Submodule.liftQ_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
              Submodule.mkQ_apply, hlift_inv2])
          (LinearMap.ext fun q => by
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            change f2 (f1 (Ipi.mkQ x)) = Ipi.mkQ x
            simp only [f1, f2, Submodule.liftQ_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
              Submodule.mkQ_apply, hlift_inv1])
      exact LinearEquiv.finrank_eq eAlg
    -- Base change τ_pi to K := AlgebraicClosure k (which is Infinite!)
    let K := AlgebraicClosure k
    let τ_K : (Fin n → K) [⋀^Fin (m + 1)]→ₗ[K] K := baseChangeForm K τ_pi
    have hτ_K_ne : τ_K ≠ 0 := by
      intro h0; apply hτ_pi_ne
      apply (Pi.basisFun k (Fin n)).ext_alternating
      intro g _
      have hcomp : (Pi.basisFun k (Fin n)) ∘ g = fun r => (Pi.single (g r) (1 : k) : Fin n → k) := by
        ext r a; simp
      change τ_pi ((Pi.basisFun k (Fin n)) ∘ g) = 0
      rw [hcomp]
      have hg0 : τ_K (fun r => Pi.single (g r) (1 : K)) = 0 := by rw [h0]; rfl
      rw [baseChangeForm_stdBasis] at hg0
      exact (algebraMap k K).injective (by simpa using hg0)
    have hτ_K_eff : IsEffective τ_K := by
      rw [IsEffective, eq_bot_iff]; intro v hv
      rw [Submodule.mem_bot]
      rw [mem_contractionKer_iff_curryLeft] at hv
      let L : (Fin n → k) →ₗ[k] ((Fin m → Fin n) → k) :=
        { toFun := fun u g => τ_pi (Matrix.vecCons u (fun r => Pi.single (g r) 1))
          map_add' := fun u1 u2 => by
            ext g
            have h1 : Matrix.vecCons (u1 + u2) (fun r => (Pi.single (g r) 1 : Fin n → k)) =
                Function.update (Matrix.vecCons u1 (fun r => Pi.single (g r) 1)) 0 (u1 + u2) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h2 : Function.update (Matrix.vecCons u1 (fun r => (Pi.single (g r) 1 : Fin n → k))) 0 u1 =
                Matrix.vecCons u1 (fun r => Pi.single (g r) 1) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h3 : Function.update (Matrix.vecCons u1 (fun r => (Pi.single (g r) 1 : Fin n → k))) 0 u2 =
                Matrix.vecCons u2 (fun r => Pi.single (g r) 1) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [h1, τ_pi.map_update_add, h2, h3]; rfl
          map_smul' := fun c u => by
            ext g
            have h1 : Matrix.vecCons (c • u) (fun r => (Pi.single (g r) 1 : Fin n → k)) =
                Function.update (Matrix.vecCons u (fun r => Pi.single (g r) 1)) 0 (c • u) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            have h2 : Function.update (Matrix.vecCons u (fun r => (Pi.single (g r) 1 : Fin n → k))) 0 u =
                Matrix.vecCons u (fun r => Pi.single (g r) 1) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [h1, τ_pi.map_update_smul, h2]; rfl }
      have hL_inj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        have hu_ker : u ∈ contractionKer τ_pi := by
          rw [mem_contractionKer_iff_curryLeft]
          apply (Pi.basisFun k (Fin n)).ext_alternating
          intro g _
          have hcomp : (Pi.basisFun k (Fin n)) ∘ g = fun r => (Pi.single (g r) (1 : k) : Fin n → k) := by
            ext r a; simp
          change τ_pi (Matrix.vecCons u ((Pi.basisFun k (Fin n)) ∘ g)) = 0
          rw [hcomp]
          change L u g = 0; rw [hu]; rfl
        rwa [hτ_pi_eff, Submodule.mem_bot] at hu_ker
      obtain ⟨R, hRL⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL_inj)
      ext a
      have hv_g : ∀ g : Fin m → Fin n,
          ∑ i : Fin n, v i * algebraMap k K (L (Pi.single i 1) g) = 0 := by
        intro g
        have h0 := congrFun (congrArg DFunLike.coe hv) (fun r => Pi.single (g r) (1 : K))
        change τ_K (Matrix.vecCons v (fun r => Pi.single (g r) (1 : K))) = 0 at h0
        have hv_sum : v = ∑ i : Fin n, v i • (Pi.single i (1 : K) : Fin n → K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hlin : τ_K (Matrix.vecCons v (fun r => Pi.single (g r) (1 : K))) =
            ∑ i : Fin n, v i * τ_K (Matrix.vecCons (Pi.single i (1 : K)) (fun r => Pi.single (g r) (1 : K))) := by
          have happ : ∀ (S : Finset (Fin n)),
              τ_K.curryLeft (∑ i ∈ S, v i • (Pi.single i (1 : K) : Fin n → K)) (fun r => Pi.single (g r) (1 : K)) =
              ∑ i ∈ S, v i * τ_K (Matrix.vecCons (Pi.single i (1 : K)) (fun r => Pi.single (g r) (1 : K))) := by
            intro S
            induction S using Finset.cons_induction with
            | empty =>
              rw [Finset.sum_empty, Finset.sum_empty]
              exact τ_K.map_coord_zero 0 rfl
            | cons b s hb ihs =>
              rw [Finset.sum_cons, Finset.sum_cons, ← ihs]
              let v1 : Fin n → K := v b • (Pi.single b (1 : K) : Fin n → K)
              let v2 : Fin n → K := ∑ i ∈ s, v i • (Pi.single i (1 : K) : Fin n → K)
              let rest : Fin m → (Fin n → K) := fun r => (Pi.single (g r) (1 : K) : Fin n → K)
              have h1 : Matrix.vecCons (v1 + v2) rest =
                  Function.update (Matrix.vecCons v1 rest) 0 (v1 + v2) := by
                ext i; refine Fin.cases rfl (fun _ => rfl) i
              have h2 : Function.update (Matrix.vecCons v1 rest) 0 v1 =
                  Function.update (Matrix.vecCons (Pi.single b (1 : K)) rest) 0 v1 := by
                ext i; refine Fin.cases rfl (fun _ => rfl) i
              have h3 : Function.update (Matrix.vecCons (Pi.single b (1 : K)) rest) 0 (Pi.single b (1 : K)) =
                  Matrix.vecCons (Pi.single b (1 : K)) rest := by
                ext i; refine Fin.cases rfl (fun _ => rfl) i
              have h4 : Function.update (Matrix.vecCons v1 rest) 0 v2 = Matrix.vecCons v2 rest := by
                ext i; refine Fin.cases rfl (fun _ => rfl) i
              change τ_K (Matrix.vecCons (v1 + v2) rest) = _
              rw [h1, τ_K.map_update_add, h2, h4, τ_K.map_update_smul, h3]; rfl
          conv_lhs => rw [hv_sum]
          exact happ Finset.univ
        rw [hlin] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        let f : Fin (m + 1) → Fin n := Fin.cons i g
        have hf1 : Matrix.vecCons (Pi.single i (1 : K) : Fin n → K) (fun r => (Pi.single (g r) (1 : K) : Fin n → K)) =
            (fun r => (Pi.single (f r) (1 : K) : Fin n → K)) := by
          ext r; refine Fin.cases rfl (fun _ => rfl) r
        have hf2 : Matrix.vecCons (Pi.single i (1 : k) : Fin n → k) (fun r => (Pi.single (g r) (1 : k) : Fin n → k)) =
            (fun r => (Pi.single (f r) (1 : k) : Fin n → k)) := by
          ext r; refine Fin.cases rfl (fun _ => rfl) r
        change algebraMap k K (τ_pi (Matrix.vecCons (Pi.single i 1) (fun r => Pi.single (g r) 1))) = _
        rw [hf1, hf2, baseChangeForm_stdBasis]
      have hRL_id : ∀ i : Fin n,
          ∑ g : Fin m → Fin n, R (Pi.single g 1) a * L (Pi.single i 1) g =
            (Pi.single i (1 : k) : Fin n → k) a := by
        intro i
        have h1 : R (L (Pi.single i 1)) a = (Pi.single i (1 : k) : Fin n → k) a :=
          congrFun (LinearMap.congr_fun hRL (Pi.single i 1)) a
        have hL_exp : L (Pi.single i 1) = ∑ g : Fin m → Fin n, L (Pi.single i 1) g • (Pi.single g (1 : k) : (Fin m → Fin n) → k) := by
          ext g; simp [Finset.sum_apply, Pi.single_apply]
        rw [hL_exp, map_sum, Finset.sum_apply] at h1
        simpa [smul_eq_mul, mul_comm] using h1
      have hva : v a = ∑ i : Fin n, v i * algebraMap k K ((Pi.single i (1 : k) : Fin n → k) a) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [hia.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hva]
      calc ∑ i : Fin n, v i * algebraMap k K ((Pi.single i (1 : k) : Fin n → k) a)
          = ∑ i : Fin n, v i * ∑ g : Fin m → Fin n,
              algebraMap k K (R (Pi.single g 1) a) * algebraMap k K (L (Pi.single i 1) g) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← hRL_id i, map_sum]; congr 1; refine Finset.sum_congr rfl fun g _ => map_mul _ _ _
        _ = ∑ g : Fin m → Fin n, algebraMap k K (R (Pi.single g 1) a) *
              (∑ i : Fin n, v i * algebraMap k K (L (Pi.single i 1) g)) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => ?_
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by
              apply Finset.sum_eq_zero; intro g _
              rw [hv_g g, mul_zero]
    have hτ_K_dim : Module.finrank K (SingleFormAlgebra τ_K) ≤ Module.finrank k (SingleFormAlgebra τ_pi) := by
      have : Module.Finite k (ExteriorAlgebra k (Fin n → k)) :=
        Module.Finite.of_basis (Pi.basisFun k (Fin n)).ExteriorAlgebra
      have : Module.Finite k (SingleFormAlgebra τ_pi) := Module.Finite.quotient _ _
      have : Module.Finite K (ExteriorAlgebra K (Fin n → K)) :=
        Module.Finite.of_basis (Pi.basisFun K (Fin n)).ExteriorAlgebra
      have : Module.Finite K (SingleFormAlgebra τ_K) := Module.Finite.quotient _ _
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
      have hι_multi : ∀ (r : ℕ) (w : Fin r → (Fin n → k)),
          ι_alg (ExteriorAlgebra.ιMulti k r w) = ExteriorAlgebra.ιMulti K r (jVec ∘ w) := by
        intro r
        induction r with
        | zero => intro w; rw [ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply, map_one]
        | succ r ih =>
          intro w
          rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, hι_apply, ih]
          rw [ExteriorAlgebra.ιMulti_succ_apply]; rfl
      have hformEval_ι : ∀ x : ExteriorAlgebra k (Fin n → k),
          formEval τ_K (ι_alg x) = algebraMap k K (formEval τ_pi x) := by
        intro x
        have hx : x ∈ (⊤ : Submodule k (ExteriorAlgebra k (Fin n → k))) := trivial
        rw [← ExteriorAlgebra.ιMulti_span k] at hx
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])
          (fun c z _ ha => by
            have hsm : ι_alg (c • z) = algebraMap k K c • ι_alg z := by
              rw [map_smul, Algebra.smul_def, Algebra.smul_def]; rfl
            rw [hsm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, ha]) hx
        rintro _ ⟨⟨r, w⟩, rfl⟩
        rw [hι_multi]
        by_cases hr : r = m + 1
        · subst hr; rw [formEval_ιMulti, formEval_ιMulti]; exact baseChangeForm_algebraMap K τ_pi w
        · rw [formEval_ιMulti_of_ne τ_K hr, formEval_ιMulti_of_ne τ_pi hr, map_zero]
      -- Pick a k-basis B of SingleFormAlgebra τ_pi and lift to ExteriorAlgebra k (Fin n → k)
      set dA := Module.finrank k (SingleFormAlgebra τ_pi)
      let bA : Module.Basis (Fin dA) k (SingleFormAlgebra τ_pi) := Module.finBasis k (SingleFormAlgebra τ_pi)
      choose liftB hliftB using fun j : Fin dA => Submodule.Quotient.mk_surjective _ (bA j)
      let genK : Fin dA → SingleFormAlgebra τ_K := fun j => Submodule.Quotient.mk (ι_alg (liftB j))
      -- Show genK spans SingleFormAlgebra τ_K over K!
      have hspan : Submodule.span K (Set.range genK) = ⊤ := by
        let Ipi := formIdealSubmodule (Submodule.span k ({τ_pi} : Set _))
        let IK := formIdealSubmodule (Submodule.span K ({τ_K} : Set _))
        have hι_img_span : ∀ x : ExteriorAlgebra K (Fin n → K),
            x ∈ Submodule.span K (Set.range (fun z : ExteriorAlgebra k (Fin n → k) => ι_alg z)) := by
          intro x
          have hx : x ∈ (⊤ : Submodule K (ExteriorAlgebra K (Fin n → K))) := trivial
          rw [← ExteriorAlgebra.ιMulti_span K] at hx
          refine Submodule.span_induction ?_ (Submodule.zero_mem _)
            (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
            (fun c _ _ ha => Submodule.smul_mem _ c ha) hx
          rintro _ ⟨⟨r, w⟩, rfl⟩
          -- Expand each w i = ∑ a, w i a • Pi.single a 1 by induction on t ≤ r
          have hexp : ∀ t : ℕ, t ≤ r →
              ∀ u : Fin r → (Fin n → K),
              (∀ i : Fin r, t ≤ i.1 → ∃ a : Fin n, u i = Pi.single a (1 : K)) →
              ExteriorAlgebra.ιMulti K r u ∈ Submodule.span K (Set.range (fun z => ι_alg z)) := by
            intro t
            induction t with
            | zero =>
              intro _ u hu
              choose f hf using fun i => hu i (Nat.zero_le _)
              have hu_eq : u = jVec ∘ (fun i => (Pi.single (f i) (1 : k) : Fin n → k)) := by
                ext i a; rw [hf i]; simp only [Function.comp_apply, jVec, LinearMap.coe_mk, AddHom.coe_mk]
                by_cases ha : a = f i <;> simp [ha]
              rw [hu_eq, ← hι_multi]
              exact Submodule.subset_span ⟨ExteriorAlgebra.ιMulti k r (fun i => Pi.single (f i) 1), rfl⟩
            | succ t ih =>
              intro ht u hu
              let idx : Fin r := ⟨t, ht⟩
              have hu_idx : u idx = ∑ a : Fin n, u idx a • (Pi.single a (1 : K) : Fin n → K) := by
                ext j; simp [Finset.sum_apply, Pi.single_apply]
              rw [← Function.update_eq_self idx u, hu_idx, AlternatingMap.map_update_sum]
              refine Submodule.sum_mem _ fun a _ => ?_
              rw [AlternatingMap.map_update_smul]
              refine Submodule.smul_mem _ _ (ih (Nat.le_of_succ_le ht) _ fun i hi => ?_)
              by_cases hix : i = idx
              · subst hix; exact ⟨a, by simp⟩
              · rw [Function.update_of_ne hix]
                exact hu i (by have : i.1 ≠ t := fun h => hix (Fin.ext h); omega)
          exact hexp r le_rfl w (fun i hi => absurd hi (by omega))
        rw [eq_top_iff]; intro q _
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change IK.mkQ y ∈ _
        refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
          (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) (hι_img_span y)
        rintro _ ⟨x0, rfl⟩
        let c : Fin dA → k := fun j => bA.repr (Ipi.mkQ x0) j
        have hdiff_mem : x0 - ∑ j : Fin dA, c j • liftB j ∈ Ipi := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change Ipi.mkQ (x0 - ∑ j : Fin dA, c j • liftB j) = 0
          rw [map_sub, map_sum]
          have h1 : Ipi.mkQ x0 = ∑ j : Fin dA, c j • bA j := (bA.sum_repr _).symm
          have h2 : ∑ j : Fin dA, Ipi.mkQ (c j • liftB j) = ∑ j : Fin dA, c j • bA j :=
            Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact congrArg (c j • ·) (hliftB j)
          rw [h2, ← h1, sub_self]
        have hdiff_K : ι_alg x0 - ∑ j : Fin dA, algebraMap k K (c j) • ι_alg (liftB j) ∈ IK := by
          rw [mem_formIdealSubmodule_singleton]
          intro z
          refine Submodule.span_induction ?_ (by rw [mul_zero, map_zero])
            (fun _ _ _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
            (fun r _ _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) (hι_img_span z)
          rintro _ ⟨z0, rfl⟩
          have hcomb : (ι_alg x0 - ∑ j : Fin dA, algebraMap k K (c j) • ι_alg (liftB j)) * ι_alg z0 =
              ι_alg ((x0 - ∑ j : Fin dA, c j • liftB j) * z0) := by
            rw [map_mul, map_sub, map_sum]
            congr 2; refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, Algebra.smul_def, Algebra.smul_def,
              IsScalarTower.algebraMap_apply k K (ExteriorAlgebra K (Fin n → K))]
          rw [hcomb, hformEval_ι, (mem_formIdealSubmodule_singleton τ_pi _).mp hdiff_mem z0, map_zero]
        have hq_eq : IK.mkQ (ι_alg x0) = ∑ j : Fin dA, algebraMap k K (c j) • genK j := by
          rw [← sub_eq_zero]
          have h1 : IK.mkQ (ι_alg x0) - ∑ j : Fin dA, algebraMap k K (c j) • genK j =
              IK.mkQ (ι_alg x0 - ∑ j : Fin dA, algebraMap k K (c j) • ι_alg (liftB j)) := by
            rw [map_sub, map_sum]
            simp only [map_smul]
            rfl
          rw [h1]
          exact (Submodule.Quotient.mk_eq_zero IK).mpr hdiff_K
        rw [hq_eq]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hsurj : Function.Surjective (Fintype.linearCombination K genK) := by
        rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
      have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
      simpa [Module.finrank_fin_fun] using hle
    have hK_small : Module.finrank K (SingleFormAlgebra τ_K) < 2 ^ (m + 1 + 1) := by
      omega
    have hres := finrank_effective_le_two_mul_infinite (m + 1) τ_K hτ_K_ne hτ_K_eff hK_small
    simpa [Module.finrank_fin_fun] using hres

end EffectiveBound

end CarlssonTopLength
