-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.ExtAlg.Basic

@[expose] public section

namespace CarlssonTopLength

/-!
# Lemmas 5.1 (`five:quad:small`) and 5.2 (`five:quad:lift`): Isotropic Subspaces

- **Lemma 5.1 (`five_quad_small_dim`)**: For a nonzero alternating `l`-form `α` on its
  effective space `U` over a field of char ≠ 2, with an isotropic subspace `K ≤ U` of dimension
  `k₀ ≥ 5` and `dim (U / K) = l`, `dim M(α) ≥ 2^(l + 1) - 2^(l + 1 - k₀)`.
- **Lemma 5.2 (`five_quad_lift`)**: For an alternating `(l + 1)`-form `τ` on its effective
  space `V` with `dim M(τ) < 2^(l + 2)`, if `α = ι_z τ` admits an isotropic subspace `K`
  containing `contractionKer α` with `dim (K / contractionKer α) ≥ 5` and `dim (V / K) = l`,
  then `V` contains an isotropic 3-space for `τ`.
-/

section GenericHelpers

variable {k : Type*} [Field k]

private theorem comp_finCons {α' β' : Type*} (f : α' → β') {n : ℕ} (a : α') (u : Fin n → α') :
    f ∘ Fin.cons a u = Fin.cons (f a) (f ∘ u) := by
  ext i
  refine Fin.cases rfl (fun _ => rfl) i

private theorem extendToFinBasis {A : Type*} [AddCommGroup A] [Module k A] [Module.Finite k A]
    {r s : ℕ} (hrs : r ≤ s) (v : Fin r → A) (hv : LinearIndependent k v)
    (hdim : Module.finrank k A = s) :
    ∃ b : Module.Basis (Fin s) k A, ∀ j : Fin r, b (Fin.castLE hrs j) = v j := by
  let W : Submodule k A := Submodule.span k (Set.range v)
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hW_dim : Module.finrank k W = r := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hsum_dim : Module.finrank k W + Module.finrank k W' = s := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, hdim]
  have hW'_dim : Module.finrank k W' = s - r := by omega
  let bW' : Module.Basis (Fin (s - r)) k W' := Module.finBasisOfFinrankEq k W' hW'_dim
  let hadd : r + (s - r) = s := Nat.add_sub_of_le hrs
  let a : Fin s → A :=
    Fin.append v (fun j => (bW' j).1) ∘ finCongr hadd.symm
  have ha_li : LinearIndependent k a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ x : Fin (r + (s - r)), g (finCongr hadd x) •
        Fin.append v (fun j => (bW' j).1) x = 0 := by
      have hcomp := (finCongr hadd).sum_comp (fun i => g i • a i)
      rw [hg] at hcomp
      simpa [a] using hcomp
    rw [Fin.sum_univ_add] at hg'
    have h1_mem : (∑ j : Fin r, g (finCongr hadd (Fin.castAdd (s - r) j)) •
        Fin.append v (fun j => (bW' j).1) (Fin.castAdd (s - r) j)) ∈ W := by
      apply Submodule.sum_mem
      intro j _
      rw [Fin.append_left]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have h2_mem : (∑ j : Fin (s - r), g (finCongr hadd (Fin.natAdd r j)) •
        Fin.append v (fun j => (bW' j).1) (Fin.natAdd r j)) ∈ W' := by
      apply Submodule.sum_mem
      intro j _
      rw [Fin.append_right]
      exact Submodule.smul_mem _ _ (bW' j).2
    have h1_zero : ∑ j : Fin r, g (finCongr hadd (Fin.castAdd (s - r) j)) • v j = 0 := by
      have heq_neg : (∑ j : Fin r, g (finCongr hadd (Fin.castAdd (s - r) j)) •
          Fin.append v (fun j => (bW' j).1) (Fin.castAdd (s - r) j)) =
          - (∑ j : Fin (s - r), g (finCongr hadd (Fin.natAdd r j)) •
          Fin.append v (fun j => (bW' j).1) (Fin.natAdd r j)) :=
        eq_neg_of_add_eq_zero_left hg'
      have hmem_inf : (∑ j : Fin r, g (finCongr hadd (Fin.castAdd (s - r) j)) •
          Fin.append v (fun j => (bW' j).1) (Fin.castAdd (s - r) j)) ∈ W ⊓ W' :=
        ⟨h1_mem, heq_neg ▸ W'.neg_mem h2_mem⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem_inf
      simpa [Fin.append_left] using hmem_inf
    have h2_zero : ∑ j : Fin (s - r), g (finCongr hadd (Fin.natAdd r j)) • bW' j = 0 := by
      apply Subtype.ext
      push_cast
      have h1' : (∑ j : Fin r, g (finCongr hadd (Fin.castAdd (s - r) j)) •
          Fin.append v (fun j => (bW' j).1) (Fin.castAdd (s - r) j)) = 0 := by
        simpa [Fin.append_left] using h1_zero
      rw [h1', zero_add] at hg'
      simpa [Fin.append_right] using hg'
    intro i
    have hi : i = finCongr hadd (finCongr hadd.symm i) := by simp
    rw [hi]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) (finCongr hadd.symm i)
    · exact Fintype.linearIndependent_iff.mp hv _ h1_zero j
    · exact Fintype.linearIndependent_iff.mp bW'.linearIndependent _ h2_zero j
  let b : Module.Basis (Fin s) k A :=
    basisOfLinearIndependentOfCardEqFinrank' a ha_li (by simp [hdim])
  refine ⟨b, fun j => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  have hcast : finCongr hadd.symm (Fin.castLE hrs j) = Fin.castAdd (s - r) j := by
    ext; rfl
  simp [a, hcast, Fin.append_left]

private theorem exists_fin_choice_apply_ne_zero {A : Type*} [AddCommGroup A] [Module k A]
    {s n : ℕ} (τ : A [⋀^Fin s]→ₗ[k] k) (b : Fin n → A) (a : Fin s → Fin n → k)
    (hne : τ (fun i => ∑ j : Fin n, a i j • b j) ≠ 0) :
    ∃ f : Fin s → Fin n, τ (fun i => b (f i)) ≠ 0 := by
  have aux : ∀ r : ℕ, r ≤ s →
      (∀ f : Fin s → Fin n,
        τ (fun i => if i.1 < r then b (f i) else ∑ j : Fin n, a i j • b j) = 0) →
      τ (fun i => ∑ j : Fin n, a i j • b j) = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ hall
      by_cases hn0 : n = 0
      · subst hn0
        by_cases hs0 : s = 0
        · subst hs0
          exact hall Fin.elim0
        · let idx0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs0⟩
          exact τ.map_coord_zero idx0 (by simp)
      · let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
        simpa using hall (fun _ => j0)
    | succ r ih =>
      intro hr hall
      apply ih (Nat.le_of_succ_le hr)
      intro f
      let idx : Fin s := ⟨r, hr⟩
      let base : Fin s → A := fun i => if i.1 < r then b (f i) else ∑ j : Fin n, a i j • b j
      have hupd : base = Function.update base idx (∑ j : Fin n, a idx j • b j) := by
        ext i
        by_cases hi : i = idx
        · subst hi; simp [base, idx]
        · simp [Function.update_of_ne hi]
      change τ base = 0
      rw [hupd, τ.map_update_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [τ.map_update_smul]
      have hz : τ (Function.update base idx (b j)) = 0 := by
        have heq : Function.update base idx (b j) =
            fun i => if i.1 < r + 1 then b (Function.update f idx j i)
                     else ∑ q : Fin n, a i q • b q := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [idx]
          · have hne' : i.1 ≠ r := fun h => hi (Fin.ext h)
            have hlt : i.1 < r + 1 ↔ i.1 < r := by omega
            simp [base, Function.update_of_ne hi, hlt]
        rw [heq]
        exact hall (Function.update f idx j)
      rw [hz, smul_zero]
  by_contra hall
  push Not at hall
  exact hne (aux s le_rfl (fun f => by simpa [Fin.is_lt] using hall f))

private noncomputable def consSuccAbovePerm {m : ℕ} (r : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cons r r.succAbove)
    (Finite.injective_iff_bijective.mp <| by
      intro x y
      refine Fin.cases ?_ (fun i => ?_) x
      · refine Fin.cases (fun _ => rfl) (fun j hxy => ?_) y
        exact absurd hxy.symm (Fin.succAbove_ne r j)
      · refine Fin.cases (fun hxy => ?_) (fun j hxy => ?_) y
        · exact absurd hxy (Fin.succAbove_ne r i)
        · exact congrArg Fin.succ (Fin.succAbove_right_injective hxy))

private theorem update_comp_consSuccAbovePerm {α' : Type*} {m : ℕ}
    (f : Fin (m + 1) → α') (r : Fin (m + 1)) (x : α') :
    (Function.update f r x) ∘ consSuccAbovePerm r = Fin.cons x (f ∘ r.succAbove) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Function.update f r x r = x
    simp
  · change Function.update f r x (r.succAbove j) = f (r.succAbove j)
    exact Function.update_of_ne (Fin.succAbove_ne r j) x f

private theorem basis_det_update {A : Type*} [AddCommGroup A] [Module k A]
    {m : ℕ} (b : Module.Basis (Fin (m + 1)) k A) (r : Fin (m + 1)) (a : A) :
    b.det (Function.update b r a) = b.repr a r := by
  conv_lhs => rw [← b.sum_repr a]
  rw [b.det.map_update_sum, Finset.sum_eq_single r]
  · rw [b.det.map_update_smul, Function.update_eq_self, b.det_self, smul_eq_mul, mul_one]
  · intro s _ hsr
    rw [b.det.map_update_smul]
    have h0 : b.det (Function.update b r (b s)) = 0 :=
      b.det.map_eq_zero_of_eq _ (i := r) (j := s)
        (by rw [Function.update_self, Function.update_of_ne hsr]) hsr.symm
    rw [h0, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ r) h

private noncomputable def poincareDual {A : Type*} [AddCommGroup A] [Module k A]
    {m : ℕ} (b : Module.Basis (Fin (m + 1)) k A) :
    (A [⋀^Fin m]→ₗ[k] k) →ₗ[k] A where
  toFun η := ∑ r : Fin (m + 1),
    (((Equiv.Perm.sign (consSuccAbovePerm r) : ℤ) : k) * η (b ∘ r.succAbove)) • b r
  map_add' η₁ η₂ := by
    simp only [add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c η := by
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, mul_left_comm]

private theorem poincareDual_spec {A : Type*} [AddCommGroup A] [Module k A]
    {m : ℕ} (b : Module.Basis (Fin (m + 1)) k A)
    (η : A [⋀^Fin m]→ₗ[k] k) (u : Fin m → A) :
    b.det (Fin.cons (poincareDual b η) u) = η u := by
  classical
  let diff : A [⋀^Fin m]→ₗ[k] k := b.det.curryLeft (poincareDual b η) - η
  suffices h0 : diff u = 0 by
    exact sub_eq_zero.mp h0
  have hdiff_succAbove : ∀ r : Fin (m + 1), diff (b ∘ r.succAbove) = 0 := by
    intro r
    change b.det (Fin.cons (poincareDual b η) (b ∘ r.succAbove)) - η (b ∘ r.succAbove) = 0
    rw [← update_comp_consSuccAbovePerm b r (poincareDual b η), b.det.map_perm,
        basis_det_update]
    have hrepr : b.repr (poincareDual b η) r =
        ((Equiv.Perm.sign (consSuccAbovePerm r) : ℤ) : k) * η (b ∘ r.succAbove) := by
      change (b.coord r) (∑ i : Fin (m + 1),
        (((Equiv.Perm.sign (consSuccAbovePerm i) : ℤ) : k) * η (b ∘ i.succAbove)) • b i) = _
      rw [map_sum, Finset.sum_eq_single r]
      · simp
      · intro i _ hir
        simp [hir]
      · intro h
        exact absurd (Finset.mem_univ r) h
    rw [hrepr]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (consSuccAbovePerm r)) with hs | hs <;>
      simp [Units.smul_def, hs]
  by_contra hne
  have hu_eq : u = fun i => ∑ j : Fin (m + 1), b.repr (u i) j • b j := by
    ext i
    exact (b.sum_repr (u i)).symm
  rw [hu_eq] at hne
  obtain ⟨idx, hidx_ne⟩ := exists_fin_choice_apply_ne_zero diff b (fun i j => b.repr (u i) j) hne
  by_cases hinj : Function.Injective idx
  · have hcard : (Finset.univ.image idx).card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hcompl_card : (Finset.univ.image idx)ᶜ.card = 1 := by
      have hadd := Finset.card_add_card_compl (Finset.univ.image idx)
      rw [hcard, Fintype.card_fin] at hadd
      omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcompl_card
    have hidx_ne_r : ∀ i : Fin m, idx i ≠ r := by
      intro i hi
      have h1 : r ∈ Finset.univ.image idx := hi ▸ Finset.mem_image_of_mem idx (Finset.mem_univ i)
      have h2 : r ∈ (Finset.univ.image idx)ᶜ := hr ▸ Finset.mem_singleton_self r
      exact Finset.mem_compl.mp h2 h1
    let S : Finset (Fin (m + 1)) := {r}ᶜ
    have hS_card : Fintype.card ↥S = m := by
      dsimp only [S]
      rw [Fintype.card_coe]
      have hadd := Finset.card_add_card_compl ({r} : Finset (Fin (m + 1)))
      rw [Finset.card_singleton, Fintype.card_fin] at hadd
      omega
    let e1 : Fin m ≃ ↥S := Equiv.ofBijective
      (fun i => ⟨idx i, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (hidx_ne_r i))⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => hinj (congrArg Subtype.val h), by rw [Fintype.card_fin, hS_card]⟩)
    let e2 : Fin m ≃ ↥S := Equiv.ofBijective
      (fun i => ⟨r.succAbove i, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Fin.succAbove_ne r i))⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => Fin.succAbove_right_injective (congrArg Subtype.val h),
         by rw [Fintype.card_fin, hS_card]⟩)
    let σ : Equiv.Perm (Fin m) := e1.trans e2.symm
    have hcomp : (fun i => b (idx i)) = (b ∘ r.succAbove) ∘ σ := by
      funext i
      change b (idx i) = b (r.succAbove (e2.symm (e1 i)))
      have heq : (⟨r.succAbove (e2.symm (e1 i)),
          Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Fin.succAbove_ne r _))⟩ : ↥S) = e1 i :=
        e2.apply_symm_apply (e1 i)
      exact congrArg (fun x : ↥S => b x.1) heq.symm
    rw [hcomp, diff.map_perm, hdiff_succAbove r, smul_zero] at hidx_ne
    exact hidx_ne rfl
  · exact hidx_ne (diff.map_eq_zero_of_not_injective _ fun h => hinj (fun i j hij => h (by simp [hij])))

private theorem linearIndependent_fin3_of_notMem_span {A : Type*} [AddCommGroup A] [Module k A]
    {u₀ u₁ u₂ : A} (h01 : LinearIndependent k ![u₀, u₁])
    (h2 : u₂ ∉ Submodule.span k ({u₀, u₁} : Set A)) :
    LinearIndependent k ![u₀, u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg3 : g 0 • u₀ + g 1 • u₁ + g 2 • u₂ = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have hg2 : g 2 = 0 := by
    by_contra hne
    apply h2
    rw [Submodule.mem_span_pair]
    refine ⟨-(g 2)⁻¹ * g 0, -(g 2)⁻¹ * g 1, ?_⟩
    have hmul : (g 2)⁻¹ • (g 0 • u₀ + g 1 • u₁ + g 2 • u₂) = 0 := by rw [hg3, smul_zero]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at hmul
    have heq : u₂ = -(((g 2)⁻¹ * g 0) • u₀ + ((g 2)⁻¹ * g 1) • u₁) :=
      eq_neg_of_add_eq_zero_right hmul
    rw [heq, neg_add, ← neg_smul, ← neg_smul, neg_mul, neg_mul]
  rw [hg2, zero_smul, add_zero] at hg3
  let g' : Fin 2 → k := ![g 0, g 1]
  have hg' : ∑ i : Fin 2, g' i • ![u₀, u₁] i = 0 := by
    rw [Fin.sum_univ_two]
    exact hg3
  have hg0 : g 0 = 0 := Fintype.linearIndependent_iff.mp h01 g' hg' 0
  have hg1 : g 1 = 0 := Fintype.linearIndependent_iff.mp h01 g' hg' 1
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

private theorem alt_bilinear_span_form
    {W A : Type*} [AddCommGroup W] [Module k W] [Module.Finite k W]
    [AddCommGroup A] [Module k A]
    (hW : 3 ≤ Module.finrank k W)
    (i : W →ₗ[k] A) (hi : Function.Injective i)
    (B : W →ₗ[k] W →ₗ[k] A) (halt : ∀ v : W, B v v = 0)
    (hspan : ∀ v w : W, B v w ∈ Submodule.span k ({i v, i w} : Set A)) :
    ∃ χ : W →ₗ[k] k, ∀ v w : W, B v w = χ v • i w - χ w • i v := by
  classical
  have hskew : ∀ v w : W, B v w = - B w v := by
    intro v w
    have h0 := halt (v + w)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  let n := Module.finrank k W
  have hn3 : 3 ≤ n := hW
  let z : Module.Basis (Fin n) k W := Module.finBasis k W
  have hiz_li : LinearIndependent k (i ∘ z) :=
    z.linearIndependent.map' i (LinearMap.ker_eq_bot.mpr hi)
  have hli_two : ∀ {a d : Fin n} (had : a ≠ d) {c₁ c₂ : k},
      c₁ • i (z a) + c₂ • i (z d) = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro a d had c₁ c₂ h0
    let g : Fin n → k := Function.update (Function.update 0 a c₁) d c₂
    have hsum : ∑ x ∈ ({a, d} : Finset (Fin n)), g x • (i ∘ z) x = 0 := by
      rw [Finset.sum_pair had]
      have hga : g a = c₁ := by simp [g, Function.update_of_ne had]
      have hgd : g d = c₂ := by simp [g]
      simpa [hga, hgd] using h0
    have hall := linearIndependent_iff'.mp hiz_li ({a, d} : Finset (Fin n)) g hsum
    have ha0 := hall a (by simp)
    have hd0 := hall d (by simp)
    simp only [g, Function.update_of_ne had, Function.update_self] at ha0 hd0
    exact ⟨ha0, hd0⟩
  have hli_three : ∀ {a d e : Fin n} (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) {c₁ c₂ c₃ : k},
      c₁ • i (z a) + c₂ • i (z d) + c₃ • i (z e) = 0 → c₂ = 0 ∧ c₃ = 0 := by
    intro a d e had hae hde c₁ c₂ c₃ h0
    let g : Fin n → k := Function.update (Function.update (Function.update 0 a c₁) d c₂) e c₃
    have ha_not : a ∉ ({d, e} : Finset (Fin n)) := by simp [had, hae]
    have hsum : ∑ x ∈ insert a ({d, e} : Finset (Fin n)), g x • (i ∘ z) x = 0 := by
      rw [Finset.sum_insert ha_not, Finset.sum_pair hde]
      have hga : g a = c₁ := by simp [g, Function.update_of_ne hae, Function.update_of_ne had]
      have hgd : g d = c₂ := by simp [g, Function.update_of_ne hde]
      have hge : g e = c₃ := by simp [g]
      rw [hga, hgd, hge, ← add_assoc]
      exact h0
    have hall := linearIndependent_iff'.mp hiz_li (insert a ({d, e} : Finset (Fin n))) g hsum
    have hd0 := hall d (by simp)
    have he0 := hall e (by simp)
    simp only [g, Function.update_of_ne hde, Function.update_self] at hd0 he0
    exact ⟨hd0, he0⟩
  have hex_pair : ∀ a d : Fin n, ∃ p : k × k, p.1 • i (z a) + p.2 • i (z d) = B (z a) (z d) := by
    intro a d
    obtain ⟨α₀, β₀, h⟩ := Submodule.mem_span_pair.mp (hspan (z a) (z d))
    exact ⟨(α₀, β₀), h⟩
  choose p hp using hex_pair
  let c : Fin n → Fin n → k := fun a d => if a = d then 0 else (p a d).2
  have hB_basis : ∀ {a d : Fin n}, a ≠ d →
      B (z a) (z d) = c a d • i (z d) - c d a • i (z a) := by
    intro a d had
    have h1 := hp a d
    have h2 := hp d a
    rw [hskew (z d) (z a)] at h2
    have hadd : ((p a d).1 + (p d a).2) • i (z a) + ((p a d).2 + (p d a).1) • i (z d) = 0 := by
      calc ((p a d).1 + (p d a).2) • i (z a) + ((p a d).2 + (p d a).1) • i (z d)
          = ((p a d).1 • i (z a) + (p a d).2 • i (z d)) +
              ((p d a).1 • i (z d) + (p d a).2 • i (z a)) := by
              simp [add_smul]; abel
        _ = B (z a) (z d) + (- B (z a) (z d)) := by rw [h1, h2]
        _ = 0 := add_neg_cancel _
    have hp1 : (p a d).1 = - (p d a).2 := eq_neg_of_add_eq_zero_left (hli_two had hadd).1
    have hcad : c a d = (p a d).2 := by simp [c, had]
    have hcda : c d a = (p d a).2 := by simp [c, Ne.symm had]
    rw [hcad, hcda, ← h1, hp1, neg_smul]
    abel
  have hc_const : ∀ (a d e : Fin n), a ≠ d → a ≠ e → c a d = c a e := by
    intro a d e had hae
    by_cases hde : d = e
    · subst hde; rfl
    · obtain ⟨α₀, β₀, hsp⟩ := Submodule.mem_span_pair.mp (hspan (z a) (z d + z e))
      have hlin : B (z a) (z d + z e) =
          (- c d a - c e a) • i (z a) + c a d • i (z d) + c a e • i (z e) := by
        rw [map_add, hB_basis had, hB_basis hae, sub_smul, neg_smul,
            sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
        abel
      have hsp' : B (z a) (z d + z e) = α₀ • i (z a) + β₀ • i (z d) + β₀ • i (z e) := by
        rw [← hsp, map_add, smul_add, ← add_assoc]
      have hdiff : (- c d a - c e a - α₀) • i (z a) + (c a d - β₀) • i (z d) +
          (c a e - β₀) • i (z e) = 0 := by
        have h0 : ((- c d a - c e a) • i (z a) + c a d • i (z d) + c a e • i (z e)) -
            (α₀ • i (z a) + β₀ • i (z d) + β₀ • i (z e)) = 0 := by
          rw [← hlin, ← hsp', sub_self]
        calc (- c d a - c e a - α₀) • i (z a) + (c a d - β₀) • i (z d) + (c a e - β₀) • i (z e)
            = ((- c d a - c e a) • i (z a) + c a d • i (z d) + c a e • i (z e)) -
                (α₀ • i (z a) + β₀ • i (z d) + β₀ • i (z e)) := by
                simp [sub_smul]; abel
          _ = 0 := h0
      obtain ⟨hd0, he0⟩ := hli_three had hae hde hdiff
      rw [sub_eq_zero.mp hd0, sub_eq_zero.mp he0]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let dOf : Fin n → Fin n := fun a => if a = i0 then i1 else i0
  have hdOf_ne : ∀ a : Fin n, a ≠ dOf a := by
    intro a
    by_cases ha : a = i0
    · subst ha; simp [dOf, i0, i1]
    · simp [dOf, ha]
  let χ : W →ₗ[k] k := ∑ a : Fin n, c a (dOf a) • z.coord a
  have hχ_basis : ∀ a : Fin n, χ (z a) = c a (dOf a) := by
    intro a
    simp only [χ, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hbasis_eq : ∀ a d : Fin n,
      B (z a) (z d) = χ (z a) • i (z d) - χ (z d) • i (z a) := by
    intro a d
    by_cases had : a = d
    · subst had; rw [halt, sub_self]
    · rw [hB_basis had, hχ_basis a, hχ_basis d,
          hc_const a (dOf a) d (hdOf_ne a) had,
          hc_const d (dOf d) a (hdOf_ne d) (Ne.symm had)]
  let B' : W →ₗ[k] W →ₗ[k] A :=
    { toFun := fun v =>
        { toFun := fun w => χ v • i w - χ w • i v
          map_add' := fun w₁ w₂ => by
            simp only [map_add, smul_add, add_smul]
            abel
          map_smul' := fun r w => by
            simp only [map_smul, smul_sub, smul_comm (χ v) r, smul_eq_mul, mul_smul,
              RingHom.id_apply] }
      map_add' := fun v₁ v₂ => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_smul,
          smul_add]
        abel
      map_smul' := fun r v => by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_sub,
          smul_eq_mul, mul_smul, smul_comm _ r, RingHom.id_apply] }
  have hBB' : B = B' := z.ext fun a => z.ext fun d => hbasis_eq a d
  refine ⟨χ, fun v w => ?_⟩
  exact LinearMap.congr_fun (LinearMap.congr_fun hBB' v) w

end GenericHelpers

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

section FormHelpers

omit [Module.Finite k V] in
private theorem ιMulti_cons {n : ℕ} (x : V) (u : Fin n → V) :
    ExteriorAlgebra.ιMulti k (n + 1) (Fin.cons x u) =
      ExteriorAlgebra.ι k x * ExteriorAlgebra.ιMulti k n u := by
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  rfl

omit [Module.Finite k V] in
private theorem curryLeft_add {m : ℕ} (α : V [⋀^Fin (m + 1)]→ₗ[k] k) (v₁ v₂ : V) :
    α.curryLeft (v₁ + v₂) = α.curryLeft v₁ + α.curryLeft v₂ := by
  ext u
  change α (Fin.cons (v₁ + v₂) u) = α (Fin.cons v₁ u) + α (Fin.cons v₂ u)
  have h0 : Fin.cons (v₁ + v₂) u = Function.update (β := fun _ => V) (Fin.cons v₁ u) 0 (v₁ + v₂) := by
    ext i; refine Fin.cases rfl (fun _ => rfl) i
  have h1 : Function.update (β := fun _ => V) (Fin.cons v₁ u) 0 v₁ = Fin.cons v₁ u := by
    ext i; refine Fin.cases rfl (fun _ => rfl) i
  have h2 : Function.update (β := fun _ => V) (Fin.cons v₁ u) 0 v₂ = Fin.cons v₂ u := by
    ext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [h0, α.map_update_add, h1, h2]

omit [Module.Finite k V] in
private theorem curryLeft_smul {m : ℕ} (α : V [⋀^Fin (m + 1)]→ₗ[k] k) (c : k) (v : V) :
    α.curryLeft (c • v) = c • α.curryLeft v := by
  ext u
  change α (Fin.cons (c • v) u) = c * α (Fin.cons v u)
  have h0 : Fin.cons (c • v) u = Function.update (β := fun _ => V) (Fin.cons v u) 0 (c • v) := by
    ext i; refine Fin.cases rfl (fun _ => rfl) i
  have h1 : Function.update (β := fun _ => V) (Fin.cons v u) 0 v = Fin.cons v u := by
    ext i; refine Fin.cases rfl (fun _ => rfl) i
  rw [h0, α.map_update_smul, h1, smul_eq_mul]

omit [Module.Finite k V] in
private theorem curryLeft_curryLeft_self {m : ℕ} (τ : V [⋀^Fin (m + 2)]→ₗ[k] k) (v : V) :
    (τ.curryLeft v).curryLeft v = 0 := by
  ext u
  exact τ.map_eq_zero_of_eq (Fin.cons v (Fin.cons v u))
    (i := 0) (j := (0 : Fin (m + 1)).succ) rfl (Fin.succ_ne_zero 0).symm

omit [Module.Finite k V] in
private noncomputable def isotropicInsertionMap {m : ℕ}
    (α : V [⋀^Fin (m + 1)]→ₗ[k] k) (K : Submodule k V)
    (b : Module.Basis (Fin (m + 1)) k (V ⧸ K)) :
    K →ₗ[k] (V ⧸ K) :=
  let σA := (K.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ K)).choose
  { toFun := fun v => poincareDual b ((α.curryLeft v.1).compLinearMap σA)
    map_add' := fun v₁ v₂ => by
      have h : (α.curryLeft (v₁ + v₂).1).compLinearMap σA =
          (α.curryLeft v₁.1).compLinearMap σA + (α.curryLeft v₂.1).compLinearMap σA := by
        ext u
        change α.curryLeft (v₁.1 + v₂.1) (σA ∘ u) = _
        rw [curryLeft_add]
        rfl
      rw [h, map_add]
    map_smul' := fun c v => by
      have h : (α.curryLeft (c • v).1).compLinearMap σA =
          c • (α.curryLeft v.1).compLinearMap σA := by
        ext u
        change α.curryLeft (c • v.1) (σA ∘ u) = _
        rw [curryLeft_smul]
        rfl
      rw [h, map_smul, RingHom.id_apply] }

omit [Module.Finite k V] in
private theorem isotropicInsertionMap_spec {m : ℕ}
    (α : V [⋀^Fin (m + 1)]→ₗ[k] k) (K : Submodule k V) (hiso : IsIsotropic α K)
    (b : Module.Basis (Fin (m + 1)) k (V ⧸ K))
    (v : K) (u : Fin m → V) :
    α.curryLeft v.1 u = b.det (Fin.cons (isotropicInsertionMap α K b v) (K.mkQ ∘ u)) := by
  let σA := (K.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ K)).choose
  have hσA : K.mkQ.comp σA = LinearMap.id :=
    (K.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ K)).choose_spec
  change α.curryLeft v.1 u =
    b.det (Fin.cons (poincareDual b ((α.curryLeft v.1).compLinearMap σA)) (K.mkQ ∘ u))
  rw [poincareDual_spec]
  change α.curryLeft v.1 u = α.curryLeft v.1 (σA ∘ K.mkQ ∘ u)
  apply apply_eq_of_sub_mem_contractionKer (α.curryLeft v.1) u (σA ∘ K.mkQ ∘ u)
  intro j
  have hmemK : u j - σA (K.mkQ (u j)) ∈ K := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change K.mkQ (u j - σA (K.mkQ (u j))) = 0
    rw [map_sub]
    have h1 := LinearMap.congr_fun hσA (K.mkQ (u j))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1, sub_self]
  intro y
  rw [← formEval_ι_mul, ← mul_assoc]
  exact hiso v.1 v.2 _ hmemK y

omit [Module.Finite k V] in
private theorem isotropicInsertionMap_eq_zero_iff {m : ℕ}
    (α : V [⋀^Fin (m + 1)]→ₗ[k] k) (K : Submodule k V) (hiso : IsIsotropic α K)
    (b : Module.Basis (Fin (m + 1)) k (V ⧸ K)) (v : K) :
    isotropicInsertionMap α K b v = 0 ↔ v.1 ∈ contractionKer α := by
  rw [mem_contractionKer_iff_curryLeft]
  constructor
  · intro h0
    ext u
    rw [isotropicInsertionMap_spec α K hiso b v u, h0]
    exact b.det.map_coord_zero 0 rfl
  · intro hcur
    change poincareDual b ((α.curryLeft v.1).compLinearMap _) = 0
    have hcomp0 : (α.curryLeft v.1).compLinearMap
        (K.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ K)).choose = 0 := by
      ext u; simp [hcur]
    rw [hcomp0, map_zero]

omit [Module.Finite k V] in
private theorem ι_mem_exteriorPower_one (v : V) :
    ExteriorAlgebra.ι k v ∈ ⋀[k]^1 V := by
  have h : ExteriorAlgebra.ι k v = ExteriorAlgebra.ιMulti k 1 (fun _ => v) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rw [h]
  exact ExteriorAlgebra.ιMulti_range k 1 ⟨_, rfl⟩

omit [Module.Finite k V] in
private theorem exteriorAlgebra_anticomm {m n : ℕ} {x y : ExteriorAlgebra k V}
    (hx : x ∈ ⋀[k]^m V) (hy : y ∈ ⋀[k]^n V) :
    x * y = ((-1 : ℤ) ^ (n * m)) • (y * x) := by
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

omit [Module.Finite k V] in
private theorem quad_rel_mem_formIdeal {d : ℕ}
    (α : V [⋀^Fin (d + 2)]→ₗ[k] k) (K : Submodule k V) (hiso : IsIsotropic α K)
    (b : Module.Basis (Fin (d + 2)) k (V ⧸ K))
    (σA : (V ⧸ K) →ₗ[k] V) (hσA : ∀ a : V ⧸ K, K.mkQ (σA a) = a) (v : K) :
    ExteriorAlgebra.ι k v.1 * ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b v)) ∈
      formIdealSubmodule (Submodule.span k ({α} : Set _)) := by
  rw [mem_formIdealSubmodule_singleton]
  intro y
  have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
  rw [← ExteriorAlgebra.ιMulti_span k] at hy
  refine Submodule.span_induction ?_ (by rw [mul_zero, map_zero])
    (fun a₁ a₂ _ _ ha₁ ha₂ => by rw [mul_add, map_add, ha₁, ha₂, add_zero])
    (fun c a₁ _ ha₁ => by rw [mul_smul_comm, map_smul, ha₁, smul_zero]) hy
  rintro _ ⟨⟨n, u⟩, rfl⟩
  by_cases hnd : n = d
  · subst hnd
    set x := σA (isotropicInsertionMap α K b v)
    rw [mul_assoc, ← ιMulti_cons, formEval_ι_mul, formEval_ιMulti,
        isotropicInsertionMap_spec α K hiso b v (Fin.cons x u)]
    exact b.det.map_eq_zero_of_eq
      (Fin.cons (isotropicInsertionMap α K b v) (K.mkQ ∘ Fin.cons x u))
      (i := 0) (j := (0 : Fin (n + 1)).succ)
      (by change isotropicInsertionMap α K b v = K.mkQ x; exact (hσA _).symm)
      (Fin.succ_ne_zero 0).symm
  · have hmem : (ExteriorAlgebra.ι k v.1 *
        ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b v))) *
        ExteriorAlgebra.ιMulti k n u ∈ ⋀[k]^((1 + 1) + n) V :=
      SetLike.GradedMul.mul_mem
        (SetLike.GradedMul.mul_mem (ι_mem_exteriorPower_one _) (ι_mem_exteriorPower_one _))
        (ExteriorAlgebra.ιMulti_range k n ⟨_, rfl⟩)
    exact formEval_eq_zero_of_mem_exteriorPower_ne α (by omega) hmem

omit [Module.Finite k V] in
private theorem quad_rel_polar_mem_formIdeal {d : ℕ}
    (α : V [⋀^Fin (d + 2)]→ₗ[k] k) (K : Submodule k V) (hiso : IsIsotropic α K)
    (b : Module.Basis (Fin (d + 2)) k (V ⧸ K))
    (σA : (V ⧸ K) →ₗ[k] V) (hσA : ∀ a : V ⧸ K, K.mkQ (σA a) = a) (v₁ v₂ : K) :
    ExteriorAlgebra.ι k v₁.1 * ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b v₂)) +
      ExteriorAlgebra.ι k v₂.1 * ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b v₁)) ∈
      formIdealSubmodule (Submodule.span k ({α} : Set _)) := by
  let I := formIdealSubmodule (Submodule.span k ({α} : Set _))
  have h12 := quad_rel_mem_formIdeal α K hiso b σA hσA (v₁ + v₂)
  have h1 := quad_rel_mem_formIdeal α K hiso b σA hσA v₁
  have h2 := quad_rel_mem_formIdeal α K hiso b σA hσA v₂
  have hexp : ExteriorAlgebra.ι k (v₁ + v₂).1 *
      ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b (v₁ + v₂))) -
      ExteriorAlgebra.ι k v₁.1 * ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b v₁)) -
      ExteriorAlgebra.ι k v₂.1 * ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b v₂)) =
      ExteriorAlgebra.ι k v₁.1 * ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b v₂)) +
      ExteriorAlgebra.ι k v₂.1 * ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b v₁)) := by
    change ExteriorAlgebra.ι k (v₁.1 + v₂.1) *
      ExteriorAlgebra.ι k (σA (isotropicInsertionMap α K b (v₁ + v₂))) - _ - _ = _
    simp only [map_add, add_mul, mul_add]
    abel
  rw [← hexp]
  exact I.sub_mem (I.sub_mem h12 h1) h2

omit [Module.Finite k V] in
private theorem ι_mul_ι_eq_zero_of_not_linearIndependent (v w : V)
    (h : ¬ LinearIndependent k ![v, w]) :
    ExteriorAlgebra.ι k v * ExteriorAlgebra.ι k w = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g, hg, i, hgi⟩ := h
  have hg2 : g 0 • v + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
  by_cases hg0 : g 0 = 0
  · rw [hg0, zero_smul, zero_add] at hg2
    have hg1_ne : g 1 ≠ 0 := by
      fin_cases i
      · exact absurd hg0 hgi
      · exact hgi
    have hw0 : w = 0 := (smul_eq_zero.mp hg2).resolve_left hg1_ne
    rw [hw0, map_zero, mul_zero]
  · have hv_eq : v = (- (g 0)⁻¹ * g 1) • w := by
      have hmul : (g 0)⁻¹ • (g 0 • v + g 1 • w) = 0 := by rw [hg2, smul_zero]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hg0, one_smul] at hmul
      rw [eq_neg_of_add_eq_zero_left hmul, ← neg_smul, neg_mul]
    rw [hv_eq, map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

omit [Module.Finite k V] in
private theorem not_li_val_of_not_li {S : Submodule k V} {v w : S}
    (h : ¬ LinearIndependent k ![v, w]) :
    ¬ LinearIndependent k ![v.1, w.1] := by
  intro hli_val
  apply h
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg_val : ∑ i : Fin 2, g i • ![v.1, w.1] i = 0 := by
    have hmap := congrArg S.subtype hg
    rw [map_zero, map_sum] at hmap
    simpa [Fin.sum_univ_two] using hmap
  exact Fintype.linearIndependent_iff.mp hli_val g hg_val

private theorem effective_isotropic_finrank_le {l : ℕ}
    (α : V [⋀^Fin l]→ₗ[k] k) (heff : IsEffective α)
    (K : Submodule k V) (hiso : IsIsotropic α K)
    (hK_pos : 1 ≤ Module.finrank k K)
    (hA : Module.finrank k (V ⧸ K) = l) :
    Module.finrank k K ≤ l := by
  cases l with
  | zero =>
    exfalso
    let bK : Module.Basis (Fin (Module.finrank k K)) k K := Module.finBasis k K
    let v0 : K := bK ⟨0, hK_pos⟩
    have hv0_ne : v0.1 ≠ 0 := fun h => bK.ne_zero ⟨0, hK_pos⟩ (Subtype.ext h)
    have hv0_ker : v0.1 ∈ contractionKer α := by
      intro y
      have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
      rw [← ExteriorAlgebra.ιMulti_span k] at hy
      refine Submodule.span_induction ?_ (by rw [mul_zero, map_zero])
        (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hy
      rintro _ ⟨⟨n, w⟩, rfl⟩
      rw [← ιMulti_cons]
      exact formEval_ιMulti_of_ne α (Nat.succ_ne_zero n) _
    rw [heff, Submodule.mem_bot] at hv0_ker
    exact hv0_ne hv0_ker
  | succ m =>
    let b₀ : Module.Basis (Fin (m + 1)) k (V ⧸ K) := Module.finBasisOfFinrankEq k (V ⧸ K) hA
    let i₀ : K →ₗ[k] (V ⧸ K) := isotropicInsertionMap α K b₀
    have hi₀_inj : Function.Injective i₀ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, isotropicInsertionMap_eq_zero_iff α K hiso b₀, heff,
          Submodule.mem_bot] at hv
      exact Subtype.ext hv
    let z : Module.Basis (Fin (Module.finrank k K)) k K := Module.finBasis k K
    have hiz_li : LinearIndependent k (i₀ ∘ z) :=
      z.linearIndependent.map' i₀ (LinearMap.ker_eq_bot.mpr hi₀_inj)
    have hle := hiz_li.fintype_card_le_finrank
    rw [Fintype.card_fin, hA] at hle
    exact hle

end FormHelpers

/-- **Lemma 5.1 (`five:quad:small`, dimension bound).**
Under `char k ≠ 2`, if `α` is an effective alternating `l`-form on `V` with an isotropic
subspace `K ≤ V` of dimension `k₀ ≥ 5` and `dim (V / K) = l`, then
`2^(l + 1) ≤ dim M(α) + 2^(l + 1 - k₀)` (equivalently `dim M(α) ≥ (2 - 2^(1 - k₀)) * 2^l`). -/
theorem five_quad_small_dim (h2 : (2 : k) ≠ 0) {l k₀ : ℕ}
    (α : V [⋀^Fin l]→ₗ[k] k) (hα : α ≠ 0) (heff : IsEffective α)
    (K : Submodule k V) (hiso : IsIsotropic α K)
    (hk₀ : Module.finrank k K = k₀) (hk5 : 5 ≤ k₀)
    (hA : Module.finrank k (V ⧸ K) = l) :
    2 ^ (l + 1) ≤ Module.finrank k (SingleFormAlgebra α) + 2 ^ (l + 1 - k₀) := by
  classical
  let _ := h2
  let _ := hα
  have hk_le_l : k₀ ≤ l := by
    rw [← hk₀]
    exact effective_isotropic_finrank_le α heff K hiso (by omega) hA
  cases l with
  | zero => omega
  | succ m =>
    have hk_le : k₀ ≤ m + 1 := hk_le_l
    let A := V ⧸ K
    let π : V →ₗ[k] A := K.mkQ
    obtain ⟨σA, hσA⟩ := π.exists_rightInverse_of_surjective (Submodule.range_mkQ K)
    have hπσ : ∀ x : A, π (σA x) = x := fun x => LinearMap.congr_fun hσA x
    let b₀ : Module.Basis (Fin (m + 1)) k A := Module.finBasisOfFinrankEq k A hA
    let i₀ : K →ₗ[k] A := isotropicInsertionMap α K b₀
    have hi₀_inj : Function.Injective i₀ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, isotropicInsertionMap_eq_zero_iff α K hiso b₀, heff,
          Submodule.mem_bot] at hv
      exact Subtype.ext hv
    let z : Module.Basis (Fin k₀) k K := Module.finBasisOfFinrankEq k K hk₀
    have hiz_li : LinearIndependent k (i₀ ∘ z) :=
      z.linearIndependent.map' i₀ (LinearMap.ker_eq_bot.mpr hi₀_inj)
    obtain ⟨a, ha_ext⟩ := extendToFinBasis hk_le (i₀ ∘ z) hiz_li hA
    have ha_det_ne : b₀.det a ≠ 0 := (b₀.isUnit_det a).ne_zero
    let e : Fin (m + 1) → V := fun r => σA (a r)
    have hπe : ∀ r : Fin (m + 1), π (e r) = a r := fun r => hπσ (a r)
    let S₀ : Finset (Fin (m + 1)) := Finset.univ.image (Fin.castLE hk_le)
    have hmem_S₀ : ∀ r : Fin (m + 1), r ∈ S₀ ↔ r.1 < k₀ := by
      intro r
      simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact j.2
      · intro hr; exact ⟨⟨r.1, hr⟩, Fin.ext rfl⟩
    let Fam1Idx := { I : Finset (Fin (m + 1)) // ¬ S₀ ⊆ I }
    have hcompl_inter_nonempty : ∀ I : Fam1Idx, (I.1ᶜ ∩ S₀).Nonempty := by
      intro I
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply I.2
      intro r hr
      by_contra hrI
      have : r ∈ I.1ᶜ ∩ S₀ := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hrI, hr⟩
      rw [hne] at this
      exact Finset.notMem_empty r this
    let jOf : Fam1Idx → Fin (m + 1) := fun I => (I.1ᶜ ∩ S₀).min' (hcompl_inter_nonempty I)
    have hjOf_mem_compl : ∀ I : Fam1Idx, jOf I ∈ I.1ᶜ := fun I =>
      (Finset.mem_inter.mp ((I.1ᶜ ∩ S₀).min'_mem (hcompl_inter_nonempty I))).1
    have hjOf_lt : ∀ I : Fam1Idx, (jOf I).1 < k₀ := fun I =>
      (hmem_S₀ (jOf I)).mp (Finset.mem_inter.mp ((I.1ᶜ ∩ S₀).min'_mem (hcompl_inter_nonempty I))).2
    let zOf : Fam1Idx → K := fun I => z ⟨(jOf I).1, hjOf_lt I⟩
    have hi₀_zOf : ∀ I : Fam1Idx, i₀ (zOf I) = a (jOf I) := by
      intro I
      have hcast : Fin.castLE hk_le ⟨(jOf I).1, hjOf_lt I⟩ = jOf I := Fin.ext rfl
      rw [← hcast]
      exact (ha_ext ⟨(jOf I).1, hjOf_lt I⟩).symm
    let eFam : Finset (Fin (m + 1)) → ExteriorAlgebra k V :=
      fun S => ExteriorAlgebra.ιMulti_family k S.card e (Set.powersetCard.ofCard rfl)
    let fam1 : Fam1Idx → ExteriorAlgebra k V := fun I => eFam I.1
    let fam2 : Fam1Idx → ExteriorAlgebra k V :=
      fun I => ExteriorAlgebra.ι k (zOf I).1 * eFam (I.1ᶜ.erase (jOf I))
    let Idx := Fam1Idx ⊕ Fam1Idx
    let elem : Idx → ExteriorAlgebra k V
      | Sum.inl I => fam1 I
      | Sum.inr I => fam2 I
    let mkElem : Idx → SingleFormAlgebra α := fun x => Submodule.Quotient.mk (elem x)
    have hpair12_off : ∀ I I₀ : Fam1Idx, I ≠ I₀ → formEval α (fam1 I * fam2 I₀) = 0 := by
      intro I I₀ hne
      let R₀ : Finset (Fin (m + 1)) := I₀.1ᶜ.erase (jOf I₀)
      have hmem1 : eFam I.1 ∈ ⋀[k]^I.1.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
      have hmemz : ExteriorAlgebra.ι k (zOf I₀).1 ∈ ⋀[k]^1 V := ι_mem_exteriorPower_one _
      have hrearr : fam1 I * fam2 I₀ =
          ((-1 : ℤ) ^ (1 * I.1.card)) • (ExteriorAlgebra.ι k (zOf I₀).1 * (eFam I.1 * eFam R₀)) := by
        dsimp only [fam1, fam2, R₀]
        rw [← mul_assoc, exteriorAlgebra_anticomm hmem1 hmemz, smul_mul_assoc, mul_assoc]
      rw [hrearr, map_zsmul]
      by_cases hdisj : Disjoint I.1 R₀
      · let pI : Set.powersetCard (Fin (m + 1)) I.1.card := Set.powersetCard.ofCard rfl
        let pR : Set.powersetCard (Fin (m + 1)) R₀.card := Set.powersetCard.ofCard rfl
        have hmul := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k e pI pR hdisj
        have heq_mul : eFam I.1 * eFam R₀ = _ := hmul
        rw [heq_mul, mul_smul_comm, Units.smul_def, map_zsmul]
        let U : Finset (Fin (m + 1)) := I.1 ∪ R₀
        have hdisj_eq : ExteriorAlgebra.ιMulti_family k (I.1.card + R₀.card) e
            (Set.powersetCard.disjUnion (s := pI) (t := pR) hdisj) = eFam U := by
          have hcard_u : U.card = I.1.card + R₀.card := Finset.card_union_of_disjoint hdisj
          have hfn : ∀ (n : ℕ) (hn : n = U.card) (P : Set.powersetCard (Fin (m + 1)) n),
              P.val = U → ExteriorAlgebra.ιMulti_family k n e P = eFam U := by
            intro n hn P hP; subst hn; congr 1; apply Subtype.ext; exact hP
          exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pI, pR, U])
        rw [hdisj_eq]
        by_cases hUcard : U.card = m
        · have hR₀_card : R₀.card = I₀.1ᶜ.card - 1 := Finset.card_erase_of_mem (hjOf_mem_compl I₀)
          have hI₀c_pos : 1 ≤ I₀.1ᶜ.card := Finset.card_pos.mpr ⟨jOf I₀, hjOf_mem_compl I₀⟩
          have hsum_I₀ : I₀.1.card + I₀.1ᶜ.card = m + 1 := by simp
          have hU_eq : U.card = I.1.card + R₀.card := Finset.card_union_of_disjoint hdisj
          have hI_card_eq : I.1.card = I₀.1.card := by omega
          have hj_in_I : jOf I₀ ∈ I.1 := by
            by_contra hj_not
            have hsub : I.1 ⊆ I₀.1 := by
              intro x hx
              by_contra hx_not
              have hx_ne_j : x ≠ jOf I₀ := fun h => hj_not (h ▸ hx)
              have hx_R₀ : x ∈ R₀ :=
                Finset.mem_erase.mpr ⟨hx_ne_j, Finset.mem_compl.mpr hx_not⟩
              exact Finset.disjoint_left.mp hdisj hx hx_R₀
            have heq_I : I.1 = I₀.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
            exact hne (Subtype.ext heq_I)
          have hj_in_U : jOf I₀ ∈ U := Finset.mem_union_left R₀ hj_in_I
          rw [formEval_ι_mul]
          have heval_zero : ∀ (n : ℕ) (hn : n = m) (P : Set.powersetCard (Fin (m + 1)) n),
              P.val = U → formEval (α.curryLeft (zOf I₀).1) (ExteriorAlgebra.ιMulti_family k n e P) = 0 := by
            intro n hn P hP; subst hn
            let emb := Set.powersetCard.ofFinEmbEquiv.symm P
            change formEval (α.curryLeft (zOf I₀).1) (ExteriorAlgebra.ιMulti k n (e ∘ emb)) = 0
            rw [formEval_ιMulti, isotropicInsertionMap_spec α K hiso b₀ (zOf I₀), hi₀_zOf I₀]
            have hπ_comp : π ∘ (e ∘ emb) = a ∘ emb := by funext t; exact hπe (emb t)
            rw [hπ_comp]
            have hj_mem_P : jOf I₀ ∈ P.val := hP ▸ hj_in_U
            obtain ⟨t, ht⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hj_mem_P
            exact b₀.det.map_eq_zero_of_eq (Fin.cons (a (jOf I₀)) (a ∘ emb))
              (i := 0) (j := t.succ)
              (by simp [emb, ht]) (Fin.succ_ne_zero t).symm
          rw [heval_zero U.card hUcard (Set.powersetCard.ofCard rfl) rfl, smul_zero, smul_zero]
        · have hmemU : ExteriorAlgebra.ι k (zOf I₀).1 * eFam U ∈ ⋀[k]^(1 + U.card) V :=
            SetLike.GradedMul.mul_mem hmemz (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩)
          rw [formEval_eq_zero_of_mem_exteriorPower_ne α (by omega) hmemU, smul_zero, smul_zero]
      · have hmul := ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint k e
          (Set.powersetCard.ofCard (rfl : I.1.card = I.1.card))
          (Set.powersetCard.ofCard (rfl : R₀.card = R₀.card)) hdisj
        have heq0 : eFam I.1 * eFam R₀ = 0 := hmul
        rw [heq0, mul_zero, map_zero, smul_zero]
    have hpair12_diag : ∀ I₀ : Fam1Idx, formEval α (fam1 I₀ * fam2 I₀) ≠ 0 := by
      intro I₀
      let R₀ : Finset (Fin (m + 1)) := I₀.1ᶜ.erase (jOf I₀)
      have hmem1 : eFam I₀.1 ∈ ⋀[k]^I₀.1.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
      have hmemz : ExteriorAlgebra.ι k (zOf I₀).1 ∈ ⋀[k]^1 V := ι_mem_exteriorPower_one _
      have hrearr : fam1 I₀ * fam2 I₀ =
          ((-1 : ℤ) ^ (1 * I₀.1.card)) • (ExteriorAlgebra.ι k (zOf I₀).1 * (eFam I₀.1 * eFam R₀)) := by
        dsimp only [fam1, fam2, R₀]
        rw [← mul_assoc, exteriorAlgebra_anticomm hmem1 hmemz, smul_mul_assoc, mul_assoc]
      rw [hrearr, map_zsmul]
      have hdisj : Disjoint I₀.1 R₀ :=
        Disjoint.mono_right (Finset.erase_subset _ _) disjoint_compl_right
      let pI : Set.powersetCard (Fin (m + 1)) I₀.1.card := Set.powersetCard.ofCard rfl
      let pR : Set.powersetCard (Fin (m + 1)) R₀.card := Set.powersetCard.ofCard rfl
      have hmul := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k e pI pR hdisj
      have heq_mul : eFam I₀.1 * eFam R₀ = _ := hmul
      rw [heq_mul, mul_smul_comm, Units.smul_def, map_zsmul]
      let U : Finset (Fin (m + 1)) := Finset.univ.erase (jOf I₀)
      have hU_eq : I₀.1 ∪ R₀ = U := by
        ext x
        simp only [R₀, U, Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ,
          and_true]
        by_cases hx : x = jOf I₀
        · subst hx
          have hnot : jOf I₀ ∉ I₀.1 := Finset.mem_compl.mp (hjOf_mem_compl I₀)
          simp [hnot]
        · tauto
      have hUcard : U.card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        omega
      have hdisj_eq : ExteriorAlgebra.ιMulti_family k (I₀.1.card + R₀.card) e
          (Set.powersetCard.disjUnion (s := pI) (t := pR) hdisj) = eFam U := by
        have hcard_u : U.card = I₀.1.card + R₀.card := by
          rw [← hU_eq, Finset.card_union_of_disjoint hdisj]
        have hfn : ∀ (n : ℕ) (hn : n = U.card) (P : Set.powersetCard (Fin (m + 1)) n),
            P.val = U → ExteriorAlgebra.ιMulti_family k n e P = eFam U := by
          intro n hn P hP; subst hn; congr 1; apply Subtype.ext; exact hP
        exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pI, pR, hU_eq])
      rw [hdisj_eq, formEval_ι_mul]
      have heval_ne : ∀ (n : ℕ) (hn : n = m) (P : Set.powersetCard (Fin (m + 1)) n),
          P.val = U → formEval (α.curryLeft (zOf I₀).1) (ExteriorAlgebra.ιMulti_family k n e P) ≠ 0 := by
        intro n hn P hP; subst hn
        let emb := Set.powersetCard.ofFinEmbEquiv.symm P
        change formEval (α.curryLeft (zOf I₀).1) (ExteriorAlgebra.ιMulti k n (e ∘ emb)) ≠ 0
        rw [formEval_ιMulti, isotropicInsertionMap_spec α K hiso b₀ (zOf I₀), hi₀_zOf I₀]
        have hπ_comp : π ∘ (e ∘ emb) = a ∘ emb := by funext t; exact hπe (emb t)
        rw [hπ_comp]
        have hemb_ne : ∀ t : Fin n, emb t ≠ jOf I₀ := by
          intro t ht
          have hmemP : emb t ∈ P.val :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨t, rfl⟩
          rw [hP, ht] at hmemP
          exact (Finset.mem_erase.mp hmemP).1 rfl
        let σ : Equiv.Perm (Fin (n + 1)) :=
          Equiv.ofBijective (Fin.cons (jOf I₀) emb)
            (Finite.injective_iff_bijective.mp <| by
              intro x y
              refine Fin.cases ?_ (fun i => ?_) x
              · refine Fin.cases (fun _ => rfl) (fun j hxy => ?_) y
                exact absurd hxy.symm (hemb_ne j)
              · refine Fin.cases (fun hxy => ?_) (fun j hxy => ?_) y
                · exact absurd hxy (hemb_ne i)
                · exact congrArg Fin.succ (emb.injective hxy))
        have hcons_eq : Fin.cons (a (jOf I₀)) (a ∘ emb) = a ∘ σ := by
          ext x; refine Fin.cases rfl (fun _ => rfl) x
        rw [hcons_eq, b₀.det.map_perm]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simpa [Units.smul_def, hs] using ha_det_ne
      have hcore_ne := heval_ne U.card hUcard (Set.powersetCard.ofCard rfl) rfl
      rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := pI) (t := pR) hdisj).sign with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℤ (1 * I₀.1.card) with h2 | h2 <;>
        simpa [h1, h2] using hcore_ne
    have hpair22 : ∀ I I₀ : Fam1Idx, formEval α (fam2 I * fam2 I₀) = 0 := by
      intro I I₀
      let R : Finset (Fin (m + 1)) := I.1ᶜ.erase (jOf I)
      let R₀ : Finset (Fin (m + 1)) := I₀.1ᶜ.erase (jOf I₀)
      have hmemR : eFam R ∈ ⋀[k]^R.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
      have hmemz : ExteriorAlgebra.ι k (zOf I₀).1 ∈ ⋀[k]^1 V := ι_mem_exteriorPower_one _
      have hrearr : fam2 I * fam2 I₀ =
          ((-1 : ℤ) ^ (1 * R.card)) •
            (ExteriorAlgebra.ι k (zOf I).1 * ExteriorAlgebra.ι k (zOf I₀).1 * (eFam R * eFam R₀)) := by
        dsimp only [fam2, R, R₀]
        calc (ExteriorAlgebra.ι k (zOf I).1 * eFam R) * (ExteriorAlgebra.ι k (zOf I₀).1 * eFam R₀)
            = ExteriorAlgebra.ι k (zOf I).1 * ((eFam R * ExteriorAlgebra.ι k (zOf I₀).1) * eFam R₀) := by
                simp [mul_assoc]
          _ = ExteriorAlgebra.ι k (zOf I).1 *
                ((((-1 : ℤ) ^ (1 * R.card)) • (ExteriorAlgebra.ι k (zOf I₀).1 * eFam R)) * eFam R₀) := by
                rw [exteriorAlgebra_anticomm hmemR hmemz]
          _ = ((-1 : ℤ) ^ (1 * R.card)) •
                (ExteriorAlgebra.ι k (zOf I).1 * ExteriorAlgebra.ι k (zOf I₀).1 * (eFam R * eFam R₀)) := by
                rw [smul_mul_assoc, mul_smul_comm]
                congr 1
                simp [mul_assoc]
      rw [hrearr, map_zsmul, hiso (zOf I).1 (zOf I).2 (zOf I₀).1 (zOf I₀).2 _, smul_zero]
    have hli : LinearIndependent k mkElem := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hX : ∑ x : Idx, g x • elem x ∈ formIdealSubmodule (Submodule.span k ({α} : Set _)) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (formIdealSubmodule (Submodule.span k ({α} : Set _))).mkQ (∑ x : Idx, g x • elem x) = 0
        rw [map_sum]
        simpa [mkElem, map_smul] using hg
      have hX_eval : ∀ y : ExteriorAlgebra k V, formEval α ((∑ x : Idx, g x • elem x) * y) = 0 :=
        (mem_formIdealSubmodule_singleton α _).mp hX
      have hinl_zero : ∀ I₀ : Fam1Idx, g (Sum.inl I₀) = 0 := by
        intro I₀
        have h0 := hX_eval (fam2 I₀)
        rw [Finset.sum_mul, map_sum] at h0
        have hother : ∀ x : Idx, x ≠ Sum.inl I₀ → formEval α ((g x • elem x) * fam2 I₀) = 0 := by
          intro x hxne
          rw [smul_mul_assoc, map_smul]
          cases x with
          | inl I =>
            have hIne : I ≠ I₀ := fun h => hxne (by rw [h])
            rw [hpair12_off I I₀ hIne, smul_zero]
          | inr I =>
            change g (Sum.inr I) • formEval α (fam2 I * fam2 I₀) = 0
            rw [hpair22 I I₀, smul_zero]
        rw [Finset.sum_eq_single (Sum.inl I₀) (fun x _ hx => hother x hx)
            (fun h => absurd (Finset.mem_univ _) h)] at h0
        rw [smul_mul_assoc, map_smul, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_right (hpair12_diag I₀)
      have hinr_zero : ∀ I₀ : Fam1Idx, g (Sum.inr I₀) = 0 := by
        intro I₀
        have h0 := hX_eval (fam1 I₀)
        rw [Finset.sum_mul, map_sum] at h0
        have hother : ∀ x : Idx, x ≠ Sum.inr I₀ → formEval α ((g x • elem x) * fam1 I₀) = 0 := by
          intro x hxne
          cases x with
          | inl I =>
            rw [hinl_zero I, zero_smul, zero_mul, map_zero]
          | inr I =>
            have hIne : I ≠ I₀ := fun h => hxne (by rw [h])
            rw [smul_mul_assoc, map_smul]
            let R : Finset (Fin (m + 1)) := I.1ᶜ.erase (jOf I)
            have hmem2 : fam2 I ∈ ⋀[k]^(1 + R.card) V :=
              SetLike.GradedMul.mul_mem (ι_mem_exteriorPower_one _)
                (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩)
            have hmem1 : fam1 I₀ ∈ ⋀[k]^I₀.1.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
            change g (Sum.inr I) • formEval α (fam2 I * fam1 I₀) = 0
            rw [exteriorAlgebra_anticomm hmem2 hmem1, map_zsmul, hpair12_off I₀ I hIne.symm,
                smul_zero, smul_zero]
        rw [Finset.sum_eq_single (Sum.inr I₀) (fun x _ hx => hother x hx)
            (fun h => absurd (Finset.mem_univ _) h)] at h0
        rw [smul_mul_assoc, map_smul, smul_eq_mul] at h0
        let R₀ : Finset (Fin (m + 1)) := I₀.1ᶜ.erase (jOf I₀)
        have hmem2 : fam2 I₀ ∈ ⋀[k]^(1 + R₀.card) V :=
          SetLike.GradedMul.mul_mem (ι_mem_exteriorPower_one _)
            (ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩)
        have hmem1 : fam1 I₀ ∈ ⋀[k]^I₀.1.card V := ExteriorAlgebra.ιMulti_range k _ ⟨_, rfl⟩
        change g (Sum.inr I₀) * formEval α (fam2 I₀ * fam1 I₀) = 0 at h0
        rw [exteriorAlgebra_anticomm hmem2 hmem1, map_zsmul] at h0
        have hdiag_ne : ((-1 : ℤ) ^ (I₀.1.card * (1 + R₀.card))) • formEval α (fam1 I₀ * fam2 I₀) ≠ 0 := by
          rcases neg_one_pow_eq_or ℤ (I₀.1.card * (1 + R₀.card)) with hs | hs <;>
            simpa [hs] using hpair12_diag I₀
        exact (mul_eq_zero.mp h0).resolve_right hdiag_ne
      intro x
      cases x with
      | inl I => exact hinl_zero I
      | inr I => exact hinr_zero I
    have : Module.Finite k (ExteriorAlgebra k V) :=
      Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
    have : Module.Finite k (SingleFormAlgebra α) := Module.Finite.quotient _ _
    have hcard_le : Fintype.card Idx ≤ Module.finrank k (SingleFormAlgebra α) :=
      hli.fintype_card_le_finrank
    have hS₀_card : S₀.card = k₀ := by
      dsimp only [S₀]
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk_le), Finset.card_fin]
    have hS₀c_card : S₀ᶜ.card = m + 1 - k₀ := by
      have hadd := Finset.card_add_card_compl S₀
      rw [hS₀_card, Fintype.card_fin] at hadd
      omega
    have hsup_card : (Finset.univ.filter (fun I : Finset (Fin (m + 1)) => S₀ ⊆ I)).card =
        2 ^ (m + 1 - k₀) := by
      have hbij : Finset.univ.filter (fun I : Finset (Fin (m + 1)) => S₀ ⊆ I) =
          S₀ᶜ.powerset.image (fun T => S₀ ∪ T) := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_powerset]
        constructor
        · intro hsub
          refine ⟨I \ S₀, ?_, Finset.union_sdiff_of_subset hsub⟩
          intro x hx
          rw [Finset.mem_sdiff] at hx
          exact Finset.mem_compl.mpr hx.2
        · rintro ⟨T, _, rfl⟩
          exact Finset.subset_union_left
      have hinj_union : Set.InjOn (fun T : Finset (Fin (m + 1)) => S₀ ∪ T) (S₀ᶜ.powerset : Set _) := by
        intro T₁ hT₁ T₂ hT₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
        ext x
        by_cases hx : x ∈ S₀
        · have hx1 : x ∉ T₁ := fun h => Finset.mem_compl.mp (hT₁ h) hx
          have hx2 : x ∉ T₂ := fun h => Finset.mem_compl.mp (hT₂ h) hx
          simp [hx1, hx2]
        · have hmem : x ∈ S₀ ∪ T₁ ↔ x ∈ S₀ ∪ T₂ := by rw [heq]
          simpa [hx] using hmem
      rw [hbij, Finset.card_image_of_injOn hinj_union, Finset.card_powerset, hS₀c_card]
    have hfam1_card : Fintype.card Fam1Idx = 2 ^ (m + 1) - 2 ^ (m + 1 - k₀) := by
      dsimp only [Fam1Idx]
      rw [Fintype.card_subtype]
      have hsdiff : Finset.univ.filter (fun I : Finset (Fin (m + 1)) => ¬ S₀ ⊆ I) =
          Finset.univ \ Finset.univ.filter (fun I : Finset (Fin (m + 1)) => S₀ ⊆ I) := by
        ext I; simp
      rw [hsdiff, Finset.card_sdiff, Finset.inter_univ, hsup_card]
      simp
    have hidx_card : Fintype.card Idx = 2 * (2 ^ (m + 1) - 2 ^ (m + 1 - k₀)) := by
      dsimp only [Idx]
      rw [Fintype.card_sum, hfam1_card, two_mul]
    have h2pow1 : 2 * 2 ^ (m + 1) = 2 ^ (m + 1 + 1) := by
      rw [pow_succ (a := 2) (n := m + 1), mul_comm]
    have hsub_eq : m + 1 + 1 - k₀ = (m + 1 - k₀) + 1 := by omega
    have h2pow2 : 2 * 2 ^ (m + 1 - k₀) = 2 ^ (m + 1 + 1 - k₀) := by
      rw [hsub_eq, pow_succ, mul_comm]
    have h2mul_sub : 2 * (2 ^ (m + 1) - 2 ^ (m + 1 - k₀)) =
        2 ^ (m + 1 + 1) - 2 ^ (m + 1 + 1 - k₀) := by
      rw [Nat.mul_sub, h2pow1, h2pow2]
    rw [hidx_card, h2mul_sub] at hcard_le
    exact Nat.sub_le_iff_le_add.mp hcard_le

private theorem descend_effective_dim_bound (h2 : (2 : k) ≠ 0) {l : ℕ}
    (α : V [⋀^Fin l]→ₗ[k] k) (K : Submodule k V)
    (hker : contractionKer α ≤ K) (hiso : IsIsotropic α K)
    (hk5 : 5 + Module.finrank k (contractionKer α) ≤ Module.finrank k K)
    (hA : Module.finrank k (V ⧸ K) = l) :
    let k₀ := Module.finrank k K - Module.finrank k (contractionKer α)
    5 ≤ k₀ ∧ k₀ ≤ l ∧
      2 ^ (l + 1) ≤ Module.finrank k (SingleFormAlgebra α) + 2 ^ (l + 1 - k₀) := by
  classical
  let Z₀ := contractionKer α
  let k₀ := Module.finrank k K - Module.finrank k Z₀
  have hk5' : 5 ≤ k₀ := by dsimp only [k₀, Z₀]; omega
  have hα : α ≠ 0 := by
    intro h0
    have hZ_top : Z₀ = ⊤ := by
      rw [eq_top_iff]
      intro v _ y
      rw [h0, formEval_zero]
      rfl
    have hK_top : K = ⊤ := top_unique (hZ_top ▸ hker)
    have heq_dim : Module.finrank k (contractionKer α) = Module.finrank k K := by
      change Module.finrank k Z₀ = Module.finrank k K
      rw [hZ_top, hK_top]
    omega
  let U := V ⧸ Z₀
  let qZ : V →ₗ[k] U := Z₀.mkQ
  obtain ⟨σZ, hσZ⟩ := qZ.exists_rightInverse_of_surjective (Submodule.range_mkQ Z₀)
  have hqZσ : ∀ u : U, qZ (σZ u) = u := fun u => LinearMap.congr_fun hσZ u
  let α_eff : U [⋀^Fin l]→ₗ[k] k := α.compLinearMap σZ
  have hα_eq : ∀ v : Fin l → V, α v = α_eff (qZ ∘ v) := by
    intro v
    apply apply_eq_of_sub_mem_contractionKer α v (σZ ∘ qZ ∘ v)
    intro i
    change v i - σZ (qZ (v i)) ∈ Z₀
    rw [← Submodule.Quotient.mk_eq_zero]
    change qZ (v i - σZ (qZ (v i))) = 0
    rw [map_sub, hqZσ, sub_self]
  have hα_eff_ne : α_eff ≠ 0 := by
    intro h0
    apply hα
    ext v
    rw [hα_eq v, h0]
    rfl
  let FZ : ExteriorAlgebra k V →ₐ[k] ExteriorAlgebra k U := ExteriorAlgebra.map qZ
  have hFZ_surj : Function.Surjective FZ := by
    intro y
    have hy : y ∈ (⊤ : Submodule k (ExteriorAlgebra k U)) := trivial
    rw [← ExteriorAlgebra.ιMulti_span k] at hy
    refine Submodule.span_induction ?_ ⟨0, map_zero FZ⟩
      (fun a b _ _ ⟨x, hx⟩ ⟨w, hw⟩ => ⟨x + w, by rw [map_add, hx, hw]⟩)
      (fun c a _ ⟨x, hx⟩ => ⟨c • x, by rw [map_smul, hx]⟩) hy
    rintro _ ⟨⟨n, u⟩, rfl⟩
    refine ⟨ExteriorAlgebra.ιMulti k n (σZ ∘ u), ?_⟩
    simp only [FZ, ExteriorAlgebra.map_apply_ιMulti]
    congr 1; funext i; exact hqZσ (u i)
  have heval_FZ : ∀ x : ExteriorAlgebra k V, formEval α x = formEval α_eff (FZ x) := by
    intro x
    have hx : x ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
    rw [← ExteriorAlgebra.ιMulti_span k] at hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun c a _ ha => by simp [ha]) hx
    rintro _ ⟨⟨n, v⟩, rfl⟩
    simp only [FZ, ExteriorAlgebra.map_apply_ιMulti]
    by_cases hn : n = l
    · subst hn
      rw [formEval_ιMulti, formEval_ιMulti]
      exact hα_eq v
    · rw [formEval_ιMulti_of_ne _ hn, formEval_ιMulti_of_ne _ hn]
  have heff_U : IsEffective α_eff := by
    rw [IsEffective, Submodule.eq_bot_iff]
    intro u hu
    have hσu : σZ u ∈ contractionKer α := by
      intro y
      rw [heval_FZ, map_mul]
      have hι : FZ (ExteriorAlgebra.ι k (σZ u)) = ExteriorAlgebra.ι k u := by
        simp [FZ, hqZσ u]
      rw [hι]
      exact hu (FZ y)
    have h0 : qZ (σZ u) = 0 := (Submodule.Quotient.mk_eq_zero Z₀).mpr hσu
    rw [hqZσ u] at h0
    exact h0
  have hM_eq : Module.finrank k (SingleFormAlgebra α) =
      Module.finrank k (SingleFormAlgebra α_eff) := by
    let I_U := formIdealSubmodule (Submodule.span k ({α_eff} : Set _))
    let ψ : ExteriorAlgebra k V →ₗ[k] SingleFormAlgebra α_eff := I_U.mkQ.comp FZ.toLinearMap
    have hψ_surj : Function.Surjective ψ := (Submodule.mkQ_surjective I_U).comp hFZ_surj
    have hψ_ker : LinearMap.ker ψ = formIdealSubmodule (Submodule.span k ({α} : Set _)) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          mem_formIdealSubmodule_singleton, mem_formIdealSubmodule_singleton]
      constructor
      · intro hx y
        rw [heval_FZ, map_mul]
        exact hx (FZ y)
      · intro hx y'
        obtain ⟨y, rfl⟩ := hFZ_surj y'
        rw [← map_mul, ← heval_FZ]
        exact hx y
    calc Module.finrank k (SingleFormAlgebra α)
        = Module.finrank k (ExteriorAlgebra k V ⧸ LinearMap.ker ψ) :=
            LinearEquiv.finrank_eq (Submodule.quotEquivOfEq _ _ hψ_ker.symm)
      _ = Module.finrank k (LinearMap.range ψ) :=
            LinearEquiv.finrank_eq ψ.quotKerEquivRange
      _ = Module.finrank k (⊤ : Submodule k (SingleFormAlgebra α_eff)) := by
            rw [LinearMap.range_eq_top.mpr hψ_surj]
      _ = Module.finrank k (SingleFormAlgebra α_eff) := finrank_top _ _
  let Kbar : Submodule k U := K.map qZ
  have hiso_U : IsIsotropic α_eff Kbar := by
    intro u₁ hu₁ u₂ hu₂ y'
    rcases hu₁ with ⟨v₁, hv₁, rfl⟩
    rcases hu₂ with ⟨v₂, hv₂, rfl⟩
    obtain ⟨y, rfl⟩ := hFZ_surj y'
    have hι : ExteriorAlgebra.ι k (qZ v₁) * ExteriorAlgebra.ι k (qZ v₂) * FZ y =
        FZ (ExteriorAlgebra.ι k v₁ * ExteriorAlgebra.ι k v₂ * y) := by
      simp [FZ]
    rw [hι, ← heval_FZ]
    exact hiso v₁ hv₁ v₂ hv₂ y
  have hk₀_U : Module.finrank k Kbar = k₀ := by
    let fK : K →ₗ[k] U := qZ.domRestrict K
    have hrange : LinearMap.range fK = Kbar := by
      ext u
      simp only [LinearMap.mem_range, Subtype.exists, Kbar, Submodule.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
    have hker_eq : LinearMap.ker fK = Z₀.comap K.subtype := by
      ext x
      change qZ x.1 = 0 ↔ x.1 ∈ Z₀
      exact Submodule.Quotient.mk_eq_zero Z₀
    have hker_dim : Module.finrank k (LinearMap.ker fK) = Module.finrank k Z₀ := by
      rw [hker_eq]
      exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hker)
    have hrn := LinearMap.finrank_range_add_finrank_ker fK
    rw [hrange, hker_dim] at hrn
    dsimp only [k₀]
    omega
  have hAU : Module.finrank k (U ⧸ Kbar) = l := by
    rw [← hA]
    exact LinearEquiv.finrank_eq (Submodule.quotientQuotientEquivQuotient Z₀ K hker)
  have hk_le : k₀ ≤ l := by
    rw [← hk₀_U]
    exact effective_isotropic_finrank_le α_eff heff_U Kbar hiso_U (by omega) hAU
  have hbound := five_quad_small_dim h2 α_eff hα_eff_ne heff_U Kbar hiso_U hk₀_U hk5' hAU
  rw [← hM_eq] at hbound
  exact ⟨hk5', hk_le, hbound⟩

/-- **Lemma 5.2 (`five:quad:lift`).**
Let `τ` be an alternating `(l + 1)`-form on its effective space `V` over a field of char ≠ 2,
with `dim M(τ) < 2^(l + 2)`. Suppose `z : V` satisfies that `α = ι_z τ` has an isotropic
subspace `K ≤ V` containing `contractionKer α` with `dim (K / contractionKer α) ≥ 5` and
`dim (V / K) = l`. Then `V` contains an isotropic 3-space for `τ`. -/
theorem five_quad_lift (h2 : (2 : k) ≠ 0) {l : ℕ}
    (τ : V [⋀^Fin (l + 1)]→ₗ[k] k) (hτ : τ ≠ 0) (heff : IsEffective τ)
    (hsmall : Module.finrank k (SingleFormAlgebra τ) < 2 ^ (l + 2))
    (z : V) (K : Submodule k V)
    (hker : contractionKer (AlternatingMap.curryLeft τ z) ≤ K)
    (hiso : IsIsotropic (AlternatingMap.curryLeft τ z) K)
    (hk5 : 5 + Module.finrank k (contractionKer (AlternatingMap.curryLeft τ z)) ≤ Module.finrank k K)
    (hA : Module.finrank k (V ⧸ K) = l) :
    ∃ Y : Submodule k V, IsIsotropic τ Y ∧ Module.finrank k Y = 3 := by
  classical
  let _ := hτ
  let _ := heff
  obtain ⟨hk5', hk_le, hdim_α⟩ :=
    descend_effective_dim_bound h2 (τ.curryLeft z) K hker hiso hk5 hA
  set k₀ := Module.finrank k K - Module.finrank k (contractionKer (τ.curryLeft z))
  have hl5 : 5 ≤ l := le_trans hk5' hk_le
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, l = d + 3 := ⟨l - 3, by omega⟩
  have hd2 : 2 ≤ d := by omega
  let α : V [⋀^Fin (d + 3)]→ₗ[k] k := τ.curryLeft z
  let Z₀ : Submodule k V := contractionKer α
  have : Module.Finite k (ExteriorAlgebra k V) :=
    Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
  let T_τ := Submodule.span k ({τ} : Set (V [⋀^Fin (d + 3 + 1)]→ₗ[k] k))
  let I_τ := formIdealSubmodule T_τ
  let I_α := formIdealSubmodule (Submodule.span k ({α} : Set (V [⋀^Fin (d + 3)]→ₗ[k] k)))
  let N := SingleFormAlgebra τ
  have : Module.Finite k N := Module.Finite.quotient _ _
  let μ_z : N →ₗ[k] N := formAlgMulLeft T_τ z
  let R_z : Submodule k N := LinearMap.range μ_z
  let K_z : Submodule k N := LinearMap.ker μ_z
  have hR_le_K : R_z ≤ K_z := by
    rintro _ ⟨q, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (formAlgMulLeft_comp_self T_τ z) q
  have hker_mk : ∀ x : ExteriorAlgebra k V, I_τ.mkQ x ∈ K_z ↔ x ∈ I_α := by
    intro x
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (ExteriorAlgebra.ι k z * x) : N) = 0 ↔ x ∈ I_α
    rw [Submodule.Quotient.mk_eq_zero, mem_formIdealSubmodule_singleton,
        mem_formIdealSubmodule_singleton]
    constructor
    · intro hx y
      have h := hx y
      rw [mul_assoc, formEval_ι_mul] at h
      exact h
    · intro hx y
      rw [mul_assoc, formEval_ι_mul]
      exact hx y
  have hRz_dim : Module.finrank k R_z = Module.finrank k (SingleFormAlgebra α) := by
    let f : ExteriorAlgebra k V →ₗ[k] N := μ_z.comp I_τ.mkQ
    have hker_f : LinearMap.ker f = I_α := by
      ext x; exact hker_mk x
    have hrange_f : LinearMap.range f = R_z := by
      dsimp only [f, R_z]
      rw [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top]
    calc Module.finrank k R_z
        = Module.finrank k (LinearMap.range f) := by rw [hrange_f]
      _ = Module.finrank k (ExteriorAlgebra k V ⧸ LinearMap.ker f) :=
            (LinearEquiv.finrank_eq f.quotKerEquivRange).symm
      _ = Module.finrank k (SingleFormAlgebra α) :=
            LinearEquiv.finrank_eq (Submodule.quotEquivOfEq _ _ hker_f)
  let Q := N ⧸ R_z
  have : Module.Finite k Q := Module.Finite.quotient _ _
  let J_Q : Submodule k Q := K_z.map R_z.mkQ
  have hJQ_dim_eq : Module.finrank k J_Q + 2 * Module.finrank k (SingleFormAlgebra α) =
      Module.finrank k N := by
    let fQ : K_z →ₗ[k] Q := R_z.mkQ.domRestrict K_z
    have hrange_fQ : LinearMap.range fQ = J_Q := by
      ext q
      simp only [LinearMap.mem_range, Subtype.exists, J_Q, Submodule.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
    have hker_fQ : LinearMap.ker fQ = R_z.comap K_z.subtype := by
      ext x
      change R_z.mkQ x.1 = 0 ↔ x.1 ∈ R_z
      exact Submodule.Quotient.mk_eq_zero R_z
    have hker_fQ_dim : Module.finrank k (LinearMap.ker fQ) = Module.finrank k R_z := by
      rw [hker_fQ]
      exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hR_le_K)
    have hrn1 := LinearMap.finrank_range_add_finrank_ker fQ
    rw [hrange_fQ, hker_fQ_dim] at hrn1
    have hrn2 := LinearMap.finrank_range_add_finrank_ker μ_z
    change Module.finrank k R_z + Module.finrank k K_z = Module.finrank k N at hrn2
    rw [← hRz_dim]
    omega
  have hJQ_lt : Module.finrank k J_Q < 2 ^ d := by
    have h2pow_top : 2 ^ (d + 3 + 2) = 2 * 2 ^ (d + 3 + 1) := by
      rw [show d + 3 + 2 = (d + 3 + 1) + 1 by omega, pow_succ, mul_comm]
    have hsub_k : d + 3 + 2 - k₀ = (d + 3 + 1 - k₀) + 1 := by omega
    have h2pow_rem : 2 ^ (d + 3 + 2 - k₀) = 2 * 2 ^ (d + 3 + 1 - k₀) := by
      rw [hsub_k, pow_succ, mul_comm]
    have hrem_le : 2 ^ (d + 3 + 2 - k₀) ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsmall' : Module.finrank k N < 2 ^ (d + 3 + 2) := hsmall
    have hdim_α' : 2 ^ (d + 3 + 1) ≤
        Module.finrank k (SingleFormAlgebra α) + 2 ^ (d + 3 + 1 - k₀) := hdim_α
    omega
  let q_Q : ExteriorAlgebra k V →ₗ[k] Q := R_z.mkQ.comp I_τ.mkQ
  have hq_Q_zero_iff : ∀ x : ExteriorAlgebra k V,
      q_Q x = 0 ↔ ∃ u : ExteriorAlgebra k V, x - ExteriorAlgebra.ι k z * u ∈ I_τ := by
    intro x
    change R_z.mkQ (I_τ.mkQ x) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨n, hn⟩
      induction n using Submodule.Quotient.induction_on with
      | _ u =>
        refine ⟨u, ?_⟩
        rw [← Submodule.Quotient.mk_eq_zero]
        change I_τ.mkQ x - μ_z (Submodule.Quotient.mk u) = 0
        rw [hn, sub_self]
    · rintro ⟨u, hu⟩
      refine ⟨I_τ.mkQ u, ?_⟩
      apply eq_of_sub_eq_zero
      change μ_z (I_τ.mkQ u) - I_τ.mkQ x = 0
      rw [← neg_sub]
      have h0 : I_τ.mkQ (x - ExteriorAlgebra.ι k z * u) = 0 :=
        (Submodule.Quotient.mk_eq_zero I_τ).mpr hu
      rw [map_sub] at h0
      change I_τ.mkQ x - μ_z (I_τ.mkQ u) = 0 at h0
      rw [h0, neg_zero]
  have hq_Q_mul_right : ∀ {x : ExteriorAlgebra k V} (y : ExteriorAlgebra k V),
      q_Q x = 0 → q_Q (x * y) = 0 := by
    intro x y hx0
    obtain ⟨u, hu⟩ := (hq_Q_zero_iff x).mp hx0
    rw [hq_Q_zero_iff]
    refine ⟨u * y, ?_⟩
    have heq : x * y - ExteriorAlgebra.ι k z * (u * y) = (x - ExteriorAlgebra.ι k z * u) * y := by
      rw [sub_mul, mul_assoc]
    rw [heq]
    exact formIdealSubmodule_mul_right T_τ hu y
  have hq_Q_mem_JQ : ∀ {x : ExteriorAlgebra k V}, x ∈ I_α → q_Q x ∈ J_Q := by
    intro x hx
    exact ⟨I_τ.mkQ x, (hker_mk x).mpr hx, rfl⟩
  have hkill_Q : ∀ {r : ExteriorAlgebra k V} (hr : r ∈ I_α) {m : ℕ} (hm : d ≤ m) (w : Fin m → V),
      ∃ u : ExteriorAlgebra k V, r * ExteriorAlgebra.ιMulti k m w - ExteriorAlgebra.ι k z * u ∈ I_τ := by
    intro r hr m hm w
    rw [← hq_Q_zero_iff]
    by_contra hne
    let wFam : Finset (Fin m) → ExteriorAlgebra k V :=
      fun S => ExteriorAlgebra.ιMulti_family k S.card w (Set.powersetCard.ofCard rfl)
    have hw_univ_ne : q_Q (r * wFam Finset.univ) ≠ 0 := by
      have hw_eq : ∃ σ : Equiv.Perm (Fin m),
          wFam Finset.univ = (Equiv.Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti k m w := by
        let p : Set.powersetCard (Fin m) (Finset.univ : Finset (Fin m)).card := Set.powersetCard.ofCard rfl
        have hcard : (Finset.univ : Finset (Fin m)).card = m := Finset.card_fin m
        have hfn : ∀ (n : ℕ) (hn : n = m) (P : Set.powersetCard (Fin m) n), P.val = Finset.univ →
            ∃ σ : Equiv.Perm (Fin m),
              ExteriorAlgebra.ιMulti_family k n w P = (Equiv.Perm.sign σ : ℤ) • ExteriorAlgebra.ιMulti k m w := by
          intro n hn P _; subst hn
          let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _
            (Finite.injective_iff_bijective.1 (Set.powersetCard.ofFinEmbEquiv.symm P).injective)
          refine ⟨σ, ?_⟩
          change ExteriorAlgebra.ιMulti k n (w ∘ σ) = _
          rw [AlternatingMap.map_perm, Units.smul_def]
        exact hfn _ hcard p rfl
      obtain ⟨σ, hσ⟩ := hw_eq
      rw [hσ, mul_smul_comm, map_zsmul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simpa [hs] using hne
    let elemJ : Finset (Fin m) → J_Q := fun S =>
      ⟨q_Q (r * wFam S), hq_Q_mem_JQ (formIdealSubmodule_mul_right _ hr (wFam S))⟩
    have hli_J : LinearIndependent k elemJ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcQ : q_Q (∑ S : Finset (Fin m), c S • (r * wFam S)) = 0 := by
        have hc' := congrArg J_Q.subtype hc
        rw [map_zero, map_sum] at hc'
        rw [map_sum]
        simpa [elemJ, map_smul] using hc'
      have hsz_zero : ∀ sz : ℕ, ∀ S₀ : Finset (Fin m), S₀.card = sz → c S₀ = 0 := by
        intro sz
        induction sz using Nat.strong_induction_on with
        | _ sz ih =>
          intro S₀ hS₀_sz
          have h0 := hq_Q_mul_right (wFam S₀ᶜ) hcQ
          rw [Finset.sum_mul, map_sum] at h0
          have hother : ∀ S : Finset (Fin m), S ≠ S₀ →
              q_Q ((c S • (r * wFam S)) * wFam S₀ᶜ) = 0 := by
            intro S hS_ne
            by_cases hlt : S.card < S₀.card
            · rw [ih S.card (hS₀_sz ▸ hlt) S rfl, zero_smul, zero_mul, map_zero]
            · rw [smul_mul_assoc, map_smul, mul_assoc]
              have hnot_disj : ¬ Disjoint S S₀ᶜ := by
                intro hdisj
                have hsub : S ⊆ S₀ := fun a ha => by
                  by_contra hna
                  exact Finset.disjoint_left.mp hdisj ha (Finset.mem_compl.mpr hna)
                have hlt' : S.card < S₀.card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hS_ne⟩)
                exact hlt hlt'
              have hmul0 : wFam S * wFam S₀ᶜ = 0 :=
                ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint k w
                  (Set.powersetCard.ofCard (rfl : S.card = S.card))
                  (Set.powersetCard.ofCard (rfl : S₀ᶜ.card = S₀ᶜ.card)) hnot_disj
              rw [hmul0, mul_zero, map_zero, smul_zero]
          rw [Finset.sum_eq_single S₀ (fun S _ hS => hother S hS)
              (fun h => absurd (Finset.mem_univ S₀) h)] at h0
          rw [smul_mul_assoc, map_smul, mul_assoc] at h0
          have hdisj : Disjoint S₀ S₀ᶜ := disjoint_compl_right
          let pS₀ : Set.powersetCard (Fin m) S₀.card := Set.powersetCard.ofCard rfl
          let pS₀c : Set.powersetCard (Fin m) S₀ᶜ.card := Set.powersetCard.ofCard rfl
          have hmul := ExteriorAlgebra.ιMulti_family_mul_of_disjoint k w pS₀ pS₀c hdisj
          have heq_mul : wFam S₀ * wFam S₀ᶜ = _ := hmul
          rw [heq_mul, mul_smul_comm, Units.smul_def, map_zsmul] at h0
          have hdisj_eq : ExteriorAlgebra.ιMulti_family k (S₀.card + S₀ᶜ.card) w
              (Set.powersetCard.disjUnion (s := pS₀) (t := pS₀c) hdisj) = wFam Finset.univ := by
            have hcard_u : (Finset.univ : Finset (Fin m)).card = S₀.card + S₀ᶜ.card := by simp
            have hfn : ∀ (n : ℕ) (hn : n = (Finset.univ : Finset (Fin m)).card)
                (P : Set.powersetCard (Fin m) n), P.val = Finset.univ →
                ExteriorAlgebra.ιMulti_family k n w P = wFam Finset.univ := by
              intro n hn P hP; subst hn; congr 1; apply Subtype.ext; exact hP
            exact hfn _ hcard_u.symm _ (by simp [Set.powersetCard.disjUnion, pS₀, pS₀c])
          rw [hdisj_eq] at h0
          have hunit_ne : ((Set.powersetCard.permOfDisjoint (s := pS₀) (t := pS₀c) hdisj).sign : ℤ) •
              q_Q (r * wFam Finset.univ) ≠ 0 := by
            rcases Int.units_eq_one_or
              (Set.powersetCard.permOfDisjoint (s := pS₀) (t := pS₀c) hdisj).sign with hs | hs <;>
              simpa [hs] using hw_univ_ne
          exact (smul_eq_zero.mp h0).resolve_right hunit_ne
      intro S
      exact hsz_zero S.card S rfl
    have hcard_J := hli_J.fintype_card_le_finrank
    have hcard_pow : Fintype.card (Finset (Fin m)) = 2 ^ m := by simp
    rw [hcard_pow] at hcard_J
    have hpow_le : 2 ^ d ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have htwo_rel_zero : ∀ {R S : ExteriorAlgebra k V} (hR : R ∈ I_α) (hR2 : R ∈ ⋀[k]^2 V)
      (hS : S ∈ I_α) {m : ℕ} (hm : d ≤ m) (w : Fin m → V),
      formEval τ (R * (S * ExteriorAlgebra.ιMulti k m w)) = 0 := by
    intro R S hR hR2 hS m hm w
    obtain ⟨u, hu⟩ := hkill_Q hS hm w
    have hmul_mem := formIdealSubmodule_mul_left T_τ hu R
    have heval0 : formEval τ (R * (S * ExteriorAlgebra.ιMulti k m w - ExteriorAlgebra.ι k z * u)) = 0 := by
      have h1 := (mem_formIdealSubmodule_singleton τ _).mp hmul_mem 1
      simpa using h1
    rw [mul_sub, map_sub, sub_eq_zero] at heval0
    rw [heval0, ← mul_assoc]
    have hcomm : R * ExteriorAlgebra.ι k z = ExteriorAlgebra.ι k z * R := by
      have h := exteriorAlgebra_anticomm hR2 (ι_mem_exteriorPower_one z)
      simpa using h
    rw [hcomm, mul_assoc, formEval_ι_mul]
    exact (mem_formIdealSubmodule_singleton α R).mp hR u
  let K₀ : Submodule k K := Z₀.comap K.subtype
  obtain ⟨K₁, hcompl_K⟩ := Submodule.exists_isCompl K₀
  let Ktilde : Submodule k V := K₁.map K.subtype
  have hKtilde_le : Ktilde ≤ K := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hK₀_dim : Module.finrank k K₀ = Module.finrank k Z₀ :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hker)
  have hK₁_dim : Module.finrank k K₁ = k₀ := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl_K
    have hk5_Z : 5 + Module.finrank k Z₀ ≤ Module.finrank k K := hk5
    have hk₀_Z : k₀ = Module.finrank k K - Module.finrank k Z₀ := rfl
    omega
  have hKtilde_dim : Module.finrank k Ktilde = k₀ := by
    have heq : Ktilde = LinearMap.range (K.subtype.comp K₁.subtype) := by
      ext x
      simp only [Ktilde, Submodule.mem_map, LinearMap.mem_range, Subtype.exists]
      constructor
      · rintro ⟨y, hyK, hy1, hval⟩; exact ⟨y, hyK, hy1, hval⟩
      · rintro ⟨y, hyK, hy1, hval⟩; exact ⟨y, hyK, ⟨hy1, hval⟩⟩
    have hinj : Function.Injective (K.subtype.comp K₁.subtype) :=
      Subtype.val_injective.comp Subtype.val_injective
    rw [heq, LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj).symm, hK₁_dim]
  let A := V ⧸ K
  let π : V →ₗ[k] A := K.mkQ
  obtain ⟨σA, hσA⟩ := π.exists_rightInverse_of_surjective (Submodule.range_mkQ K)
  have hπσ : ∀ a : A, π (σA a) = a := fun a => LinearMap.congr_fun hσA a
  let b₀ : Module.Basis (Fin (d + 3)) k A := Module.finBasisOfFinrankEq k A hA
  let i₀ : K →ₗ[k] A := isotropicInsertionMap α K b₀
  let iK : Ktilde →ₗ[k] A := i₀.comp (Submodule.inclusion hKtilde_le)
  have hiK_inj : Function.Injective iK := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hxZ : x.1 ∈ Z₀ :=
      (isotropicInsertionMap_eq_zero_iff α K hiso b₀ ⟨x.1, hKtilde_le x.2⟩).mp hx
    rcases x.2 with ⟨y, hy1, hval⟩
    have hy0 : y ∈ K₀ := by
      change K.subtype y ∈ Z₀
      rw [hval]; exact hxZ
    have hy_bot : y ∈ K₀ ⊓ K₁ := ⟨hy0, hy1⟩
    rw [hcompl_K.disjoint.eq_bot, Submodule.mem_bot] at hy_bot
    apply Subtype.ext
    rw [← hval, hy_bot]
    rfl
  have hK_pair_Iα : ∀ {v w : V}, v ∈ K → w ∈ K → ExteriorAlgebra.ι k v * ExteriorAlgebra.ι k w ∈ I_α := by
    intro v w hv hw
    rw [mem_formIdealSubmodule_singleton]
    intro y
    exact hiso v hv w hw y
  have hpair_deg2 : ∀ v w : V, ExteriorAlgebra.ι k v * ExteriorAlgebra.ι k w ∈ ⋀[k]^2 V := fun v w =>
    SetLike.GradedMul.mul_mem (ι_mem_exteriorPower_one v) (ι_mem_exteriorPower_one w)
  have hΦ_eval : ∀ (v w : V) (u : Fin (d + 2) → V),
      ((τ.curryLeft v).curryLeft w) u =
        formEval τ ((ExteriorAlgebra.ι k v * ExteriorAlgebra.ι k w) *
          ExteriorAlgebra.ιMulti k (d + 2) u) := by
    intro v w u
    rw [mul_assoc, formEval_ι_mul, formEval_ι_mul, formEval_ιMulti]
  have hcase_a : ∀ {v w u₀ : V}, v ∈ K → w ∈ K → u₀ ∈ Z₀ → ∀ u' : Fin (d + 1) → V,
      ((τ.curryLeft v).curryLeft w) (Fin.cons u₀ u') = 0 := by
    intro v w u₀ hv hw hu₀ u'
    rw [hΦ_eval, ιMulti_cons]
    have hu₀_Iα : ExteriorAlgebra.ι k u₀ ∈ I_α := (mem_formIdealSubmodule_singleton α _).mpr hu₀
    exact htwo_rel_zero (hK_pair_Iα hv hw) (hpair_deg2 v w) hu₀_Iα (by omega) u'
  have hcase_b : ∀ {v w u₀ u₁ : V}, v ∈ K → w ∈ K → u₀ ∈ K → u₁ ∈ K → ∀ u'' : Fin d → V,
      ((τ.curryLeft v).curryLeft w) (Fin.cons u₀ (Fin.cons u₁ u'')) = 0 := by
    intro v w u₀ u₁ hv hw hu₀ hu₁ u''
    rw [hΦ_eval, ιMulti_cons, ιMulti_cons, ← mul_assoc (ExteriorAlgebra.ι k u₀)]
    exact htwo_rel_zero (hK_pair_Iα hv hw) (hpair_deg2 v w) (hK_pair_Iα hu₀ hu₁) le_rfl u''
  have hcase_c : ∀ (v w u₀ : Ktilde) (a : Fin (d + 1) → A),
      ((τ.curryLeft v.1).curryLeft w.1) (Fin.cons u₀.1 (σA ∘ a)) = 0 := by
    intro v w u₀ a
    have hEq1 : ∀ (u : K) (a' : Fin d → A),
        ((τ.curryLeft v.1).curryLeft w.1)
          (Fin.cons u.1 (σA ∘ Fin.cons (i₀ u) a')) = 0 := by
      intro u a'
      rw [hΦ_eval, comp_finCons, ιMulti_cons, ιMulti_cons, ← mul_assoc (ExteriorAlgebra.ι k u.1)]
      exact htwo_rel_zero (hK_pair_Iα (hKtilde_le v.2) (hKtilde_le w.2)) (hpair_deg2 v.1 w.1)
        (quad_rel_mem_formIdeal α K hiso b₀ σA hπσ u) le_rfl (σA ∘ a')
    have hEq2 : ∀ (u₁ u₂ : K) (a' : Fin d → A),
        ((τ.curryLeft v.1).curryLeft w.1) (Fin.cons u₁.1 (σA ∘ Fin.cons (i₀ u₂) a')) +
        ((τ.curryLeft v.1).curryLeft w.1) (Fin.cons u₂.1 (σA ∘ Fin.cons (i₀ u₁) a')) = 0 := by
      intro u₁ u₂ a'
      rw [hΦ_eval, hΦ_eval, ← map_add, ← mul_add,
          comp_finCons, comp_finCons, ιMulti_cons, ιMulti_cons, ιMulti_cons, ιMulti_cons,
          ← mul_assoc (ExteriorAlgebra.ι k u₁.1), ← mul_assoc (ExteriorAlgebra.ι k u₂.1), ← add_mul]
      exact htwo_rel_zero (hK_pair_Iα (hKtilde_le v.2) (hKtilde_le w.2)) (hpair_deg2 v.1 w.1)
        (quad_rel_polar_mem_formIdeal α K hiso b₀ σA hπσ u₁ u₂) le_rfl (σA ∘ a')
    have hself_v : ∀ u' : Fin (d + 1) → V,
        ((τ.curryLeft v.1).curryLeft w.1) (Fin.cons v.1 u') = 0 := by
      intro u'
      exact τ.map_eq_zero_of_eq (Fin.cons v.1 (Fin.cons w.1 (Fin.cons v.1 u')))
        (i := 0) (j := ((0 : Fin (d + 2)).succ).succ) rfl (Fin.succ_ne_zero _).symm
    have hself_w : ∀ u' : Fin (d + 1) → V,
        ((τ.curryLeft v.1).curryLeft w.1) (Fin.cons w.1 u') = 0 := by
      intro u'
      exact τ.map_eq_zero_of_eq (Fin.cons v.1 (Fin.cons w.1 (Fin.cons w.1 u')))
        (i := (0 : Fin (d + 3)).succ) (j := ((0 : Fin (d + 2)).succ).succ) rfl
        (fun h => Fin.succ_ne_zero 0 (Fin.succ_inj.mp h.symm))
    by_cases hvw_li : LinearIndependent k ![v, w]
    · by_cases hu_span : u₀ ∈ Submodule.span k ({v, w} : Set Ktilde)
      · obtain ⟨c₁, c₂, hcu⟩ := Submodule.mem_span_pair.mp hu_span
        have hu_val : u₀.1 = c₁ • v.1 + c₂ • w.1 := by
          have := congrArg Subtype.val hcu
          simpa using this.symm
        let ψ := (τ.curryLeft v.1).curryLeft w.1
        have hupd : Fin.cons u₀.1 (σA ∘ a) =
            Function.update (β := fun _ => V) (Fin.cons v.1 (σA ∘ a)) 0 (c₁ • v.1 + c₂ • w.1) := by
          ext i; refine Fin.cases hu_val (fun _ => rfl) i
        have hupd_v : Function.update (β := fun _ => V) (Fin.cons v.1 (σA ∘ a)) 0 v.1 =
            Fin.cons v.1 (σA ∘ a) := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        have hupd_w : Function.update (β := fun _ => V) (Fin.cons v.1 (σA ∘ a)) 0 w.1 =
            Fin.cons w.1 (σA ∘ a) := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        change ψ (Fin.cons u₀.1 (σA ∘ a)) = 0
        rw [hupd, ψ.map_update_add, ψ.map_update_smul, ψ.map_update_smul, hupd_v, hupd_w,
            hself_v, hself_w, smul_zero, smul_zero, add_zero]
      · have h3_li_K : LinearIndependent k ![v, w, u₀] :=
          linearIndependent_fin3_of_notMem_span hvw_li hu_span
        have h3_li_A : LinearIndependent k ![iK v, iK w, iK u₀] := by
          have h := h3_li_K.map' iK (LinearMap.ker_eq_bot.mpr hiK_inj)
          have hcomp : iK ∘ ![v, w, u₀] = ![iK v, iK w, iK u₀] := by
            ext j; fin_cases j <;> rfl
          rwa [hcomp] at h
        obtain ⟨b, hb_ext⟩ := extendToFinBasis (by omega : 3 ≤ d + 3) ![iK v, iK w, iK u₀] h3_li_A hA
        let j0 : Fin (d + 3) := ⟨0, by omega⟩
        let j1 : Fin (d + 3) := ⟨1, by omega⟩
        let j2 : Fin (d + 3) := ⟨2, by omega⟩
        have hb0 : b j0 = iK v := hb_ext 0
        have hb1 : b j1 = iK w := hb_ext 1
        have hb2 : b j2 = iK u₀ := hb_ext 2
        let Ψ : A [⋀^Fin (d + 1)]→ₗ[k] k :=
          (((τ.curryLeft v.1).curryLeft w.1).curryLeft u₀.1).compLinearMap σA
        change Ψ a = 0
        by_contra hne
        have ha_eq : a = fun r => ∑ q : Fin (d + 3), b.repr (a r) q • b q := by
          ext r; exact (b.sum_repr (a r)).symm
        rw [ha_eq] at hne
        obtain ⟨idx, hidx_ne⟩ := exists_fin_choice_apply_ne_zero Ψ b (fun r q => b.repr (a r) q) hne
        by_cases hinj : Function.Injective idx
        · let S : Finset (Fin (d + 3)) := Finset.univ.image idx
          have hhit : j0 ∈ S ∨ j1 ∈ S ∨ j2 ∈ S := by
            by_contra hmiss
            push Not at hmiss
            rcases hmiss with ⟨hm0, hm1, hm2⟩
            have hsub : ({j0, j1, j2} : Finset (Fin (d + 3))) ⊆ Sᶜ := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_compl.mpr hm0
              · exact Finset.mem_compl.mpr hm1
              · exact Finset.mem_compl.mpr hm2
            have hcard3 : ({j0, j1, j2} : Finset (Fin (d + 3))).card = 3 := by
              have h012 : j0 ∉ ({j1, j2} : Finset (Fin (d + 3))) := by
                simp [j0, j1, j2, Fin.ext_iff]
              have h12 : j1 ∉ ({j2} : Finset (Fin (d + 3))) := by
                simp [j1, j2, Fin.ext_iff]
              rw [Finset.card_insert_of_notMem h012, Finset.card_insert_of_notMem h12,
                  Finset.card_singleton]
            have hScard : S.card = d + 1 := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
            have hadd := Finset.card_add_card_compl S
            rw [hScard, Fintype.card_fin] at hadd
            have hle_c := Finset.card_le_card hsub
            omega
          have hzero_of_hit : ∀ {r : Fin (d + 1)},
              (idx r = j0 ∨ idx r = j1 ∨ idx r = j2) → Ψ (b ∘ idx) = 0 := by
            intro r hcases
            let a' : Fin d → A := (b ∘ idx) ∘ r.succAbove
            have hperm_eq : (b ∘ idx) ∘ consSuccAbovePerm r = Fin.cons (b (idx r)) a' := by
              ext t; refine Fin.cases rfl (fun _ => rfl) t
            have hperm_val := Ψ.map_perm (b ∘ idx) (consSuccAbovePerm r)
            suffices hcons0 : Ψ (Fin.cons (b (idx r)) a') = 0 by
              rw [← hperm_eq, hperm_val] at hcons0
              rcases Int.units_eq_one_or (Equiv.Perm.sign (consSuccAbovePerm r)) with hs | hs <;>
                simpa [Units.smul_def, hs] using hcons0
            rcases hcases with hr0 | hr1 | hr2
            · rw [hr0, hb0]
              change ((τ.curryLeft v.1).curryLeft w.1)
                (Fin.cons u₀.1 (σA ∘ Fin.cons (i₀ ⟨v.1, hKtilde_le v.2⟩) a')) = 0
              have hpol := hEq2 ⟨u₀.1, hKtilde_le u₀.2⟩ ⟨v.1, hKtilde_le v.2⟩ a'
              rw [hself_v, add_zero] at hpol
              exact hpol
            · rw [hr1, hb1]
              change ((τ.curryLeft v.1).curryLeft w.1)
                (Fin.cons u₀.1 (σA ∘ Fin.cons (i₀ ⟨w.1, hKtilde_le w.2⟩) a')) = 0
              have hpol := hEq2 ⟨u₀.1, hKtilde_le u₀.2⟩ ⟨w.1, hKtilde_le w.2⟩ a'
              rw [hself_w, add_zero] at hpol
              exact hpol
            · rw [hr2, hb2]
              exact hEq1 ⟨u₀.1, hKtilde_le u₀.2⟩ a'
          rcases hhit with h0 | h1 | h2
          · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h0
            exact hidx_ne (hzero_of_hit (Or.inl hr))
          · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h1
            exact hidx_ne (hzero_of_hit (Or.inr (Or.inl hr)))
          · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h2
            exact hidx_ne (hzero_of_hit (Or.inr (Or.inr hr)))
        · exact hidx_ne (Ψ.map_eq_zero_of_not_injective _
            fun h => hinj (fun i j hij => h (by simp [hij])))
    · rw [hΦ_eval, ι_mul_ι_eq_zero_of_not_linearIndependent v.1 w.1 (not_li_val_of_not_li hvw_li),
          zero_mul, map_zero]
  let B_fun : Ktilde → Ktilde → A :=
    fun v w => poincareDual b₀ (((τ.curryLeft v.1).curryLeft w.1).compLinearMap σA)
  let B : Ktilde →ₗ[k] Ktilde →ₗ[k] A :=
    { toFun := fun v =>
        { toFun := fun w => B_fun v w
          map_add' := fun w₁ w₂ => by
            dsimp only [B_fun]
            have h : ((τ.curryLeft v.1).curryLeft (w₁ + w₂).1).compLinearMap σA =
                ((τ.curryLeft v.1).curryLeft w₁.1).compLinearMap σA +
                ((τ.curryLeft v.1).curryLeft w₂.1).compLinearMap σA := by
              ext a; change (τ.curryLeft v.1).curryLeft (w₁.1 + w₂.1) (σA ∘ a) = _
              rw [curryLeft_add]; rfl
            rw [h, map_add]
          map_smul' := fun c w => by
            dsimp only [B_fun]
            have h : ((τ.curryLeft v.1).curryLeft (c • w).1).compLinearMap σA =
                c • ((τ.curryLeft v.1).curryLeft w.1).compLinearMap σA := by
              ext a; change (τ.curryLeft v.1).curryLeft (c • w.1) (σA ∘ a) = _
              rw [curryLeft_smul]; rfl
            rw [h, map_smul, RingHom.id_apply] }
      map_add' := fun v₁ v₂ => by
        ext w
        dsimp only [B_fun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h : ((τ.curryLeft (v₁ + v₂).1).curryLeft w.1).compLinearMap σA =
            ((τ.curryLeft v₁.1).curryLeft w.1).compLinearMap σA +
            ((τ.curryLeft v₂.1).curryLeft w.1).compLinearMap σA := by
          ext a
          change (τ.curryLeft (v₁.1 + v₂.1)).curryLeft w.1 (σA ∘ a) = _
          rw [curryLeft_add]; rfl
        rw [h, map_add]
      map_smul' := fun c v => by
        ext w
        dsimp only [B_fun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        have h : ((τ.curryLeft (c • v).1).curryLeft w.1).compLinearMap σA =
            c • ((τ.curryLeft v.1).curryLeft w.1).compLinearMap σA := by
          ext a
          change (τ.curryLeft (c • v.1)).curryLeft w.1 (σA ∘ a) = _
          rw [curryLeft_smul]; rfl
        rw [h, map_smul] }
  have hB_spec : ∀ (v w : Ktilde) (a : Fin (d + 2) → A),
      b₀.det (Fin.cons (B v w) a) = ((τ.curryLeft v.1).curryLeft w.1) (σA ∘ a) :=
    fun v w a => poincareDual_spec b₀ (((τ.curryLeft v.1).curryLeft w.1).compLinearMap σA) a
  have hB_alt : ∀ v : Ktilde, B v v = 0 := by
    intro v
    change poincareDual b₀ (((τ.curryLeft v.1).curryLeft v.1).compLinearMap σA) = 0
    rw [curryLeft_curryLeft_self]
    have h0 : (0 : V [⋀^Fin (d + 2)]→ₗ[k] k).compLinearMap σA = 0 := by ext a; rfl
    rw [h0, map_zero]
  have hB_span : ∀ v w : Ktilde, B v w ∈ Submodule.span k ({iK v, iK w} : Set A) := by
    intro v w
    by_cases hvw_li : LinearIndependent k ![v, w]
    · by_contra hnot_span
      have h2_li_A : LinearIndependent k ![iK v, iK w] := by
        have h := hvw_li.map' iK (LinearMap.ker_eq_bot.mpr hiK_inj)
        have hcomp : iK ∘ ![v, w] = ![iK v, iK w] := by ext j; fin_cases j <;> rfl
        rwa [hcomp] at h
      have h3_li_A : LinearIndependent k ![iK v, iK w, B v w] :=
        linearIndependent_fin3_of_notMem_span h2_li_A hnot_span
      obtain ⟨b, hb_ext⟩ := extendToFinBasis (by omega : 3 ≤ d + 3) ![iK v, iK w, B v w] h3_li_A hA
      let j0 : Fin (d + 3) := ⟨0, by omega⟩
      let j1 : Fin (d + 3) := ⟨1, by omega⟩
      let j2 : Fin (d + 3) := ⟨2, by omega⟩
      have hb0 : b j0 = iK v := hb_ext 0
      have hb1 : b j1 = iK w := hb_ext 1
      have hb2 : b j2 = B v w := hb_ext 2
      let a' : Fin d → A := fun r => b ⟨r.1 + 3, by omega⟩
      let tup : Fin (d + 3) → A := Fin.cons (B v w) (Fin.cons (iK v) (Fin.cons (iK w) a'))
      let σ : Equiv.Perm (Fin (d + 3)) := (Equiv.swap j1 j2).trans (Equiv.swap j0 j2)
      have htup_eq : tup = b ∘ σ := by
        ext x
        refine Fin.cases ?_ (fun x1 => Fin.cases ?_ (fun x2 => Fin.cases ?_ (fun r => ?_) x2) x1) x
        · change B v w = b (Equiv.swap j0 j2 (Equiv.swap j1 j2 j0))
          have h10 : j0 ≠ j1 := by simp [j0, j1]
          have h20 : j0 ≠ j2 := by simp [j0, j2, Fin.ext_iff]
          rw [Equiv.swap_apply_of_ne_of_ne h10 h20, Equiv.swap_apply_left, hb2]
        · change iK v = b (Equiv.swap j0 j2 (Equiv.swap j1 j2 j1))
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hb0]
        · change iK w = b (Equiv.swap j0 j2 (Equiv.swap j1 j2 j2))
          have h10 : j1 ≠ j0 := by simp [j0, j1]
          have h12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12, hb1]
        · change b ⟨r.1 + 3, _⟩ = b (Equiv.swap j0 j2 (Equiv.swap j1 j2 ⟨r.1 + 3, _⟩))
          have hr0 : (⟨r.1 + 3, by omega⟩ : Fin (d + 3)) ≠ j0 := by simp [j0, Fin.ext_iff]
          have hr1 : (⟨r.1 + 3, by omega⟩ : Fin (d + 3)) ≠ j1 := by simp [j1, Fin.ext_iff]
          have hr2 : (⟨r.1 + 3, by omega⟩ : Fin (d + 3)) ≠ j2 := by simp [j2, Fin.ext_iff]
          rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2, Equiv.swap_apply_of_ne_of_ne hr0 hr2]
      have hdet_ne : b₀.det tup ≠ 0 := by
        rw [htup_eq, b₀.det.map_perm]
        have hb_det : b₀.det b ≠ 0 := (b₀.isUnit_det b).ne_zero
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
          simpa [Units.smul_def, hs] using hb_det
      have hdet_zero : b₀.det tup = 0 := by
        dsimp only [tup]
        rw [hB_spec, hΦ_eval, comp_finCons, comp_finCons, ιMulti_cons, ιMulti_cons]
        let Rv := ExteriorAlgebra.ι k v.1 * ExteriorAlgebra.ι k (σA (iK v))
        let Sw := ExteriorAlgebra.ι k w.1 * ExteriorAlgebra.ι k (σA (iK w))
        have hswap_mid : ExteriorAlgebra.ι k w.1 * ExteriorAlgebra.ι k (σA (iK v)) =
            (-1 : ℤ) • (ExteriorAlgebra.ι k (σA (iK v)) * ExteriorAlgebra.ι k w.1) := by
          simpa using exteriorAlgebra_anticomm
            (ι_mem_exteriorPower_one w.1) (ι_mem_exteriorPower_one (σA (iK v)))
        have hrearr : (ExteriorAlgebra.ι k v.1 * ExteriorAlgebra.ι k w.1) *
            (ExteriorAlgebra.ι k (σA (iK v)) *
              (ExteriorAlgebra.ι k (σA (iK w)) * ExteriorAlgebra.ιMulti k d (σA ∘ a'))) =
            (-1 : ℤ) • (Rv * (Sw * ExteriorAlgebra.ιMulti k d (σA ∘ a'))) := by
          calc (ExteriorAlgebra.ι k v.1 * ExteriorAlgebra.ι k w.1) *
                (ExteriorAlgebra.ι k (σA (iK v)) *
                  (ExteriorAlgebra.ι k (σA (iK w)) * ExteriorAlgebra.ιMulti k d (σA ∘ a')))
              = ExteriorAlgebra.ι k v.1 * ((ExteriorAlgebra.ι k w.1 * ExteriorAlgebra.ι k (σA (iK v))) *
                  (ExteriorAlgebra.ι k (σA (iK w)) * ExteriorAlgebra.ιMulti k d (σA ∘ a'))) := by
                  simp [mul_assoc]
            _ = ExteriorAlgebra.ι k v.1 * (((-1 : ℤ) • (ExteriorAlgebra.ι k (σA (iK v)) * ExteriorAlgebra.ι k w.1)) *
                  (ExteriorAlgebra.ι k (σA (iK w)) * ExteriorAlgebra.ιMulti k d (σA ∘ a'))) := by
                  rw [hswap_mid]
            _ = (-1 : ℤ) • (Rv * (Sw * ExteriorAlgebra.ιMulti k d (σA ∘ a'))) := by
                  rw [smul_mul_assoc, mul_smul_comm]
                  congr 1
                  simp [Rv, Sw, mul_assoc]
        rw [hrearr, map_zsmul]
        have hRv : Rv ∈ I_α := quad_rel_mem_formIdeal α K hiso b₀ σA hπσ ⟨v.1, hKtilde_le v.2⟩
        have hSw : Sw ∈ I_α := quad_rel_mem_formIdeal α K hiso b₀ σA hπσ ⟨w.1, hKtilde_le w.2⟩
        rw [htwo_rel_zero hRv (hpair_deg2 v.1 (σA (iK v))) hSw le_rfl (σA ∘ a'), smul_zero]
      exact hdet_ne hdet_zero
    · have hB0 : B v w = 0 := by
        change poincareDual b₀ (((τ.curryLeft v.1).curryLeft w.1).compLinearMap σA) = 0
        have hcomp0 : ((τ.curryLeft v.1).curryLeft w.1).compLinearMap σA = 0 := by
          ext a
          change ((τ.curryLeft v.1).curryLeft w.1) (σA ∘ a) = 0
          rw [hΦ_eval,
              ι_mul_ι_eq_zero_of_not_linearIndependent v.1 w.1 (not_li_val_of_not_li hvw_li),
              zero_mul, map_zero]
        rw [hcomp0, map_zero]
      rw [hB0]
      exact Submodule.zero_mem _
  obtain ⟨χ, hχ⟩ := alt_bilinear_span_form
    (by rw [hKtilde_dim]; omega) iK hiK_inj B hB_alt hB_span
  let K'_sub : Submodule k Ktilde := LinearMap.ker χ
  have hK'_dim : 3 ≤ Module.finrank k K'_sub := by
    have hrn := LinearMap.finrank_range_add_finrank_ker χ
    have hrange_le : Module.finrank k (LinearMap.range χ) ≤ 1 := by
      have hle := Submodule.finrank_le (LinearMap.range χ)
      rw [Module.finrank_self] at hle
      exact hle
    change Module.finrank k (LinearMap.range χ) + Module.finrank k K'_sub =
      Module.finrank k Ktilde at hrn
    omega
  let bK' : Module.Basis (Fin (Module.finrank k K'_sub)) k K'_sub := Module.finBasis k K'_sub
  let f3 : Fin 3 → V := fun j => ((bK' (Fin.castLE hK'_dim j)).1 : V)
  have hf3_li : LinearIndependent k f3 := by
    have h1 : LinearIndependent k (bK' ∘ Fin.castLE hK'_dim) :=
      bK'.linearIndependent.comp (Fin.castLE hK'_dim) (Fin.castLE_injective hK'_dim)
    exact h1.map' (Ktilde.subtype.comp K'_sub.subtype)
      (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp Subtype.val_injective))
  let Y : Submodule k V := Submodule.span k (Set.range f3)
  have hY_dim : Module.finrank k Y = 3 := by
    rw [finrank_span_eq_card hf3_li, Fintype.card_fin]
  have hY_sub : ∀ y ∈ Y, ∃ y' : Ktilde, y'.1 = y ∧ χ y' = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ⟨0, rfl, map_zero χ⟩
      (fun a₁ a₂ _ _ ⟨y₁, hy₁, hχ₁⟩ ⟨y₂, hy₂, hχ₂⟩ =>
        ⟨y₁ + y₂, by simp [hy₁, hy₂], by rw [map_add, hχ₁, hχ₂, add_zero]⟩)
      (fun c a₁ _ ⟨y₁, hy₁, hχ₁⟩ =>
        ⟨c • y₁, by simp [hy₁], by rw [map_smul, hχ₁, smul_zero]⟩) hy
    rintro _ ⟨j, rfl⟩
    exact ⟨(bK' (Fin.castLE hK'_dim j)).1, rfl, (bK' (Fin.castLE hK'_dim j)).2⟩
  have hV_split : ∀ x : V, ∃ xZ ∈ Z₀, ∃ xK ∈ Ktilde, x = xZ + (xK + σA (π x)) := by
    intro x
    have hxK : x - σA (π x) ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change π (x - σA (π x)) = 0
      rw [map_sub, hπσ, sub_self]
    let p := (K₀.prodEquivOfIsCompl K₁ hcompl_K).symm ⟨x - σA (π x), hxK⟩
    have hp : (p.1.1 : K) + p.2.1 = ⟨x - σA (π x), hxK⟩ :=
      (K₀.prodEquivOfIsCompl K₁ hcompl_K).apply_symm_apply ⟨x - σA (π x), hxK⟩
    have hp_val : (p.1.1.1 : V) + p.2.1.1 = x - σA (π x) := congrArg Subtype.val hp
    refine ⟨p.1.1.1, p.1.2, p.2.1.1, ⟨p.2.1, p.2.2, rfl⟩, ?_⟩
    calc x = (x - σA (π x)) + σA (π x) := (sub_add_cancel x _).symm
      _ = (p.1.1.1 + p.2.1.1) + σA (π x) := by rw [hp_val]
      _ = p.1.1.1 + (p.2.1.1 + σA (π x)) := add_assoc _ _ _
  have hiso_Y : IsIsotropic τ Y := by
    intro v₀ hv₀ w₀ hw₀ y
    obtain ⟨v, rfl, hχv⟩ := hY_sub v₀ hv₀
    obtain ⟨w, rfl, hχw⟩ := hY_sub w₀ hw₀
    have hBvw : B v w = 0 := by rw [hχ, hχv, hχw, zero_smul, zero_smul, sub_zero]
    have hcase_d : ∀ a : Fin (d + 2) → A, ((τ.curryLeft v.1).curryLeft w.1) (σA ∘ a) = 0 := by
      intro a
      rw [← hB_spec, hBvw]
      exact b₀.det.map_coord_zero 0 rfl
    have htuple_zero : ∀ u : Fin (d + 2) → V,
        formEval τ ((ExteriorAlgebra.ι k v.1 * ExteriorAlgebra.ι k w.1) *
          ExteriorAlgebra.ιMulti k (d + 2) u) = 0 := by
      intro u
      rw [← hΦ_eval]
      let Φ : V [⋀^Fin (d + 2)]→ₗ[k] k := (τ.curryLeft v.1).curryLeft w.1
      change Φ u = 0
      by_contra hne
      choose uZ huZ uK huK hsplit using fun r => hV_split (u r)
      have hu_eq : u = fun r => uZ r + (uK r + σA (π (u r))) := by
        ext r; exact hsplit r
      rw [hu_eq] at hne
      obtain ⟨mask1, hmask1_ne⟩ :=
        exists_choice_apply_ne_zero Φ uZ (fun r => uK r + σA (π (u r))) hne
      have hmask1_false : ∀ r : Fin (d + 2), mask1 r = false := by
        intro r
        by_contra htr
        have hm1 : mask1 r = true := Bool.eq_true_of_not_eq_false htr
        let w1 : Fin (d + 2) → V := fun i => if mask1 i then uZ i else uK i + σA (π (u i))
        have hw1_perm : w1 ∘ consSuccAbovePerm r = Fin.cons (uZ r) (w1 ∘ r.succAbove) := by
          ext i
          refine Fin.cases ?_ (fun _ => rfl) i
          change w1 r = uZ r
          simp [w1, hm1]
        have hp := Φ.map_perm w1 (consSuccAbovePerm r)
        rw [hw1_perm, hcase_a (hKtilde_le v.2) (hKtilde_le w.2) (huZ r)] at hp
        have hw1_zero : Φ w1 = 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign (consSuccAbovePerm r)) with hs | hs <;>
            simpa [Units.smul_def, hs] using hp.symm
        exact hmask1_ne hw1_zero
      simp only [hmask1_false, Bool.false_eq_true, ↓reduceIte] at hmask1_ne
      obtain ⟨mask2, hmask2_ne⟩ :=
        exists_choice_apply_ne_zero Φ uK (fun r => σA (π (u r))) hmask1_ne
      let w2 : Fin (d + 2) → V := fun r => if mask2 r then uK r else σA (π (u r))
      change Φ w2 ≠ 0 at hmask2_ne
      let SK : Finset (Fin (d + 2)) := Finset.univ.filter (fun r => mask2 r = true)
      by_cases hSK2 : 2 ≤ SK.card
      · obtain ⟨r₁, hr₁, r₂, hr₂, hr_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < SK.card)
        have hm_r1 : mask2 r₁ = true := (Finset.mem_filter.mp hr₁).2
        have hm_r2 : mask2 r₂ = true := (Finset.mem_filter.mp hr₂).2
        have hex_t : ∃ t : Fin (d + 1), r₁.succAbove t = r₂ := by
          have hr2_mem : r₂ ∈ Finset.univ.erase r₁ :=
            Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ r₂⟩
          have hcard_er : (Finset.univ.erase r₁).card = d + 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_fin]; omega
          have himg : Finset.univ.image r₁.succAbove = Finset.univ.erase r₁ := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne r₁ t, Finset.mem_univ _⟩
            · rw [hcard_er, Finset.card_image_of_injective _ Fin.succAbove_right_injective,
                  Finset.card_fin]
          rw [← himg] at hr2_mem
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hr2_mem
          exact ⟨t, ht⟩
        obtain ⟨t, ht⟩ := hex_t
        let w2' : Fin (d + 1) → V := w2 ∘ r₁.succAbove
        have hw2_perm1 : w2 ∘ consSuccAbovePerm r₁ = Fin.cons (uK r₁) w2' := by
          ext i
          refine Fin.cases ?_ (fun _ => rfl) i
          change w2 r₁ = uK r₁
          simp [w2, hm_r1]
        have hw2_perm2 : w2' ∘ consSuccAbovePerm t = Fin.cons (uK r₂) (w2' ∘ t.succAbove) := by
          ext i
          refine Fin.cases ?_ (fun _ => rfl) i
          change w2 (r₁.succAbove t) = uK r₂
          rw [ht]; simp [w2, hm_r2]
        have h0_inner : (Φ.curryLeft (uK r₁)) w2' = 0 := by
          have hp2 := (Φ.curryLeft (uK r₁)).map_perm w2' (consSuccAbovePerm t)
          rw [hw2_perm2] at hp2
          have hb0 : (Φ.curryLeft (uK r₁)) (Fin.cons (uK r₂) (w2' ∘ t.succAbove)) = 0 :=
            hcase_b (hKtilde_le v.2) (hKtilde_le w.2) (hKtilde_le (huK r₁)) (hKtilde_le (huK r₂)) _
          rw [hb0] at hp2
          rcases Int.units_eq_one_or (Equiv.Perm.sign (consSuccAbovePerm t)) with hs | hs <;>
            simpa [Units.smul_def, hs] using hp2.symm
        have hp1 := Φ.map_perm w2 (consSuccAbovePerm r₁)
        rw [hw2_perm1] at hp1
        change Φ (Fin.cons (uK r₁) w2') = _ at hp1
        rw [show Φ (Fin.cons (uK r₁) w2') = (Φ.curryLeft (uK r₁)) w2' from rfl, h0_inner] at hp1
        have hw2_zero : Φ w2 = 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign (consSuccAbovePerm r₁)) with hs | hs <;>
            simpa [Units.smul_def, hs] using hp1.symm
        exact hmask2_ne hw2_zero
      · by_cases hSK1 : SK.card = 1
        · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hSK1
          have hr₀_mem : r₀ ∈ SK := by rw [hr₀]; exact Finset.mem_singleton_self r₀
          have hm_r0 : mask2 r₀ = true := (Finset.mem_filter.mp hr₀_mem).2
          have hw2_other : ∀ j : Fin (d + 1), w2 (r₀.succAbove j) = σA (π (u (r₀.succAbove j))) := by
            intro j
            have hnot : r₀.succAbove j ∉ SK := by
              rw [hr₀, Finset.mem_singleton]
              exact Fin.succAbove_ne r₀ j
            have hmf : mask2 (r₀.succAbove j) = false := by
              by_contra hmt
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hmt⟩)
            simp [w2, hmf]
          have hw2_perm : w2 ∘ consSuccAbovePerm r₀ =
              Fin.cons (uK r₀) (σA ∘ (fun j => π (u (r₀.succAbove j)))) := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · change w2 r₀ = uK r₀; simp [w2, hm_r0]
            · exact hw2_other j
          have hp := Φ.map_perm w2 (consSuccAbovePerm r₀)
          rw [hw2_perm,
              show Φ (Fin.cons (uK r₀) (σA ∘ (fun j => π (u (r₀.succAbove j))))) =
                ((τ.curryLeft v.1).curryLeft w.1) (Fin.cons (⟨uK r₀, huK r₀⟩ : Ktilde).1
                  (σA ∘ (fun j => π (u (r₀.succAbove j))))) from rfl,
              hcase_c v w ⟨uK r₀, huK r₀⟩] at hp
          have hw2_zero : Φ w2 = 0 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign (consSuccAbovePerm r₀)) with hs | hs <;>
              simpa [Units.smul_def, hs] using hp.symm
          exact hmask2_ne hw2_zero
        · have hSK0 : SK = ∅ := Finset.card_eq_zero.mp (by omega)
          have hw2_eq : w2 = σA ∘ (fun r => π (u r)) := by
            ext r
            have hmf : mask2 r = false := by
              by_contra hmt
              have hmem : r ∈ SK :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ r, Bool.eq_true_of_not_eq_false hmt⟩
              rw [hSK0] at hmem
              exact Finset.notMem_empty r hmem
            simp [w2, hmf]
          rw [hw2_eq] at hmask2_ne
          exact hmask2_ne (hcase_d _)
    have hy_top : y ∈ (⊤ : Submodule k (ExteriorAlgebra k V)) := trivial
    rw [← ExteriorAlgebra.ιMulti_span k] at hy_top
    refine Submodule.span_induction ?_ (by rw [mul_zero, map_zero])
      (fun a₁ a₂ _ _ ha₁ ha₂ => by rw [mul_add, map_add, ha₁, ha₂, add_zero])
      (fun c a₁ _ ha₁ => by rw [mul_smul_comm, map_smul, ha₁, smul_zero]) hy_top
    rintro _ ⟨⟨n, u⟩, rfl⟩
    by_cases hn : n = d + 2
    · subst hn
      exact htuple_zero u
    · have hmem : (ExteriorAlgebra.ι k v.1 * ExteriorAlgebra.ι k w.1) *
          ExteriorAlgebra.ιMulti k n u ∈ ⋀[k]^(2 + n) V :=
        SetLike.GradedMul.mul_mem (hpair_deg2 v.1 w.1) (ExteriorAlgebra.ιMulti_range k n ⟨_, rfl⟩)
      exact formEval_eq_zero_of_mem_exteriorPower_ne τ (by omega) hmem
  exact ⟨Y, hiso_Y, hY_dim⟩

end CarlssonTopLength
