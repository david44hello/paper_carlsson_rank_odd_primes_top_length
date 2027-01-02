-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.CubicSep.Connected
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace CarlssonTopLength

/-!
# Auxiliary Lemmas for Theorem 8.2 (`cub:count:main`)

1. Sharpness witness (`sharpNinePoints_witness_aux`).
2. Infinite-field subspace avoidance (`exists_not_mem_finset_subspaces`).
3. Duality between `HasNoCubicSeparator (ZMod 3) S` and an all-nonzero cubic relation over
   `K := AlgebraicClosure (ZMod 3)` (`exists_all_nonzero_cubic_relation`).
4. Base-change preservation of linear independence and `finrank` from `ZMod 3` to `K`.
5. Decomposition of a finite set into quadratic components whose `vecTensor2` spans form a
   direct sum (`quad_components_partition`).
-/

/-- The algebraically closed field `K = AlgebraicClosure (ZMod 3)` used in Theorem 8.2. -/
abbrev K3 : Type := AlgebraicClosure (ZMod 3)

/-- Coordinatewise scalar extension `(Fin d → ZMod 3) → (Fin d → K3)`. -/
noncomputable def emb3 {d : ℕ} (v : Fin d → ZMod 3) : Fin d → K3 :=
  fun i => algebraMap (ZMod 3) K3 (v i)

theorem emb3_injective {d : ℕ} : Function.Injective (emb3 (d := d)) := by
  intro u v h
  ext i
  exact (algebraMap (ZMod 3) K3).injective (congrFun h i)

theorem emb3_add {d : ℕ} (u v : Fin d → ZMod 3) : emb3 (u + v) = emb3 u + emb3 v := by
  ext i; simp [emb3]

theorem emb3_smul {d : ℕ} (c : ZMod 3) (v : Fin d → ZMod 3) :
    emb3 (c • v) = algebraMap (ZMod 3) K3 c • emb3 v := by
  ext i; simp [emb3]

theorem emb3_zero {d : ℕ} : emb3 (0 : Fin d → ZMod 3) = 0 := by
  ext i; simp [emb3]

theorem emb3_ne_zero {d : ℕ} {v : Fin d → ZMod 3} (hv : v ≠ 0) : emb3 v ≠ 0 :=
  fun h => hv (emb3_injective (by simpa [emb3_zero] using h))

/-! ## Section 1: Infinite-field avoidance and cubic duality -/

/-- Over an infinite field `K`, a finite collection of proper subspaces cannot cover `V`. -/
theorem exists_not_mem_finset_subspaces {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] {ι : Type*} (I : Finset ι)
    (H : ι → Submodule K V) (hproper : ∀ i ∈ I, H i ≠ ⊤) :
    ∃ x : V, ∀ i ∈ I, x ∉ H i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => hproper i (Finset.mem_insert_of_mem hi))
    by_cases hxa : x ∉ H a
    · refine ⟨x, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hxa
      · exact hx i his
    · push Not at hxa
      have hex_y : ∃ y : V, y ∉ H a := by
        by_contra hall
        push Not at hall
        apply hproper a (Finset.mem_insert_self a s)
        rw [eq_top_iff]
        intro v _; exact hall v
      obtain ⟨y, hy⟩ := hex_y
      have hbad_sub : ∀ i ∈ s, Set.Subsingleton { t : K | x + t • y ∈ H i } := by
        intro i hi t1 ht1 t2 ht2
        by_contra hne
        have hsub : (t1 - t2) • y ∈ H i := by
          have : (x + t1 • y) - (x + t2 • y) = (t1 - t2) • y := by rw [sub_smul]; abel
          rw [← this]; exact Submodule.sub_mem _ ht1 ht2
        have hyi : y ∈ H i := by
          have h1 := Submodule.smul_mem (H i) (t1 - t2)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h1
        have hxi : x ∈ H i := by
          have : x = (x + t1 • y) - t1 • y := by abel
          rw [this]; exact Submodule.sub_mem _ ht1 (Submodule.smul_mem _ t1 hyi)
        exact hx i hi hxi
      have hfin : (⋃ i ∈ s, { t : K | x + t • y ∈ H i }).Finite :=
        s.finite_toSet.biUnion fun i hi => (hbad_sub i hi).finite
      have hfin0 : (insert (0 : K) (⋃ i ∈ s, { t : K | x + t • y ∈ H i })).Finite :=
        hfin.insert 0
      obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin0).nonempty
      have ht_not : t ∉ insert (0 : K) (⋃ i ∈ s, { t : K | x + t • y ∈ H i }) := ht.2
      have ht0 : t ≠ 0 := fun h => ht_not (Set.mem_insert_iff.mpr (Or.inl h))
      refine ⟨x + t • y, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with hi_eq | his
      · subst hi_eq
        intro hmem
        have hty : t • y ∈ H i := by
          have : t • y = (x + t • y) - x := by abel
          rw [this]; exact Submodule.sub_mem _ hmem hxa
        have hya : y ∈ H i := by
          have h1 := Submodule.smul_mem (H i) t⁻¹ hty
          rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h1
        exact hy hya
      · intro hmem
        exact ht_not (Set.mem_insert_of_mem 0 (Set.mem_biUnion his hmem))

/-- If `x ∉ U` in a vector space over a field `F`, there is a linear functional `φ` vanishing
on `U` with `φ x ≠ 0`. -/
theorem exists_linearMap_vanishing_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (U : Submodule F V) {x : V} (hx : x ∉ U) :
    ∃ φ : V →ₗ[F] F, (∀ u ∈ U, φ u = 0) ∧ φ x ≠ 0 := by
  let qx : V ⧸ U := U.mkQ x
  have hqx_ne : qx ≠ 0 := by
    intro h0
    exact hx ((Submodule.Quotient.mk_eq_zero U).mp h0)
  let L : Submodule F (V ⧸ U) := Submodule.span F ({qx} : Set (V ⧸ U))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  let bL : Module.Basis (Fin 1) F L :=
    Module.Basis.mk
      (v := fun _ : Fin 1 => (⟨qx, Submodule.subset_span rfl⟩ : L))
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hg' : g 0 • (⟨qx, Submodule.subset_span rfl⟩ : L) = 0 := by simpa using hg
        have h0 : g 0 • qx = 0 := congrArg Subtype.val hg'
        have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hqx_ne
        fin_cases i; exact hg0)
      (by
        rintro ⟨y, hy⟩ _
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨c, rfl⟩
        have : (⟨c • qx, _⟩ : L) = c • ⟨qx, Submodule.subset_span rfl⟩ := rfl
        rw [this]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩))
  let eLC : (L × C) ≃ₗ[F] (V ⧸ U) := Submodule.prodEquivOfIsCompl L C hC
  let ψL : L →ₗ[F] F := bL.coord 0
  let ψ : (V ⧸ U) →ₗ[F] F := ψL.comp ((LinearMap.fst F L C).comp eLC.symm.toLinearMap)
  refine ⟨ψ.comp U.mkQ, ?_, ?_⟩
  · intro u hu
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hu, map_zero]
  · simp only [LinearMap.comp_apply, ψ, ψL]
    have hinv : eLC.symm qx = (⟨qx, Submodule.subset_span rfl⟩, 0) := by
      apply eLC.injective
      rw [eLC.apply_symm_apply]
      change qx = (⟨qx, Submodule.subset_span rfl⟩ : L).1 + (0 : C).1
      simp
    change bL.coord 0 (eLC.symm qx).1 ≠ 0
    rw [hinv]
    have hb0 : bL 0 = ⟨qx, Submodule.subset_span rfl⟩ := by simp [bL]
    change bL.coord 0 ⟨qx, Submodule.subset_span rfl⟩ ≠ 0
    rw [← hb0, bL.coord_apply, bL.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero

/-- Duality: if `S ⊆ 𝔽₃^d` has no isolating homogeneous cubic over `𝔽₃`, then there is an
all-nonzero cubic tensor relation `∑ v : S, c v • vecTensor3 (emb3 v.1) = 0` over `K3`. -/
theorem exists_all_nonzero_cubic_relation {d : ℕ} (S : Finset (Fin d → ZMod 3))
    (hnosep : HasNoCubicSeparator (ZMod 3) S) :
    ∃ c : S → K3, (∀ v : S, c v ≠ 0) ∧ ∑ v : S, c v • vecTensor3 (emb3 v.1) = 0 := by
  classical
  -- Step 1: For every v ∈ S, vecTensor3 v ∈ span (ZMod 3) (vecTensor3 '' (S.erase v))
  have hmem_span : ∀ v ∈ S,
      vecTensor3 v ∈ Submodule.span (ZMod 3) (vecTensor3 '' ((S.erase v : Finset _) : Set _)) := by
    intro v hv
    by_contra hnot
    obtain ⟨φ, hφ0, hφv⟩ := exists_linearMap_vanishing_ne_zero _ hnot
    -- Build the homogeneous cubic polynomial f corresponding to φ
    let f : MvPolynomial (Fin d) (ZMod 3) :=
      ∑ p : Fin d × Fin d × Fin d,
        MvPolynomial.C (φ (Pi.single p 1)) * (MvPolynomial.X p.1 * MvPolynomial.X p.2.1 * MvPolynomial.X p.2.2)
    have hhom : f.IsHomogeneous 3 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro p _
      have hC : (MvPolynomial.C (φ (Pi.single p 1)) : MvPolynomial (Fin d) (ZMod 3)).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C _ _
      have hX1 : (MvPolynomial.X p.1 : MvPolynomial (Fin d) (ZMod 3)).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X _ _
      have hX2 : (MvPolynomial.X p.2.1 : MvPolynomial (Fin d) (ZMod 3)).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X _ _
      have hX3 : (MvPolynomial.X p.2.2 : MvPolynomial (Fin d) (ZMod 3)).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X _ _
      simpa using hC.mul ((hX1.mul hX2).mul hX3)
    have heval : ∀ w : Fin d → ZMod 3, MvPolynomial.eval w f = φ (vecTensor3 w) := by
      intro w
      have hdec : vecTensor3 w = ∑ p : Fin d × Fin d × Fin d, vecTensor3 w p • Pi.single p (1 : ZMod 3) := by
        ext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single q]
        · simp
        · intro p _ hpq; simp [Pi.single_eq_of_ne hpq.symm]
        · intro h; exact absurd (Finset.mem_univ q) h
      conv_rhs => rw [hdec, map_sum]
      simp only [f, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul,
        vecTensor3]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    apply hnosep
    refine ⟨f, hhom, v, hv, ?_, ?_⟩
    · rw [heval]; exact hφv
    · intro w hw hwv
      rw [heval]
      exact hφ0 (vecTensor3 w) (Submodule.subset_span ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩, rfl⟩)
  -- Step 2: Relation space Rel ≤ (S → K3)
  let Rel : Submodule K3 (S → K3) :=
    { carrier := { c | ∑ v : S, c v • vecTensor3 (emb3 v.1) = 0 }
      add_mem' := fun {a b} ha hb => by
        change ∑ v : S, a v • vecTensor3 (emb3 v.1) = 0 at ha
        change ∑ v : S, b v • vecTensor3 (emb3 v.1) = 0 at hb
        change ∑ v : S, (a v + b v) • vecTensor3 (emb3 v.1) = 0
        simp only [add_smul, Finset.sum_add_distrib, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r {a} ha => by
        change ∑ v : S, a v • vecTensor3 (emb3 v.1) = 0 at ha
        change ∑ v : S, (r * a v) • vecTensor3 (emb3 v.1) = 0
        simp only [mul_smul, ← Finset.smul_sum, ha, smul_zero] }
  -- For each v0 : S, the coordinate hyperplane H v0 = { c ∈ Rel | c v0 = 0 } is proper in Rel
  let H : S → Submodule K3 Rel := fun v0 =>
    { carrier := { c | c.1 v0 = 0 }
      add_mem' := fun {a b} ha hb => by change a.1 v0 + b.1 v0 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {a} ha => by change r * a.1 v0 = 0; rw [ha, mul_zero] }
  have hproper : ∀ v0 ∈ (Finset.univ : Finset S), H v0 ≠ ⊤ := by
    intro v0 _ htop
    have hsp := hmem_span v0.1 v0.2
    rw [Finsupp.mem_span_image_iff_linearCombination] at hsp
    obtain ⟨l, hl_supp, hl_eq⟩ := hsp
    let r : S → ZMod 3 := fun w => if w = v0 then -1 else l w.1
    have hr_sum : ∑ w : S, r w • vecTensor3 w.1 = 0 := by
      have h1 : ∑ w : S, r w • vecTensor3 w.1 =
          (-1 : ZMod 3) • vecTensor3 v0.1 + ∑ w ∈ (Finset.univ : Finset S).erase v0, l w.1 • vecTensor3 w.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        congr 1
        · simp [r]
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hne : w ≠ v0 := (Finset.mem_erase.mp hw).1
          simp [r, hne]
      rw [h1]
      have h2 : ∑ w ∈ (Finset.univ : Finset S).erase v0, l w.1 • vecTensor3 w.1 = vecTensor3 v0.1 := by
        rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
        symm
        refine Finset.sum_bij_ne_zero (fun x hx _ => ⟨x, Finset.mem_of_mem_erase (hl_supp hx)⟩) ?_ ?_ ?_ ?_
        · intro x hx _
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro heq
          exact (Finset.mem_erase.mp (hl_supp hx)).1 (congrArg Subtype.val heq)
        · intro x1 _ _ x2 _ _ h; exact Subtype.mk.inj h
        · intro w hw hne
          have hlne : l w.1 ≠ 0 := fun h => hne (by simp [h])
          exact ⟨w.1, Finsupp.mem_support_iff.mpr hlne, hne, Subtype.ext rfl⟩
        · intro _ _ _; rfl
      rw [h2]; simp
    -- Lift r to Rel
    let rK : S → K3 := fun w => algebraMap (ZMod 3) K3 (r w)
    have hrK_mem : rK ∈ Rel := by
      change ∑ w : S, rK w • vecTensor3 (emb3 w.1) = 0
      ext p
      have hp := congrFun hr_sum p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3] at hp ⊢
      have hmap := congrArg (algebraMap (ZMod 3) K3) hp
      simpa [rK, emb3, map_sum, map_mul] using hmap
    have hmemH : (⟨rK, hrK_mem⟩ : Rel) ∈ H v0 := by rw [htop]; trivial
    have h0 : algebraMap (ZMod 3) K3 (-1 : ZMod 3) = 0 := by simp [H, rK, r] at hmemH
    have : (-1 : ZMod 3) = 0 := (algebraMap (ZMod 3) K3).injective (by simp [h0])
    exact absurd this (by decide)
  obtain ⟨⟨c, hcRel⟩, hc_not⟩ := exists_not_mem_finset_subspaces (Finset.univ : Finset S) H hproper
  exact ⟨c, fun v => hc_not v (Finset.mem_univ v), hcRel⟩

/-! ## Section 2: Base-change rank preservation (`ZMod 3` → `K3`) -/

/-- Extending scalars from `ZMod 3` to `K3` preserves linear independence of a finite family
of vectors in `Fin m → ZMod 3`. -/
theorem linearIndependent_emb_of_linearIndependent {m : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → (Fin m → ZMod 3)) (hli : LinearIndependent (ZMod 3) v) :
    LinearIndependent K3 (fun i j => algebraMap (ZMod 3) K3 (v i j)) := by
  classical
  -- Extend span(v) to a basis of Fin m → ZMod 3 by choosing a complement C
  let U : Submodule (ZMod 3) (Fin m → ZMod 3) := Submodule.span (ZMod 3) (Set.range v)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  let bC := Module.finBasis (ZMod 3) C
  let k := Module.finrank (ZMod 3) C
  -- Combine v and bC into a basis of Fin m → ZMod 3 indexed by ι ⊕ Fin k
  let combined : ι ⊕ Fin k → (Fin m → ZMod 3)
    | Sum.inl i => v i
    | Sum.inr j => (bC j).1
  have hcomb_li : LinearIndependent (ZMod 3) combined := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hmemU : ∑ i : ι, g (Sum.inl i) • v i ∈ U :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmemC : ∑ j : Fin k, g (Sum.inr j) • (bC j).1 ∈ C :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bC j).2
    have hU0 : ∑ i : ι, g (Sum.inl i) • v i = 0 := by
      have hneg : ∑ i : ι, g (Sum.inl i) • v i = -(∑ j : Fin k, g (Sum.inr j) • (bC j).1) :=
        eq_neg_of_add_eq_zero_left hg
      have hmemC' : ∑ i : ι, g (Sum.inl i) • v i ∈ C := by rw [hneg]; exact Submodule.neg_mem _ hmemC
      exact hC.disjoint.le_bot ⟨hmemU, hmemC'⟩
    have hC0 : ∑ j : Fin k, g (Sum.inr j) • bC j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
      simpa [combined, hU0] using hg
    intro x
    cases x with
    | inl i => exact Fintype.linearIndependent_iff.mp hli (fun i => g (Sum.inl i)) hU0 i
    | inr j => exact Fintype.linearIndependent_iff.mp bC.linearIndependent (fun j => g (Sum.inr j)) hC0 j
  have hcard_eq : Fintype.card (ι ⊕ Fin k) = m := by
    have h1 : Module.finrank (ZMod 3) U = Fintype.card ι := finrank_span_eq_card hli
    have h2 : Module.finrank (ZMod 3) U + Module.finrank (ZMod 3) C = m := by
      have := Submodule.finrank_add_eq_of_isCompl hC
      simpa [Module.finrank_fin_fun] using this
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : Fin m ≃ ι ⊕ Fin k := (Fintype.equivFinOfCardEq hcard_eq).symm
  let M : Matrix (Fin m) (Fin m) (ZMod 3) := Matrix.of fun r c => combined (e r) c
  have hdet_ne : M.det ≠ 0 := by
    have hli_e : LinearIndependent (ZMod 3) (fun r => combined (e r)) :=
      hcomb_li.comp e e.injective
    have hspan_e : Submodule.span (ZMod 3) (Set.range (fun r => combined (e r))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli_e, Fintype.card_fin, Module.finrank_fin_fun]
    have hunit := ((Pi.basisFun (ZMod 3) (Fin m)).is_basis_iff_det (v := fun r => combined (e r))).mp
      ⟨hli_e, hspan_e⟩
    rw [Pi.basisFun_det] at hunit
    exact hunit.ne_zero
  -- Map M to K3: determinant stays nonzero!
  let MK : Matrix (Fin m) (Fin m) K3 := M.map (algebraMap (ZMod 3) K3)
  have hdetK_ne : MK.det ≠ 0 := by
    have hmap : MK = (algebraMap (ZMod 3) K3).mapMatrix M := rfl
    rw [hmap, ← RingHom.map_det]
    intro h0
    exact hdet_ne ((algebraMap (ZMod 3) K3).injective (by simpa using h0))
  have hli_MK : LinearIndependent K3 (fun r j => algebraMap (ZMod 3) K3 (combined (e r) j)) := by
    have hunitK : IsUnit ((Pi.basisFun K3 (Fin m)).det (fun r j => algebraMap (ZMod 3) K3 (combined (e r) j))) := by
      rw [Pi.basisFun_det]
      exact isUnit_iff_ne_zero.mpr hdetK_ne
    exact ((Pi.basisFun K3 (Fin m)).is_basis_iff_det).mpr hunitK |>.1
  have hcomp := hli_MK.comp (fun i => e.symm (Sum.inl i)) (e.symm.injective.comp Sum.inl_injective)
  convert hcomp using 1
  ext i j
  simp [combined]

/-- Extending scalars from `ZMod 3` to `K3` preserves the finrank of the span of any finite
set of vectors in `Fin m → ZMod 3`. -/
theorem finrank_span_emb_eq {m : ℕ} (T : Finset (Fin m → ZMod 3)) :
    Module.finrank K3 (Submodule.span K3 ((fun (v : Fin m → ZMod 3) j => algebraMap (ZMod 3) K3 (v j)) '' (T : Set (Fin m → ZMod 3)))) =
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (T : Set (Fin m → ZMod 3))) := by
  classical
  set d0 := Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (T : Set (Fin m → ZMod 3)))
  -- Pick a subset B ⊆ T whose vectors form a basis of span (ZMod 3) T
  have hex_B : ∃ (B : Finset (Fin m → ZMod 3)), B ⊆ T ∧
      LinearIndependent (ZMod 3) (fun x : B => x.1) ∧
      Submodule.span (ZMod 3) (B : Set (Fin m → ZMod 3)) = Submodule.span (ZMod 3) (T : Set (Fin m → ZMod 3)) := by
    obtain ⟨Bset, hBT, hBspan, hBli⟩ := exists_linearIndependent (ZMod 3) (T : Set (Fin m → ZMod 3))
    have hBfin : Bset.Finite := T.finite_toSet.subset hBT
    refine ⟨hBfin.toFinset, ?_, ?_, ?_⟩
    · intro x hx; exact hBT (hBfin.mem_toFinset.mp hx)
    · exact hBli.comp (fun x : hBfin.toFinset => ⟨x.1, hBfin.mem_toFinset.mp x.2⟩)
        (fun a b h => Subtype.ext (Subtype.mk.inj h))
    · have hcoe : ((hBfin.toFinset : Finset (Fin m → ZMod 3)) : Set (Fin m → ZMod 3)) = Bset :=
        Set.Finite.coe_toFinset hBfin
      rw [hcoe]
      exact hBspan
  obtain ⟨B, hBT, hBli, hBspan⟩ := hex_B
  have hBcard : B.card = d0 := by
    have h1 := finrank_span_eq_card hBli
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hBspan, Fintype.card_coe] at h1
    exact h1.symm
  let f : (Fin m → ZMod 3) → (Fin m → K3) := fun v j => algebraMap (ZMod 3) K3 (v j)
  have hfB_li : LinearIndependent K3 (fun x : B => f x.1) :=
    linearIndependent_emb_of_linearIndependent (fun x : B => x.1) hBli
  have hfB_span : Submodule.span K3 (f '' (B : Set _)) = Submodule.span K3 (f '' (T : Set _)) := by
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hBT))
    · rw [Submodule.span_le]
      rintro _ ⟨v, hvT, rfl⟩
      have hvB : v ∈ Submodule.span (ZMod 3) (B : Set _) := hBspan ▸ Submodule.subset_span hvT
      rw [Finsupp.mem_span_iff_linearCombination] at hvB
      obtain ⟨l, hl⟩ := hvB
      rw [Finsupp.linearCombination_apply] at hl
      rw [Finsupp.sum_fintype l (fun i a => a • (i : Fin m → ZMod 3)) (fun _ => zero_smul _ _)] at hl
      have hfv : f v = ∑ x : B, algebraMap (ZMod 3) K3 (l x) • f x.1 := by
        ext j
        have hj := congrFun hl.symm j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        have hmap := congrArg (algebraMap (ZMod 3) K3) hj
        simpa [f, map_sum, map_mul] using hmap
      rw [hfv]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
  rw [← hfB_span]
  have hrange : f '' (B : Set _) = Set.range (fun x : B => f x.1) := by ext y; simp
  rw [hrange, finrank_span_eq_card hfB_li, Fintype.card_coe, hBcard]

/-- `r1 K3 (S.image emb3) = r1 (ZMod 3) S`. -/
theorem r1_emb3_eq {d : ℕ} [DecidableEq (Fin d → K3)] (S : Finset (Fin d → ZMod 3)) :
    r1 K3 (S.image emb3) = r1 (ZMod 3) S := by
  change Module.finrank K3 (Submodule.span K3 ((S.image emb3 : Finset _) : Set (Fin d → K3))) = _
  rw [Finset.coe_image]
  exact finrank_span_emb_eq S

/-- `r2 K3 (S.image emb3) = r2 (ZMod 3) S`. -/
theorem r2_emb3_eq {d : ℕ} [DecidableEq (Fin d → K3)] (S : Finset (Fin d → ZMod 3)) :
    r2 K3 (S.image emb3) = r2 (ZMod 3) S := by
  classical
  let e : Fin d × Fin d ≃ Fin (d * d) := finProdFinEquiv
  let gZ : (Fin d × Fin d → ZMod 3) ≃ₗ[ZMod 3] (Fin (d * d) → ZMod 3) :=
    LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) e.symm
  let gK : (Fin d × Fin d → K3) ≃ₗ[K3] (Fin (d * d) → K3) :=
    LinearEquiv.funCongrLeft K3 K3 e.symm
  let T : Finset (Fin (d * d) → ZMod 3) := S.image (fun v => gZ (vecTensor2 v))
  have h1 : r2 (ZMod 3) S = Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (T : Set (Fin (d * d) → ZMod 3))) := by
    have hmap : Submodule.map gZ.toLinearMap (Submodule.span (ZMod 3) (vecTensor2 '' (S : Set (Fin d → ZMod 3)))) =
        Submodule.span (ZMod 3) (T : Set (Fin (d * d) → ZMod 3)) := by
      rw [Submodule.map_span]
      congr 1
      ext y; simp [T]
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq gZ _).symm
  have h2 : r2 K3 (S.image emb3) =
      Module.finrank K3 (Submodule.span K3 ((fun (v : Fin (d * d) → ZMod 3) j => algebraMap (ZMod 3) K3 (v j)) '' (T : Set (Fin (d * d) → ZMod 3)))) := by
    have hmap : Submodule.map gK.toLinearMap (Submodule.span K3 (vecTensor2 '' ((S.image emb3 : Finset _) : Set (Fin d → K3)))) =
        Submodule.span K3 ((fun (v : Fin (d * d) → ZMod 3) j => algebraMap (ZMod 3) K3 (v j)) '' (T : Set (Fin (d * d) → ZMod 3))) := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, T]
      constructor
      · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
        refine ⟨gZ (vecTensor2 v), ⟨v, hv, rfl⟩, ?_⟩
        ext j; simp [gZ, gK, vecTensor2, emb3]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨vecTensor2 (emb3 v), ⟨emb3 v, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
        ext j; simp [gZ, gK, vecTensor2, emb3]
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq gK _).symm
  rw [h1, h2]
  exact finrank_span_emb_eq T

/-! ## Section 3: Quadratic component decomposition and direct sum -/

section QuadComponents

variable {K : Type*} [Field K] {d : ℕ} [DecidableEq (Fin d → K)]

theorem quadRel_symm (S : Finset (Fin d → K)) {u v : Fin d → K} (h : QuadRel K S u v) :
    QuadRel K S v u := by
  rcases h with ⟨hu, hv, T, hTS, huT, hvT, hmin⟩
  exact ⟨hv, hu, T, hTS, hvT, huT, hmin⟩

theorem reflTransGen_quadRel_symm (S : Finset (Fin d → K)) {u v : Fin d → K}
    (h : Relation.ReflTransGen (QuadRel K S) u v) :
    Relation.ReflTransGen (QuadRel K S) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .trans (.single (quadRel_symm S hbc)) ih

/-- The quadratic component of `u` inside `S`. -/
noncomputable def quadComp (K : Type*) [Field K] {d : ℕ} [DecidableEq (Fin d → K)]
    (S : Finset (Fin d → K)) (u : Fin d → K) : Finset (Fin d → K) := by
  classical
  exact S.filter (fun v => Relation.ReflTransGen (QuadRel K S) u v)

/-- The finite set of all quadratic components of `S`. -/
noncomputable def quadComps (K : Type*) [Field K] {d : ℕ} [DecidableEq (Fin d → K)]
    (S : Finset (Fin d → K)) : Finset (Finset (Fin d → K)) := by
  classical
  exact S.image (quadComp K S)

theorem mem_quadComp_self {S : Finset (Fin d → K)} {u : Fin d → K} (hu : u ∈ S) :
    u ∈ quadComp K S u := by
  classical
  exact Finset.mem_filter.mpr ⟨hu, .refl⟩

theorem quadComp_subset (S : Finset (Fin d → K)) (u : Fin d → K) :
    quadComp K S u ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem quadComp_eq_of_mem {S : Finset (Fin d → K)} {u v : Fin d → K}
    (hv : v ∈ quadComp K S u) : quadComp K S v = quadComp K S u := by
  classical
  have huv : Relation.ReflTransGen (QuadRel K S) u v := (Finset.mem_filter.mp hv).2
  ext w
  simp only [quadComp, Finset.mem_filter]
  constructor
  · rintro ⟨hwS, hvw⟩; exact ⟨hwS, huv.trans hvw⟩
  · rintro ⟨hwS, huw⟩; exact ⟨hwS, (reflTransGen_quadRel_symm S huv).trans huw⟩

theorem quadComp_disjoint_of_ne {S : Finset (Fin d → K)} {C1 C2 : Finset (Fin d → K)}
    (h1 : C1 ∈ quadComps K S) (h2 : C2 ∈ quadComps K S) (hne : C1 ≠ C2) :
    Disjoint C1 C2 := by
  classical
  rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨u2, _, rfl⟩
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have e1 := quadComp_eq_of_mem hw1
  have e2 := quadComp_eq_of_mem hw2
  exact hne (e1.symm.trans e2)

theorem quadComps_biUnion (S : Finset (Fin d → K)) :
    (quadComps K S).biUnion id = S := by
  classical
  ext v
  simp only [Finset.mem_biUnion, id_eq, quadComps, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨u, _, rfl⟩, hv⟩
    exact quadComp_subset S u hv
  · intro hvS
    exact ⟨quadComp K S v, ⟨v, hvS, rfl⟩, mem_quadComp_self hvS⟩

theorem quadComp_isQuadConnected {S : Finset (Fin d → K)} {C : Finset (Fin d → K)}
    (hC : C ∈ quadComps K S) : IsQuadConnected K C := by
  classical
  rcases Finset.mem_image.mp hC with ⟨u, huS, rfl⟩
  refine ⟨⟨u, mem_quadComp_self huS⟩, fun a ha b hb => ?_⟩
  have hua : Relation.ReflTransGen (QuadRel K S) u a := (Finset.mem_filter.mp ha).2
  have hub : Relation.ReflTransGen (QuadRel K S) u b := (Finset.mem_filter.mp hb).2
  have hab : Relation.ReflTransGen (QuadRel K S) a b := (reflTransGen_quadRel_symm S hua).trans hub
  -- Every edge along a path starting from a ∈ quadComp K S u stays inside quadComp K S u!
  have hstay : ∀ {x y : Fin d → K}, Relation.ReflTransGen (QuadRel K S) x y →
      x ∈ quadComp K S u → Relation.ReflTransGen (QuadRel K (quadComp K S u)) x y := by
    intro x y hxy hx
    induction hxy with
    | refl => exact .refl
    | @tail b' c' hxb' hb'c' ih =>
      have hb'_mem : b' ∈ quadComp K S u :=
        Finset.mem_filter.mpr ⟨hb'c'.1, (Finset.mem_filter.mp hx).2.trans hxb'⟩
      have hc'_mem : c' ∈ quadComp K S u :=
        Finset.mem_filter.mpr ⟨hb'c'.2.1, (Finset.mem_filter.mp hb'_mem).2.trans (.single hb'c')⟩
      have hb'S : b' ∈ S := hb'c'.1
      rcases hb'c' with ⟨_, _, T, hTS, hb'T, hc'T, hmin⟩
      have hTC : T ⊆ quadComp K S u := by
        intro w hwT
        have hwrel : QuadRel K S b' w := ⟨hb'S, hTS hwT, T, hTS, hb'T, hwT, hmin⟩
        exact Finset.mem_filter.mpr ⟨hTS hwT, (Finset.mem_filter.mp hb'_mem).2.trans (.single hwrel)⟩
      exact ih.trans (.single ⟨hb'_mem, hc'_mem, T, hTC, hb'T, hc'T, hmin⟩)
  exact hstay hab ha

/-- **Direct sum of quadratic components:** If `∑ C ∈ quadComps K S, q C = 0` with
`q C ∈ span K (vecTensor2 '' C)`, then `q C = 0` for every component `C`. -/
theorem quadComps_direct_sum (S : Finset (Fin d → K))
    (q : Finset (Fin d → K) → (Fin d × Fin d → K))
    (hq : ∀ C ∈ quadComps K S, q C ∈ Submodule.span K (vecTensor2 '' (C : Set (Fin d → K))))
    (hsum : ∑ C ∈ quadComps K S, q C = 0) :
    ∀ C ∈ quadComps K S, q C = 0 := by
  classical
  have hex_B : ∀ C ∈ quadComps K S, ∃ B : Finset (Fin d → K), B ⊆ C ∧
      LinearIndependent K (fun x : B => vecTensor2 x.1) ∧
      Submodule.span K (vecTensor2 '' (B : Set (Fin d → K))) =
        Submodule.span K (vecTensor2 '' (C : Set (Fin d → K))) := by
    intro C _
    -- Maximize B.card among subsets B ⊆ C with vecTensor2 linearly independent
    let Good (B : Finset (Fin d → K)) : Prop :=
      B ⊆ C ∧ LinearIndependent K (fun x : B => vecTensor2 x.1)
    have hex_ne : (C.powerset.filter Good).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        Finset.empty_subset _, linearIndependent_empty_type⟩⟩
    obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image (C.powerset.filter Good) Finset.card hex_ne
    obtain ⟨hBC, hBli⟩ := (Finset.mem_filter.mp hBmem).2
    refine ⟨B, hBC, hBli, le_antisymm (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hBC))) ?_⟩
    rw [Submodule.span_le]
    rintro _ ⟨v, hvC, rfl⟩
    by_contra hnot
    have hvnotB : v ∉ B := fun hvB => hnot (Submodule.subset_span ⟨v, hvB, rfl⟩)
    let B' := insert v B
    have hB'li : LinearIndependent K (fun x : B' => vecTensor2 x.1) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have ha_split := Finset.add_sum_erase (s := (Finset.univ : Finset B'))
        (f := fun x : B' => a x • vecTensor2 x.1) (a := ⟨v, Finset.mem_insert_self v B⟩) (Finset.mem_univ _)
      rw [ha] at ha_split
      have hav0 : a ⟨v, Finset.mem_insert_self v B⟩ = 0 := by
        by_contra hne
        have hv_in : vecTensor2 v ∈ Submodule.span K (vecTensor2 '' (B : Set _)) := by
          have heq : vecTensor2 v = (-(a ⟨v, Finset.mem_insert_self v B⟩)⁻¹) •
              ∑ x ∈ (Finset.univ : Finset B').erase ⟨v, Finset.mem_insert_self v B⟩, a x • vecTensor2 x.1 := by
            have h1 : a ⟨v, Finset.mem_insert_self v B⟩ • vecTensor2 v =
                -(∑ x ∈ (Finset.univ : Finset B').erase ⟨v, Finset.mem_insert_self v B⟩, a x • vecTensor2 x.1) :=
              eq_neg_of_add_eq_zero_left ha_split
            rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hne]
          rw [heq]
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro x hx
          have hxB : x.1 ∈ B := by
            rcases Finset.mem_insert.mp x.2 with h | h
            · exact absurd (Subtype.ext h) (Finset.mem_erase.mp hx).1
            · exact h
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, hxB, rfl⟩)
        exact hnot hv_in
      rw [hav0, zero_smul, zero_add] at ha_split
      have hB0 : ∀ y : B, a ⟨y.1, Finset.mem_insert_of_mem y.2⟩ = 0 := by
        apply Fintype.linearIndependent_iff.mp hBli
        rw [← ha_split]
        refine Finset.sum_bij (fun y _ => ⟨y.1, Finset.mem_insert_of_mem y.2⟩) ?_ ?_ ?_ ?_
        · intro y _
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; exact hvnotB (Subtype.mk.inj h ▸ y.2)
        · intro y1 _ y2 _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro x hx
          have hxB : x.1 ∈ B := by
            rcases Finset.mem_insert.mp x.2 with h | h
            · exact absurd (Subtype.ext h) (Finset.mem_erase.mp hx).1
            · exact h
          exact ⟨⟨x.1, hxB⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro _ _; rfl
      intro x
      rcases Finset.mem_insert.mp x.2 with h | h
      · have : x = ⟨v, Finset.mem_insert_self v B⟩ := Subtype.ext h
        rw [this]; exact hav0
      · exact hB0 ⟨x.1, h⟩
    have hB'good : B' ∈ C.powerset.filter Good :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvC hBC),
        Finset.insert_subset hvC hBC, hB'li⟩
    have hle := hBmax B' hB'good
    have hgt : B.card < B'.card := by simp [B', Finset.card_insert_of_notMem hvnotB]
    omega
  choose B hB_sub hB_li hB_span using hex_B
  -- Show the union U = biUnion of B_C over C ∈ quadComps K S is linearly independent!
  let U : Finset (Fin d → K) := (quadComps K S).attach.biUnion (fun C => B C.1 C.2)
  have hUS : U ⊆ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, _, hxB⟩
    rcases Finset.mem_image.mp C.2 with ⟨u, _, hCu⟩
    exact quadComp_subset S u (hCu ▸ hB_sub C.1 C.2 hxB)
  have hUli : LinearIndependent K (fun x : U => vecTensor2 x.1) := by
    by_contra hdep
    -- Choose a minimal linearly dependent subset T ⊆ U
    let Dep (T : Finset (Fin d → K)) : Prop :=
      T ⊆ U ∧ ¬ LinearIndependent K (fun x : T => vecTensor2 x.1)
    have hex_dep : (U.powerset.filter Dep).Nonempty :=
      ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), Finset.Subset.refl _, hdep⟩⟩
    obtain ⟨T, hTmem, hTmin_card⟩ := Finset.exists_min_image (U.powerset.filter Dep) Finset.card hex_dep
    obtain ⟨hTU, hTdep⟩ := (Finset.mem_filter.mp hTmem).2
    have hTmin : IsMinDepQuad K T := by
      refine ⟨hTdep, fun x hxT => ?_⟩
      by_contra hdep'
      have hmem' : T.erase x ∈ U.powerset.filter Dep :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x T).trans hTU),
          (Finset.erase_subset x T).trans hTU, hdep'⟩
      have hle := hTmin_card (T.erase x) hmem'
      have hlt := Finset.card_erase_lt_of_mem hxT
      omega
    have hTne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hTdep
      subst hempty
      exact linearIndependent_empty_type
    obtain ⟨t0, ht0T⟩ := hTne
    obtain ⟨C0, _, ht0B0⟩ := Finset.mem_biUnion.mp (hTU ht0T)
    -- Every t ∈ T is linked to t0 by QuadRel K S, so t ∈ C0, hence t ∈ B C0!
    have hT_sub_B0 : T ⊆ B C0.1 C0.2 := by
      intro t htT
      obtain ⟨Ct, _, htBt⟩ := Finset.mem_biUnion.mp (hTU htT)
      have ht0C0 : t0 ∈ C0.1 := hB_sub C0.1 C0.2 ht0B0
      have htCt : t ∈ Ct.1 := hB_sub Ct.1 Ct.2 htBt
      have hrel : QuadRel K S t0 t := ⟨hUS (hTU ht0T), hUS (hTU htT), T, hTU.trans hUS, ht0T, htT, hTmin⟩
      -- Show C0 = Ct
      rcases Finset.mem_image.mp C0.2 with ⟨u0, _, hC0u⟩
      have ht_in_C0 : t ∈ C0.1 := by
        rw [← hC0u] at ht0C0 ⊢
        exact Finset.mem_filter.mpr ⟨hUS (hTU htT), (Finset.mem_filter.mp ht0C0).2.trans (.single hrel)⟩
      have hCeq : Ct.1 = C0.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (quadComp_disjoint_of_ne Ct.2 C0.2 hne) htCt ht_in_C0
      have hsub_eq : Ct = C0 := Subtype.ext hCeq
      exact hsub_eq ▸ htBt
    -- Contradicts linear independence of B C0!
    apply hTdep
    exact (hB_li C0.1 C0.2).comp (fun x : T => ⟨x.1, hT_sub_B0 x.2⟩) (fun a b h => Subtype.ext (Subtype.mk.inj h))
  -- Now write each q C in the basis B C and use hUli!
  intro C0 hC0
  have hq_exp : ∀ C : quadComps K S, ∃ g : B C.1 C.2 → K,
      q C.1 = ∑ x : B C.1 C.2, g x • vecTensor2 x.1 := by
    intro C
    have hmem : q C.1 ∈ Submodule.span K (vecTensor2 '' ((B C.1 C.2 : Finset _) : Set _)) :=
      (hB_span C.1 C.2).symm ▸ hq C.1 C.2
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨l, hl_supp, hl_eq⟩ := hmem
    refine ⟨fun x => l x.1, ?_⟩
    rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    have hcoe_sum : ∑ x : B C.1 C.2, l x.1 • vecTensor2 x.1 = ∑ x ∈ B C.1 C.2, l x • vecTensor2 x :=
      Finset.sum_coe_sort (B C.1 C.2) (fun x => l x • vecTensor2 x)
    rw [hcoe_sum]
    apply Finset.sum_subset (fun x hx => hl_supp hx)
    intro x _ hxn
    have h0 : l x = 0 := Finsupp.notMem_support_iff.mp hxn
    simp [h0]
  choose g hg using hq_exp
  -- Combine all g C into a non-dependent function on Fin d → K
  let coefAll : (Fin d → K) → K := fun x =>
    ∑ C : quadComps K S, if h : x ∈ B C.1 C.2 then g C ⟨x, h⟩ else 0
  let coef : U → K := fun x => coefAll x.1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (quadComps K S)) : Set (quadComps K S))
      (fun C : quadComps K S => B C.1 C.2) := by
    intro C1 _ C2 _ hne
    have hne' : C1.1 ≠ C2.1 := fun h => hne (Subtype.ext h)
    exact (quadComp_disjoint_of_ne C1.2 C2.2 hne').mono (hB_sub C1.1 C1.2) (hB_sub C2.1 C2.2)
  have hcoef_at : ∀ (C : quadComps K S) (x : B C.1 C.2),
      coefAll x.1 = g C x := by
    intro C x
    dsimp only [coefAll]
    rw [Finset.sum_eq_single C]
    · simp [x.2]
    · intro C' _ hne
      have hnot : x.1 ∉ B C'.1 C'.2 :=
        Finset.disjoint_left.mp (hdisj (Finset.mem_univ C) (Finset.mem_univ C') hne.symm) x.2
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ C) h
  have hUsum : ∑ x : U, coef x • vecTensor2 x.1 = 0 := by
    rw [← hsum, ← Finset.sum_coe_sort (quadComps K S)]
    simp_rw [hg]
    have hU_eq : U = (Finset.univ : Finset (quadComps K S)).biUnion (fun C => B C.1 C.2) := by
      ext x; simp [U]
    have hlhs : ∑ x : U, coef x • vecTensor2 x.1 = ∑ x ∈ U, coefAll x • vecTensor2 x :=
      Finset.sum_coe_sort U (fun x => coefAll x • vecTensor2 x)
    rw [hlhs, hU_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [← Finset.sum_coe_sort (B C.1 C.2) (fun x => coefAll x • vecTensor2 x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcoef_at C x]
  have hcoef0 := Fintype.linearIndependent_iff.mp hUli coef hUsum
  rw [hg ⟨C0, hC0⟩]
  apply Finset.sum_eq_zero
  intro x _
  have hxU : x.1 ∈ U := Finset.mem_biUnion.mpr ⟨⟨C0, hC0⟩, Finset.mem_univ _, x.2⟩
  have hgx0 : g ⟨C0, hC0⟩ x = 0 := (hcoef_at ⟨C0, hC0⟩ x).symm.trans (hcoef0 ⟨x.1, hxU⟩)
  rw [hgx0, zero_smul]

end QuadComponents

end CarlssonTopLength
