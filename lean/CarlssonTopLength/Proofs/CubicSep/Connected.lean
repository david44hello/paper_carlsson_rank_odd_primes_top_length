-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace CarlssonTopLength

/-!
# Lemma 8.1 (`cub:count:connected`): Quadratic rank lower bound for a connected component

If `S` is a nonempty finite set of nonzero vectors in `K^d` forming a single quadratic
component, then `r₂(S) ≥ 2 * r₁(S) - 1`.
-/

section ConnectedAux

variable {K : Type*} [Field K] {d : ℕ}

/-- View a quadratic tensor `q : Fin d × Fin d → K` as the linear endomorphism of `Fin d → K`
given by `(toLin q w) i = ∑ j, q (i, j) * w j`. -/
def quadToLin (q : Fin d × Fin d → K) : (Fin d → K) →ₗ[K] (Fin d → K) where
  toFun w i := ∑ j : Fin d, q (i, j) * w j
  map_add' u v := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]

theorem quadToLin_add (q₁ q₂ : Fin d × Fin d → K) :
    quadToLin (q₁ + q₂) = quadToLin q₁ + quadToLin q₂ := by
  ext w i
  simp [quadToLin, add_mul, Finset.sum_add_distrib]

theorem quadToLin_smul (c : K) (q : Fin d × Fin d → K) :
    quadToLin (c • q) = c • quadToLin q := by
  ext w i
  simp [quadToLin, Finset.mul_sum, mul_assoc]

theorem quadToLin_sum {ι : Type*} (s : Finset ι) (f : ι → Fin d × Fin d → K) :
    quadToLin (∑ x ∈ s, f x) = ∑ x ∈ s, quadToLin (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext w i
    simp [quadToLin]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, quadToLin_add, ih, Finset.sum_insert ha]

theorem quadToLin_vecTensor2 (v w : Fin d → K) :
    quadToLin (vecTensor2 v) w = (∑ j : Fin d, v j * w j) • v := by
  ext i
  simp only [quadToLin, vecTensor2, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem range_quadToLin_vecTensor2_le (v : Fin d → K) :
    LinearMap.range (quadToLin (vecTensor2 v)) ≤ Submodule.span K ({v} : Set (Fin d → K)) := by
  rintro _ ⟨w, rfl⟩
  rw [quadToLin_vecTensor2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem mem_range_quadToLin_vecTensor2 {v : Fin d → K} (hv : v ≠ 0) :
    v ∈ LinearMap.range (quadToLin (vecTensor2 v)) := by
  classical
  have hex : ∃ j : Fin d, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨Pi.single j (v j)⁻¹, ?_⟩
  rw [quadToLin_vecTensor2]
  have hsum : ∑ i : Fin d, v i * Pi.single (M := fun _ => K) j (v j)⁻¹ i = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [mul_inv_cancel₀ hj]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum, one_smul]

theorem vecTensor2_ne_zero {v : Fin d → K} (hv : v ≠ 0) : vecTensor2 v ≠ 0 := by
  have hex : ∃ i : Fin d, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  intro h
  have h0 := congrFun h (i, i)
  simp [vecTensor2] at h0
  exact hi h0

theorem quadToLin_ne_zero {q : Fin d × Fin d → K} (hq : q ≠ 0) : quadToLin q ≠ 0 := by
  classical
  have hex : ∃ p : Fin d × Fin d, q p ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (funext h)
  obtain ⟨⟨i, j⟩, hij⟩ := hex
  intro h0
  have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
  simp only [quadToLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single j] at h1
  · simp at h1; exact hij h1
  · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem range_quadToLin_le_span {S : Set (Fin d → K)} {q : Fin d × Fin d → K}
    (hq : q ∈ Submodule.span K (vecTensor2 '' S)) :
    LinearMap.range (quadToLin q) ≤ Submodule.span K S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨v, hv, rfl⟩
    exact (range_quadToLin_vecTensor2_le v).trans (Submodule.span_mono (Set.singleton_subset_iff.mpr hv))
  · rintro _ ⟨w, rfl⟩
    have : quadToLin (0 : Fin d × Fin d → K) w = 0 := by ext i; simp [quadToLin]
    rw [this]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rintro _ ⟨w, rfl⟩
    rw [quadToLin_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (ha ⟨w, rfl⟩) (hb ⟨w, rfl⟩)
  · intro c a _ ha
    rintro _ ⟨w, rfl⟩
    rw [quadToLin_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ c (ha ⟨w, rfl⟩)

/-- Rank lower bound for `M = ∑ x : P, c x • vecTensor2 x.1` with all `c x ≠ 0`:
`2 * dim(span P) ≤ P.card + dim(range (quadToLin M))`. -/
theorem two_mul_finrank_span_le_card_add_finrank_quadToLin [DecidableEq (Fin d → K)]
    (P : Finset (Fin d → K)) (c : P → K) (hc : ∀ x : P, c x ≠ 0) :
    2 * Module.finrank K (Submodule.span K (P : Set (Fin d → K))) ≤
      P.card + Module.finrank K (LinearMap.range (quadToLin (∑ x : P, c x • vecTensor2 x.1))) := by
  let Mmat : Matrix P (Fin d) K := Matrix.of fun x j => x.1 j
  let L2 : (Fin d → K) →ₗ[K] (P → K) := Mmat.mulVecLin
  let L1 : (P → K) →ₗ[K] (Fin d → K) := Mmat.transpose.mulVecLin
  let D : (P → K) ≃ₗ[K] (P → K) :=
    { toFun := fun u x => c x * u x
      map_add' := fun u v => by ext x; simp [mul_add]
      map_smul' := fun r u => by ext x; simp [mul_left_comm]
      invFun := fun u x => (c x)⁻¹ * u x
      left_inv := fun u => by ext x; simp [← mul_assoc, inv_mul_cancel₀ (hc x)]
      right_inv := fun u => by ext x; simp [← mul_assoc, mul_inv_cancel₀ (hc x)] }
  have hcomp : quadToLin (∑ x : P, c x • vecTensor2 x.1) = L1.comp (D.toLinearMap.comp L2) := by
    apply LinearMap.ext
    intro w
    ext i
    simp only [quadToLin, vecTensor2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      L1, L2, D, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Mmat, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrange_L1 : LinearMap.range L1 = Submodule.span K (P : Set (Fin d → K)) := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      have hv : L1 u = ∑ x : P, u x • x.1 := by
        ext i
        simp only [L1, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Mmat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hv]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span x.2)
    · intro hv
      refine Submodule.span_induction ?_ ⟨0, map_zero L1⟩
        (fun a b _ _ ⟨u1, h1⟩ ⟨u2, h2⟩ => ⟨u1 + u2, by rw [map_add, h1, h2]⟩)
        (fun r a _ ⟨u, hu⟩ => ⟨r • u, by rw [map_smul, hu]⟩) hv
      intro x hx
      refine ⟨Pi.single ⟨x, hx⟩ 1, ?_⟩
      ext i
      simp only [L1, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Mmat]
      rw [Finset.sum_eq_single (⟨x, hx⟩ : P)]
      · simp
      · intro y _ hy; simp [Pi.single_eq_of_ne hy]
      · intro h; exact absurd (Finset.mem_univ _) h
  set e := Module.finrank K (Submodule.span K (P : Set (Fin d → K)))
  have hL1_rank : Module.finrank K (LinearMap.range L1) = e := by rw [hrange_L1]
  have hL2_rank : Module.finrank K (LinearMap.range L2) = e := by
    have htr := Matrix.rank_transpose Mmat
    have h1 : Mmat.rank = Module.finrank K (LinearMap.range L2) :=
      Matrix.rank_eq_finrank_range_toLin Mmat (Pi.basisFun K P) (Pi.basisFun K (Fin d))
    have h2 : Mmat.transpose.rank = Module.finrank K (LinearMap.range L1) :=
      Matrix.rank_eq_finrank_range_toLin Mmat.transpose (Pi.basisFun K (Fin d)) (Pi.basisFun K P)
    rw [← h1, ← htr, h2, hL1_rank]
  let f : (P → K) →ₗ[K] (Fin d → K) := L1.comp D.toLinearMap
  have hrange_f : LinearMap.range f = LinearMap.range L1 := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hker_f : Module.finrank K (LinearMap.ker f) + e = P.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange_f, hL1_rank, Module.finrank_pi, Fintype.card_coe] at hrn
    omega
  let R : Submodule K (P → K) := LinearMap.range L2
  let fR : R →ₗ[K] (Fin d → K) := f.domRestrict R
  have hrange_fR : LinearMap.range fR = LinearMap.range (quadToLin (∑ x : P, c x • vecTensor2 x.1)) := by
    rw [hcomp]
    ext v
    constructor
    · rintro ⟨⟨u, ⟨w, rfl⟩⟩, rfl⟩
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨L2 w, ⟨w, rfl⟩⟩, rfl⟩
  have hker_fR_le : Module.finrank K (LinearMap.ker fR) ≤ Module.finrank K (LinearMap.ker f) := by
    let emb : LinearMap.ker fR →ₗ[K] LinearMap.ker f :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := fun a b h => by
      apply Subtype.ext; apply Subtype.ext
      exact Subtype.mk.inj h
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrnR := LinearMap.finrank_range_add_finrank_ker fR
  rw [hrange_fR] at hrnR
  have hRdim : Module.finrank K R = e := hL2_rank
  omega

/-- Helper: walking along `ReflTransGen R` from a set `C` to an element outside `C`
crosses a single edge from `C` to `¬ C`. -/
theorem exists_edge_crossing {α : Type*} {R : α → α → Prop} {P : α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y, P x ∧ ¬ P y ∧ R x y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b' c' hab hbc ih =>
    by_cases hmid : P b'
    · exact ⟨b', c', hmid, hb, hbc⟩
    · exact ih hmid

end ConnectedAux

/-- **Lemma 8.1 (`cub:count:connected`).** For any field `K` and any nonempty finite set `S`
of nonzero vectors in `K^d` with one quadratic component, `2 * r₁(S) - 1 ≤ r₂(S)`. -/
theorem cubic_count_connected {K : Type*} [Field K] {d : ℕ} [DecidableEq (Fin d → K)]
    (S : Finset (Fin d → K))
    (hne0 : ∀ v ∈ S, v ≠ 0)
    (hconn : IsQuadConnected K S) :
    2 * r1 K S - 1 ≤ r2 K S := by
  classical
  -- Prove by strong induction on (S \ C).card that for every closed nonempty C ⊆ S
  -- satisfying 2 * r1 K C ≤ r2 K C + 1, we have 2 * r1 K S ≤ r2 K S + 1.
  have hmain : ∀ m : ℕ, ∀ C : Finset (Fin d → K),
      C ⊆ S → C.Nonempty → (S \ C).card = m →
      (∀ v ∈ S, vecTensor2 v ∈ Submodule.span K (vecTensor2 '' (C : Set (Fin d → K))) → v ∈ C) →
      2 * r1 K C ≤ r2 K C + 1 →
      2 * r1 K S ≤ r2 K S + 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro C hCS hCne hm hclosed hinv
      by_cases hCS_eq : C = S
      · subst hCS_eq; exact hinv
      · set Q : Submodule K (Fin d × Fin d → K) :=
          Submodule.span K (vecTensor2 '' (C : Set (Fin d → K)))
        set W : Submodule K (Fin d → K) := Submodule.span K (C : Set (Fin d → K))
        -- Find an element w ∈ S \ C and cross from C to S \ C along QuadRel K S
        have hdiff_ne : (S \ C).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hCS_eq (Finset.Subset.antisymm hCS hempty)
        obtain ⟨u0, hu0C⟩ := hCne
        obtain ⟨w0, hw0⟩ := hdiff_ne
        have hw0S : w0 ∈ S := (Finset.mem_sdiff.mp hw0).1
        have hw0nC : w0 ∉ C := (Finset.mem_sdiff.mp hw0).2
        obtain ⟨u, v, huC, hvnC, hrel⟩ :=
          exists_edge_crossing (P := fun x => x ∈ C) (hconn.2 u0 (hCS hu0C) w0 hw0S) hu0C hw0nC
        obtain ⟨_, hvS, T, hTS, huT, hvT, hTdep, hTmin⟩ := hrel
        -- Extract a nonzero combination of outside columns in U = T \ C lying in Q
        have hex_outside : ∃ P : Finset (Fin d → K), P ⊆ S \ C ∧ P.Nonempty ∧
            ∃ c : P → K, (∀ x : P, c x ≠ 0) ∧
              (∑ x : P, c x • vecTensor2 x.1) ∈ Q ∧
              (∑ x : P, c x • vecTensor2 x.1) ≠ 0 := by
          -- From ¬ LinearIndependent K (fun x : T => vecTensor2 x.1) get a nontrivial relation
          rw [Fintype.linearIndependent_iff] at hTdep
          push Not at hTdep
          obtain ⟨a, ha_sum, x0, hx0_ne⟩ := hTdep
          -- By minimality of T, EVERY a x is nonzero!
          have ha_all_ne : ∀ x : T, a x ≠ 0 := by
            intro x hax
            have hli_er := hTmin x.1 x.2
            rw [Fintype.linearIndependent_iff] at hli_er
            have hsum_er : ∑ y : T.erase x.1, a ⟨y.1, Finset.mem_of_mem_erase y.2⟩ • vecTensor2 y.1 = 0 := by
              rw [← ha_sum]
              have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset T))
                (f := fun y : T => a y • vecTensor2 y.1) (a := x) (Finset.mem_univ x)
              rw [hax, zero_smul, zero_add] at hsplit
              rw [← hsplit]
              refine Finset.sum_bij (fun y _ => ⟨y.1, Finset.mem_of_mem_erase y.2⟩) ?_ ?_ ?_ ?_
              · intro y _
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                intro h
                exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)
              · intro y1 _ y2 _ h
                exact Subtype.ext (Subtype.mk.inj h)
              · intro y hy
                have hne : y.1 ≠ x.1 := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
                exact ⟨⟨y.1, Finset.mem_erase.mpr ⟨hne, y.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
              · intro y _; rfl
            have hzero := hli_er (fun y => a ⟨y.1, Finset.mem_of_mem_erase y.2⟩) hsum_er
            have hx0_ne_x : x0.1 ≠ x.1 := fun h => hx0_ne (by convert hax using 1; exact congrArg a (Subtype.ext h))
            exact hx0_ne (hzero ⟨x0.1, Finset.mem_erase.mpr ⟨hx0_ne_x, x0.2⟩⟩)
          let U : Finset (Fin d → K) := T \ C
          have hUS : U ⊆ S \ C := Finset.sdiff_subset_sdiff hTS (Finset.Subset.refl C)
          have hUne : U.Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvT, hvnC⟩⟩
          let cU : U → K := fun x => a ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
          have hcU_ne : ∀ x : U, cU x ≠ 0 := fun x => ha_all_ne _
          -- Split ∑_{y : T} a y • vecTensor2 y.1 into U = T \ C and T ∩ C
          have hmemQ : (∑ x : U, cU x • vecTensor2 x.1) ∈ Q := by
            have hsum_eq : ∑ x : U, cU x • vecTensor2 x.1 =
                -(∑ x ∈ T ∩ C, (if h : x ∈ T then a ⟨x, h⟩ else 0) • vecTensor2 x) := by
              have hTsum : ∑ x ∈ T, (if h : x ∈ T then a ⟨x, h⟩ else 0) • vecTensor2 x = 0 := by
                rw [← ha_sum]
                rw [← Finset.sum_coe_sort T]
                refine Finset.sum_congr rfl fun y _ => ?_
                simp [y.2]
              have hpart : ∑ x ∈ T, (if h : x ∈ T then a ⟨x, h⟩ else 0) • vecTensor2 x =
                  (∑ x ∈ T \ C, (if h : x ∈ T then a ⟨x, h⟩ else 0) • vecTensor2 x) +
                  (∑ x ∈ T ∩ C, (if h : x ∈ T then a ⟨x, h⟩ else 0) • vecTensor2 x) := by
                rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T C)]
                congr 1
                ext x
                simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
                tauto
              rw [hpart] at hTsum
              have hUeq : ∑ x : U, cU x • vecTensor2 x.1 =
                  ∑ x ∈ T \ C, (if h : x ∈ T then a ⟨x, h⟩ else 0) • vecTensor2 x := by
                rw [← Finset.sum_coe_sort (T \ C)]
                refine Finset.sum_congr rfl fun x _ => ?_
                simp [cU, (Finset.mem_sdiff.mp x.2).1]
              rw [hUeq]
              exact eq_neg_of_add_eq_zero_left hTsum
            rw [hsum_eq]
            apply Submodule.neg_mem
            apply Submodule.sum_mem
            intro x hx
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, (Finset.mem_inter.mp hx).2, rfl⟩)
          have hne0_sum : (∑ x : U, cU x • vecTensor2 x.1) ≠ 0 := by
            intro hzero
            have hli_u := hTmin u huT
            rw [Fintype.linearIndependent_iff] at hli_u
            let g : (T.erase u) → K := fun y =>
              if h : y.1 ∈ U then cU ⟨y.1, h⟩ else 0
            have hg_sum : ∑ y : T.erase u, g y • vecTensor2 y.1 = 0 := by
              rw [← hzero]
              symm
              refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.1, Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_sdiff.mp x.2).2 (h ▸ huC), (Finset.mem_sdiff.mp x.2).1⟩⟩)
                ?_ ?_ ?_ ?_
              · intro x _ _; exact Finset.mem_univ _
              · intro x1 _ _ x2 _ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro y _ hy
                have hyU : y.1 ∈ U := by
                  by_contra hnU
                  exact hy (by simp [g, hnU])
                exact ⟨⟨y.1, hyU⟩, Finset.mem_univ _, by simpa [g, hyU] using hy, Subtype.ext rfl⟩
              · intro x _ _; simp [g, x.2]
            have hg0 := hli_u g hg_sum
            have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨hvT, hvnC⟩
            have hvu : v ≠ u := fun h => hvnC (h ▸ huC)
            have hv0 := hg0 ⟨v, Finset.mem_erase.mpr ⟨hvu, hvT⟩⟩
            simp only [g, hvU, dite_eq_left] at hv0
            exact hcU_ne ⟨v, hvU⟩ hv0
          exact ⟨U, hUS, hUne, cU, hcU_ne, hmemQ, hne0_sum⟩
        -- Choose P ⊆ S \ C of MINIMAL cardinality k = P.card
        let GoodCard (k : ℕ) : Prop :=
          ∃ P : Finset (Fin d → K), P.card = k ∧ P ⊆ S \ C ∧ P.Nonempty ∧
            ∃ c : P → K, (∀ x : P, c x ≠ 0) ∧
              (∑ x : P, c x • vecTensor2 x.1) ∈ Q ∧
              (∑ x : P, c x • vecTensor2 x.1) ≠ 0
        have hex_k : ∃ k, GoodCard k := by
          obtain ⟨P, h1, h2, h3⟩ := hex_outside
          exact ⟨P.card, P, rfl, h1, h2, h3⟩
        let k := Nat.find hex_k
        obtain ⟨P, hPk, hPSdiff, hPne, c, hc_ne, hM_memQ, hM_ne0⟩ := Nat.find_spec hex_k
        have hk_min : ∀ k', k' < k → ¬ GoodCard k' := fun k' hlt => Nat.find_min hex_k hlt
        set M : Fin d × Fin d → K := ∑ x : P, c x • vecTensor2 x.1
        -- Claim 1: Any proper subset of P is linearly independent modulo Q
        obtain ⟨x0, hx0P⟩ := hPne
        have hli_modQ : LinearIndependent K (fun x : P.erase x0 => Q.mkQ (vecTensor2 x.1)) := by
          rw [Fintype.linearIndependent_iff]
          intro b hb
          -- Let P' = {x ∈ P.erase x0 | b x ≠ 0}
          let P' : Finset (Fin d → K) := (P.erase x0).filter (fun x => ∃ h : x ∈ P.erase x0, b ⟨x, h⟩ ≠ 0)
          by_contra hnot0
          push Not at hnot0
          obtain ⟨y0, hy0_ne⟩ := hnot0
          have hP'ne : P'.Nonempty := ⟨y0.1, Finset.mem_filter.mpr ⟨y0.2, y0.2, hy0_ne⟩⟩
          have hP'sub : P' ⊆ P.erase x0 := Finset.filter_subset _ _
          have hP'lt : P'.card < k := by
            change P'.card < Nat.find hex_k
            rw [← hPk]
            exact (Finset.card_le_card hP'sub).trans_lt (Finset.card_erase_lt_of_mem hx0P)
          have hP'S : P' ⊆ S \ C := hP'sub.trans ((Finset.erase_subset x0 P).trans hPSdiff)
          let b' : P' → K := fun x => b ⟨x.1, hP'sub x.2⟩
          have hb'_ne : ∀ x : P', b' x ≠ 0 := fun x => by
            obtain ⟨_, h, hne⟩ := Finset.mem_filter.mp x.2
            exact hne
          have hsum_P'_memQ : (∑ x : P', b' x • vecTensor2 x.1) ∈ Q := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change Q.mkQ (∑ x : P', b' x • vecTensor2 x.1) = 0
            rw [map_sum]
            have hsum_eq : ∑ x : P', Q.mkQ (b' x • vecTensor2 x.1) =
                ∑ y : P.erase x0, b y • Q.mkQ (vecTensor2 y.1) := by
              symm
              refine Finset.sum_bij_ne_zero (fun y _ hy => ⟨y.1, Finset.mem_filter.mpr ⟨y.2, y.2, fun h => hy (by simp [h])⟩⟩)
                ?_ ?_ ?_ ?_
              · intro y _ _; exact Finset.mem_univ _
              · intro y1 _ _ y2 _ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro x _ hx
                exact ⟨⟨x.1, hP'sub x.2⟩, Finset.mem_univ _, by simpa [b', map_smul] using hx, Subtype.ext rfl⟩
              · intro y _ _; simp [b', map_smul]
            rw [hsum_eq, hb]
          by_cases hsum0 : (∑ x : P', b' x • vecTensor2 x.1) = 0
          · -- Eliminate one element y1 ∈ P' from M to get a shorter nonzero representation of M ∈ Q!
            obtain ⟨y1, hy1P'⟩ := hP'ne
            have hy1P : y1 ∈ P := Finset.mem_of_mem_erase (hP'sub hy1P')
            let coeff : K := c ⟨y1, hy1P⟩ * (b' ⟨y1, hy1P'⟩)⁻¹
            let d_fn : (P.erase y1) → K := fun x =>
              c ⟨x.1, Finset.mem_of_mem_erase x.2⟩ -
                if h : x.1 ∈ P' then coeff * b' ⟨x.1, h⟩ else 0
            let P2 : Finset (Fin d → K) := (P.erase y1).filter (fun x => ∃ h : x ∈ P.erase y1, d_fn ⟨x, h⟩ ≠ 0)
            have hM_eq : M = ∑ x : P.erase y1, d_fn x • vecTensor2 x.1 := by
              have hsub0 : M - coeff • (∑ x : P', b' x • vecTensor2 x.1) = M := by
                rw [hsum0, smul_zero, sub_zero]
              rw [← hsub0]
              have hP'eq : coeff • (∑ x : P', b' x • vecTensor2 x.1) =
                  ∑ x : P, (if h : x.1 ∈ P' then coeff * b' ⟨x.1, h⟩ else 0) • vecTensor2 x.1 := by
                rw [Finset.smul_sum]
                refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.1, Finset.mem_of_mem_erase (hP'sub x.2)⟩)
                  ?_ ?_ ?_ ?_
                · intro _ _ _; exact Finset.mem_univ _
                · intro x1 _ _ x2 _ _ h; exact Subtype.ext (Subtype.mk.inj h)
                · intro y _ hy
                  have hyP' : y.1 ∈ P' := by by_contra hn; exact hy (by simp [hn])
                  exact ⟨⟨y.1, hyP'⟩, Finset.mem_univ _, by
                    intro h0; exact hy (by simpa [hyP', smul_smul] using h0), Subtype.ext rfl⟩
                · intro x _ _; simp [x.2, smul_smul]
              change (∑ x : P, c x • vecTensor2 x.1) - coeff • (∑ x : P', b' x • vecTensor2 x.1) = _
              rw [hP'eq, ← Finset.sum_sub_distrib]
              have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset P))
                (f := fun x : P => c x • vecTensor2 x.1 - (if h : x.1 ∈ P' then coeff * b' ⟨x.1, h⟩ else 0) • vecTensor2 x.1)
                (a := ⟨y1, hy1P⟩) (Finset.mem_univ _)
              have hy1_cancel : c ⟨y1, hy1P⟩ • vecTensor2 y1 -
                  (if h : y1 ∈ P' then coeff * b' ⟨y1, h⟩ else 0) • vecTensor2 y1 = 0 := by
                simp only [hy1P', dite_eq_left, coeff, mul_assoc, inv_mul_cancel₀ (hb'_ne ⟨y1, hy1P'⟩), mul_one, sub_self]
              rw [hy1_cancel, zero_add] at hsplit
              rw [← hsplit]
              symm
              refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_of_mem_erase x.2⟩) ?_ ?_ ?_ ?_
              · intro x _
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                intro h; exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)
              · intro x1 _ x2 _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro y hy
                have hne : y.1 ≠ y1 := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
                exact ⟨⟨y.1, Finset.mem_erase.mpr ⟨hne, y.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
              · intro x _; simp only [d_fn, sub_smul]
            have hP2_sub : P2 ⊆ P.erase y1 := Finset.filter_subset _ _
            have hP2_sum : M = ∑ x : P2, d_fn ⟨x.1, hP2_sub x.2⟩ • vecTensor2 x.1 := by
              rw [hM_eq]
              refine Finset.sum_bij_ne_zero (fun x _ hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, fun h => hx (by simp [h])⟩⟩)
                ?_ ?_ ?_ ?_
              · intro _ _ _; exact Finset.mem_univ _
              · intro x1 _ _ x2 _ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro y _ hy
                exact ⟨⟨y.1, hP2_sub y.2⟩, Finset.mem_univ _, hy, Subtype.ext rfl⟩
              · intro x _ _; rfl
            have hP2_ne : P2.Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have hM0 : M = 0 := by
                rw [hP2_sum]
                apply Finset.sum_eq_zero
                intro x _
                exact False.elim (Finset.notMem_empty x.1 (hempty ▸ x.2))
              exact hM_ne0 hM0
            have hP2_lt : P2.card < k := by
              change P2.card < Nat.find hex_k
              rw [← hPk]
              exact (Finset.card_le_card hP2_sub).trans_lt (Finset.card_erase_lt_of_mem hy1P)
            apply hk_min P2.card hP2_lt
            refine ⟨P2, rfl, hP2_sub.trans ((Finset.erase_subset y1 P).trans hPSdiff), hP2_ne,
              fun x => d_fn ⟨x.1, hP2_sub x.2⟩, fun x => (Finset.mem_filter.mp x.2).2.2,
              hP2_sum ▸ hM_memQ, hP2_sum ▸ hM_ne0⟩
          · -- Contradicts minimality of k directly!
            exact hk_min P'.card hP'lt ⟨P', rfl, hP'S, hP'ne, b', hb'_ne, hsum_P'_memQ, hsum0⟩
        -- Claim 2: Q' = Q ⊔ span (vecTensor2 '' P) has finrank Q + (k - 1)
        set Q' : Submodule K (Fin d × Fin d → K) :=
          Q ⊔ Submodule.span K (vecTensor2 '' (P : Set (Fin d → K)))
        have hQ'_dim : Module.finrank K Q' = Module.finrank K Q + (k - 1) := by
          have hx0_in : vecTensor2 x0 ∈ Q ⊔ Submodule.span K (vecTensor2 '' ((P.erase x0 : Finset _) : Set (Fin d → K))) := by
            have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset P))
              (f := fun x : P => c x • vecTensor2 x.1) (a := ⟨x0, hx0P⟩) (Finset.mem_univ _)
            have hc0 : c ⟨x0, hx0P⟩ ≠ 0 := hc_ne ⟨x0, hx0P⟩
            have hvec : vecTensor2 x0 = (c ⟨x0, hx0P⟩)⁻¹ •
                (M - ∑ x ∈ (Finset.univ : Finset P).erase ⟨x0, hx0P⟩, c x • vecTensor2 x.1) := by
              have h1 : c ⟨x0, hx0P⟩ • vecTensor2 x0 =
                  M - ∑ x ∈ (Finset.univ : Finset P).erase ⟨x0, hx0P⟩, c x • vecTensor2 x.1 :=
                eq_sub_of_add_eq hsplit
              rw [← h1, inv_smul_smul₀ hc0]
            rw [hvec]
            apply Submodule.smul_mem
            apply Submodule.sub_mem _ (Submodule.mem_sup_left hM_memQ)
            apply Submodule.mem_sup_right
            apply Submodule.sum_mem
            intro x hx
            have hne : x.1 ≠ x0 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, Finset.mem_erase.mpr ⟨hne, x.2⟩, rfl⟩)
          have hQ'_eq : Q' = Q ⊔ Submodule.span K (vecTensor2 '' ((P.erase x0 : Finset _) : Set (Fin d → K))) := by
            apply le_antisymm
            · refine sup_le le_sup_left ?_
              rw [Submodule.span_le]
              rintro _ ⟨x, hxP, rfl⟩
              by_cases hx : x = x0
              · subst hx; exact hx0_in
              · exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, Finset.mem_erase.mpr ⟨hx, hxP⟩, rfl⟩)
            · exact sup_le_sup_left (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset x0 P)))) _
          -- Map Q' into (Fin d × Fin d → K) ⧸ Q via Q.mkQ
          have hker_eq : LinearMap.ker (Q.mkQ.domRestrict Q') = Submodule.comap Q'.subtype Q := by
            ext ⟨z, hz⟩; simp [Submodule.Quotient.mk_eq_zero]
          have hker_dim : Module.finrank K (LinearMap.ker (Q.mkQ.domRestrict Q')) = Module.finrank K Q := by
            rw [hker_eq]
            let eQ : Q ≃ₗ[K] Submodule.comap Q'.subtype Q :=
              { toFun := fun z => ⟨⟨z.1, Submodule.mem_sup_left z.2⟩, z.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                invFun := fun z => ⟨z.1.1, z.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact (LinearEquiv.finrank_eq eQ).symm
          have hrange_eq : LinearMap.range (Q.mkQ.domRestrict Q') =
              Submodule.span K (Set.range (fun x : P.erase x0 => Q.mkQ (vecTensor2 x.1))) := by
            rw [hQ'_eq]
            ext q
            constructor
            · rintro ⟨⟨z, hz⟩, rfl⟩
              rcases Submodule.mem_sup.mp hz with ⟨q1, hq1, q2, hq2, rfl⟩
              change Q.mkQ (q1 + q2) ∈ _
              rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Q).mpr hq1, zero_add]
              refine Submodule.span_induction ?_ (Submodule.zero_mem _)
                (fun _ _ _ _ => Submodule.add_mem _) (fun c _ _ => Submodule.smul_mem _ c) hq2
              rintro _ ⟨x, hx, rfl⟩
              exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
            · intro hq
              refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
                (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb]⟩)
                (fun r _ _ ⟨a, ha⟩ => ⟨r • a, by rw [map_smul, ha]⟩) hq
              rintro _ ⟨x, rfl⟩
              exact ⟨⟨vecTensor2 x.1, Submodule.mem_sup_right (Submodule.subset_span ⟨x.1, x.2, rfl⟩)⟩, rfl⟩
          have hrn := LinearMap.finrank_range_add_finrank_ker (Q.mkQ.domRestrict Q')
          rw [hker_dim, hrange_eq, finrank_span_eq_card hli_modQ, Fintype.card_coe,
              Finset.card_erase_of_mem hx0P, hPk] at hrn
          omega
        -- Claim 3: Matrix rank bound gives 2 * (e - t) ≤ k - 1
        set A : Submodule K (Fin d → K) := Submodule.span K (P : Set (Fin d → K))
        set e : ℕ := Module.finrank K A
        set t : ℕ := Module.finrank K (A ⊓ W : Submodule K (Fin d → K))
        have hM_range_le : LinearMap.range (quadToLin M) ≤ A ⊓ W := by
          refine le_inf ?_ ?_
          · apply range_quadToLin_le_span
            apply Submodule.sum_mem
            intro x _
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
          · exact range_quadToLin_le_span hM_memQ
        have ht_pos : 1 ≤ t := by
          have hlin_ne : quadToLin M ≠ 0 := quadToLin_ne_zero hM_ne0
          have hex_v : ∃ w, quadToLin M w ≠ 0 := by
            by_contra h; push Not at h; exact hlin_ne (LinearMap.ext h)
          obtain ⟨w, hw⟩ := hex_v
          have h1 : 1 ≤ Module.finrank K (LinearMap.range (quadToLin M)) := by
            have hli1 : LinearIndependent K (fun _ : Fin 1 => (⟨quadToLin M w, ⟨w, rfl⟩⟩ : LinearMap.range (quadToLin M))) := by
              rw [Fintype.linearIndependent_iff]
              intro g hg i
              have hg' : g 0 • (⟨quadToLin M w, ⟨w, rfl⟩⟩ : LinearMap.range (quadToLin M)) = 0 := by
                simpa using hg
              have h0 : g 0 • quadToLin M w = 0 := congrArg Subtype.val hg'
              have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hw
              fin_cases i; exact hg0
            simpa using hli1.fintype_card_le_finrank
          exact h1.trans (Submodule.finrank_mono hM_range_le)
        have hrank_bd : 2 * e ≤ k + t := by
          have h1 := two_mul_finrank_span_le_card_add_finrank_quadToLin P c hc_ne
          rw [hPk] at h1
          have h2 : Module.finrank K (LinearMap.range (quadToLin M)) ≤ t := Submodule.finrank_mono hM_range_le
          change 2 * e ≤ k + Module.finrank K (LinearMap.range (quadToLin M)) at h1
          omega
        -- Step 4: Adjoin P and close to C' = S.filter (fun v => vecTensor2 v ∈ Q')
        let C' : Finset (Fin d → K) := S.filter (fun v => vecTensor2 v ∈ Q')
        have hC'S : C' ⊆ S := Finset.filter_subset _ _
        have hCC' : C ⊆ C' := fun x hxC =>
          Finset.mem_filter.mpr ⟨hCS hxC, Submodule.mem_sup_left (Submodule.subset_span ⟨x, hxC, rfl⟩)⟩
        have hPC' : P ⊆ C' := fun x hxP =>
          Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hPSdiff hxP)).1,
            Submodule.mem_sup_right (Submodule.subset_span ⟨x, hxP, rfl⟩)⟩
        have hC'ne : C'.Nonempty := ⟨u0, hCC' hu0C⟩
        have hQ'_span : Submodule.span K (vecTensor2 '' (C' : Set (Fin d → K))) = Q' := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨x, hxC', rfl⟩
            exact (Finset.mem_filter.mp hxC').2
          · refine sup_le ?_ ?_
            · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hCC'))
            · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hPC'))
        have hW'_le : Submodule.span K (C' : Set (Fin d → K)) ≤ W ⊔ A := by
          rw [Submodule.span_le]
          intro x hxC'
          have hxS : x ∈ S := (Finset.mem_filter.mp hxC').1
          have hxq : vecTensor2 x ∈ Q' := (Finset.mem_filter.mp hxC').2
          have hmem_range : x ∈ LinearMap.range (quadToLin (vecTensor2 x)) :=
            mem_range_quadToLin_vecTensor2 (hne0 x hxS)
          have hQ'_as_span : Q' = Submodule.span K (vecTensor2 '' ((C ∪ P : Finset _) : Set (Fin d → K))) := by
            simp only [Q', Q, Finset.coe_union, Set.image_union, Submodule.span_union]
          rw [hQ'_as_span] at hxq
          have hle := range_quadToLin_le_span hxq
          simp only [Finset.coe_union, Submodule.span_union] at hle
          exact hle hmem_range
        have hr1_C' : r1 K C' ≤ r1 K C + e - t := by
          have h1 : r1 K C' ≤ Module.finrank K (W ⊔ A : Submodule K (Fin d → K)) :=
            Submodule.finrank_mono hW'_le
          have h2 := Submodule.finrank_sup_add_finrank_inf_eq W A
          have hcomm : (W ⊓ A : Submodule K (Fin d → K)) = (A ⊓ W : Submodule K (Fin d → K)) := inf_comm W A
          rw [hcomm] at h2
          have htle : t ≤ e := Submodule.finrank_mono inf_le_left
          change r1 K C' ≤ Module.finrank K W + e - t
          omega
        have hr2_C' : r2 K C' = r2 K C + (k - 1) := by
          change Module.finrank K (Submodule.span K (vecTensor2 '' (C' : Set (Fin d → K)))) = _
          rw [hQ'_span, hQ'_dim]
          rfl
        have hinv' : 2 * r1 K C' ≤ r2 K C' + 1 := by
          have htle : t ≤ e := Submodule.finrank_mono inf_le_left
          omega
        have hlt_m : (S \ C').card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hCC', ?_⟩
          intro heq
          have hx0_in : x0 ∈ S \ C := hPSdiff hx0P
          rw [← heq] at hx0_in
          exact (Finset.mem_sdiff.mp hx0_in).2 (hPC' hx0P)
        exact ih (S \ C').card hlt_m C' hC'S hC'ne rfl
          (fun v hvS hvq => Finset.mem_filter.mpr ⟨hvS, hQ'_span ▸ hvq⟩) hinv'
  -- Base case: start with C0 = S.filter (fun v => vecTensor2 v ∈ K ∙ vecTensor2 v0)
  obtain ⟨v0, hv0S⟩ := hconn.1
  let Q0 : Submodule K (Fin d × Fin d → K) := Submodule.span K ({vecTensor2 v0} : Set _)
  let C0 : Finset (Fin d → K) := S.filter (fun v => vecTensor2 v ∈ Q0)
  have hv0C0 : v0 ∈ C0 := Finset.mem_filter.mpr ⟨hv0S, Submodule.subset_span rfl⟩
  have hQ0_eq : Submodule.span K (vecTensor2 '' (C0 : Set (Fin d → K))) = Q0 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.mp hv).2
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨v0, hv0C0, rfl⟩)
  have hr2_C0 : r2 K C0 = 1 := by
    change Module.finrank K (Submodule.span K (vecTensor2 '' (C0 : Set (Fin d → K)))) = 1
    rw [hQ0_eq]
    exact finrank_span_singleton (vecTensor2_ne_zero (hne0 v0 hv0S))
  have hr1_C0 : r1 K C0 ≤ 1 := by
    have hle : Submodule.span K (C0 : Set (Fin d → K)) ≤ Submodule.span K ({v0} : Set (Fin d → K)) := by
      rw [Submodule.span_le]
      intro v hvC0
      have hvS := (Finset.mem_filter.mp hvC0).1
      have hvq : vecTensor2 v ∈ Q0 := (Finset.mem_filter.mp hvC0).2
      have hmem := mem_range_quadToLin_vecTensor2 (hne0 v hvS)
      have hQ0_im : Q0 = Submodule.span K (vecTensor2 '' ({v0} : Set (Fin d → K))) := by
        simp [Q0]
      rw [hQ0_im] at hvq
      exact range_quadToLin_le_span hvq hmem
    exact (Submodule.finrank_mono hle).trans (le_of_eq (finrank_span_singleton (hne0 v0 hv0S)))
  have hres := hmain (S \ C0).card C0 (Finset.filter_subset _ _) ⟨v0, hv0C0⟩ rfl
    (fun v hvS hvq => Finset.mem_filter.mpr ⟨hvS, hQ0_eq ▸ hvq⟩) (by omega)
  omega

end CarlssonTopLength
