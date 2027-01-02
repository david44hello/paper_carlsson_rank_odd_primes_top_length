-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.CubicSep.Connected
public import CarlssonTopLength.Proofs.CubicSep.Relation

@[expose] public section

namespace CarlssonTopLength

/-!
# Theorem 8.2 (`cub:count:main`): Sharp cubic separation bound over `𝔽₃`

Let `S` consist of one representative per line of a nonempty set of distinct lines
spanning `𝔽₃^d`. If no homogeneous cubic over `𝔽₃` is nonzero on exactly one member of `S`,
then `|S| ≥ 3d`. Equality is attained at `d = 3` by the nine points `(1, x, y)`.
-/

/-! ## Part 1: Sharpness Witness (`remark_8_1_sharpness`) -/

/-- Over `𝔽₃`, every monomial `X₀^a X₁^b X₂^c` of total degree `3` sums to `0` over
the nine affine points `(1, x, y)` (`x, y ∈ 𝔽₃`). -/
theorem sum_sharpNinePoints_monomial (s : Fin 3 →₀ ℕ) (hs : s.sum (fun _ k => k) = 3) :
    ∑ p : ZMod 3 × ZMod 3, (1 : ZMod 3) ^ (s 0) * p.1 ^ (s 1) * p.2 ^ (s 2) = 0 := by
  have hsum3 : s 0 + s 1 + s 2 = 3 := by
    have h1 : s.sum (fun _ k => k) = ∑ i : Fin 3, s i := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [h1, Fin.sum_univ_three] at hs
    exact hs
  have hfact : ∑ p : ZMod 3 × ZMod 3, (1 : ZMod 3) ^ (s 0) * p.1 ^ (s 1) * p.2 ^ (s 2) =
      (∑ x : ZMod 3, x ^ (s 1)) * (∑ y : ZMod 3, y ^ (s 2)) := by
    simp only [one_pow, one_mul]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [hfact]
  have hpow0 : (∑ x : ZMod 3, x ^ 0) = 0 := by decide
  have hpow1 : (∑ x : ZMod 3, x ^ 1) = 0 := by decide
  have hor : s 1 ≤ 1 ∨ s 2 ≤ 1 := by omega
  rcases hor with h1 | h2
  · have : s 1 = 0 ∨ s 1 = 1 := by omega
    rcases this with h | h
    · rw [h, hpow0, zero_mul]
    · rw [h, hpow1, zero_mul]
  · have : s 2 = 0 ∨ s 2 = 1 := by omega
    rcases this with h | h
    · rw [h, hpow0, mul_zero]
    · rw [h, hpow1, mul_zero]

/-- **Sharpness witness (Section 8.1, remark after Theorem 8.2).** The nine lines
`(1, x, y)` (`x, y ∈ 𝔽₃`) in `𝔽₃³` form a spanning set of distinct lines, have no
isolating homogeneous cubic over `𝔽₃`, and attain `|S| = 9 = 3 * 3`. -/
theorem sharpNinePoints_witness :
    IsSpanningLineSet (ZMod 3) sharpNinePoints ∧
    HasNoCubicSeparator (ZMod 3) sharpNinePoints ∧
    sharpNinePoints.card = 3 * 3 := by
  let pt : ZMod 3 × ZMod 3 → (Fin 3 → ZMod 3) := fun p => ![1, p.1, p.2]
  have hpt_inj : Function.Injective pt := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    exact Prod.ext (congrFun h 1) (congrFun h 2)
  have hcard : sharpNinePoints.card = 3 * 3 := by
    change (Finset.univ.image pt).card = 9
    rw [Finset.card_image_of_injective _ hpt_inj]
    decide
  have hspan : IsSpanningLineSet (ZMod 3) sharpNinePoints := by
    refine ⟨⟨![1, 0, 0], Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩⟩, ?_, ?_, ?_⟩
    · intro v hv h0
      rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
      exact one_ne_zero (congrFun h0 0)
    · intro u hu v hv huv c hcu
      rcases Finset.mem_image.mp hu with ⟨pu, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨pv, _, rfl⟩
      have hc1 : (1 : ZMod 3) = c * 1 := congrFun hcu 0
      have hc : c = 1 := by simpa using hc1.symm
      rw [hc, one_smul] at hcu
      exact huv hcu
    · rw [eq_top_iff]
      intro w _
      have hm00 : (![1, 0, 0] : Fin 3 → ZMod 3) ∈ Submodule.span (ZMod 3) (sharpNinePoints : Set _) :=
        Submodule.subset_span (Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩)
      have hm10 : (![1, 1, 0] : Fin 3 → ZMod 3) ∈ Submodule.span (ZMod 3) (sharpNinePoints : Set _) :=
        Submodule.subset_span (Finset.mem_image.mpr ⟨(1, 0), Finset.mem_univ _, rfl⟩)
      have hm01 : (![1, 0, 1] : Fin 3 → ZMod 3) ∈ Submodule.span (ZMod 3) (sharpNinePoints : Set _) :=
        Submodule.subset_span (Finset.mem_image.mpr ⟨(0, 1), Finset.mem_univ _, rfl⟩)
      have he1 : (![0, 1, 0] : Fin 3 → ZMod 3) ∈ Submodule.span (ZMod 3) (sharpNinePoints : Set _) := by
        have : (![0, 1, 0] : Fin 3 → ZMod 3) = ![1, 1, 0] - ![1, 0, 0] := by
          ext i; fin_cases i <;> decide
        rw [this]; exact Submodule.sub_mem _ hm10 hm00
      have he2 : (![0, 0, 1] : Fin 3 → ZMod 3) ∈ Submodule.span (ZMod 3) (sharpNinePoints : Set _) := by
        have : (![0, 0, 1] : Fin 3 → ZMod 3) = ![1, 0, 1] - ![1, 0, 0] := by
          ext i; fin_cases i <;> decide
        rw [this]; exact Submodule.sub_mem _ hm01 hm00
      have hw_eq : w = w 0 • (![1, 0, 0] : Fin 3 → ZMod 3) +
          w 1 • (![0, 1, 0] : Fin 3 → ZMod 3) + w 2 • (![0, 0, 1] : Fin 3 → ZMod 3) := by
        ext i; fin_cases i <;> simp
      rw [hw_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hm00)
        (Submodule.smul_mem _ _ he1)) (Submodule.smul_mem _ _ he2)
  have hnosep : HasNoCubicSeparator (ZMod 3) sharpNinePoints := by
    rintro ⟨f, hhom, v0, hv0, hne0, hzero⟩
    have hsum0 : ∑ v ∈ sharpNinePoints, MvPolynomial.eval v f = 0 := by
      change ∑ v ∈ Finset.univ.image pt, MvPolynomial.eval v f = 0
      rw [Finset.sum_image (fun a _ b _ h => hpt_inj h)]
      have heval : ∀ p : ZMod 3 × ZMod 3,
          MvPolynomial.eval (pt p) f =
          ∑ s ∈ f.support, f.coeff s * ((1 : ZMod 3) ^ (s 0) * p.1 ^ (s 1) * p.2 ^ (s 2)) := by
        intro p
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        rw [Fin.prod_univ_three]
        simp [pt]
      simp_rw [heval]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro s hs
      rw [← Finset.mul_sum]
      have hdeg : s.sum (fun _ k => k) = 3 := by
        have hw := hhom (Finsupp.mem_support_iff.mp hs)
        simpa [Finsupp.weight_apply] using hw
      rw [sum_sharpNinePoints_monomial s hdeg, mul_zero]
    rw [Finset.sum_eq_single v0 (fun w hw hwne => hzero w hw hwne) (fun h => absurd hv0 h)] at hsum0
    exact hne0 hsum0
  exact ⟨hspan, hnosep, hcard⟩

/-! ## Part 2: Core Helpers for the Single-Component Induction Step -/

/-- Eigenspace independence: if `T (u μ) = μ • u μ` for all `μ ∈ F` and `∑ μ ∈ F, u μ = 0`,
then `u μ = 0` for all `μ ∈ F`. -/
theorem sum_eigenvectors_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq K] (T : V →ₗ[K] V) (F : Finset K) (u : K → V)
    (heig : ∀ μ ∈ F, T (u μ) = μ • u μ)
    (hsum : ∑ μ ∈ F, u μ = 0) :
    ∀ μ ∈ F, u μ = 0 := by
  induction F using Finset.induction_on generalizing u with
  | empty => intro _ h; exact absurd h (Finset.notMem_empty _)
  | @insert μ0 s hμ0 ih =>
    -- Apply T - μ0 • id to the sum to eliminate μ0
    have hTsum : ∑ μ ∈ insert μ0 s, (μ - μ0) • u μ = 0 := by
      have h1 : T (∑ μ ∈ insert μ0 s, u μ) - μ0 • (∑ μ ∈ insert μ0 s, u μ) = 0 := by
        rw [hsum, map_zero, smul_zero, sub_zero]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [heig μ hμ, sub_smul]
    rw [Finset.sum_insert hμ0, sub_self, zero_smul, zero_add] at hTsum
    have hs_zero : ∀ μ ∈ s, (μ - μ0) • u μ = 0 := by
      apply ih (fun μ => (μ - μ0) • u μ)
      · intro μ hμ
        rw [map_smul, heig μ (Finset.mem_insert_of_mem hμ), smul_comm]
      · exact hTsum
    have hu_s : ∀ μ ∈ s, u μ = 0 := by
      intro μ hμ
      have hne : μ - μ0 ≠ 0 := sub_ne_zero.mpr (fun h => hμ0 (h ▸ hμ))
      exact (smul_eq_zero.mp (hs_zero μ hμ)).resolve_left hne
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμs
    · rw [Finset.sum_insert hμ0] at hsum
      have hrest : ∑ x ∈ s, u x = 0 := Finset.sum_eq_zero fun x hx => hu_s x hx
      rw [hrest, add_zero] at hsum
      exact hsum
    · exact hu_s μ hμs

/-- Step A: For a single quadratic component `S` spanning `𝔽₃^d` (`d ≥ 2`) with an all-nonzero
cubic relation `c`, we have `3 * d - 1 ≤ S.card`. Moreover, if `S.card = 3 * d - 1`, then
`r₂(S) = 2 * d - 1` and every cubic relation on `S` is a scalar multiple of `c`. -/
theorem single_component_card_and_unique {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (Fin d → ZMod 3))
    (hS : IsSpanningLineSet (ZMod 3) S)
    [DecidableEq (Fin d → K3)]
    (hconn : IsQuadConnected K3 (S.image emb3))
    (c : S → K3) (hc_ne : ∀ v : S, c v ≠ 0)
    (hc_rel : ∑ v : S, c v • vecTensor3 (emb3 v.1) = 0) :
    3 * d - 1 ≤ S.card ∧
      (S.card = 3 * d - 1 →
        r2 K3 (S.image emb3) = 2 * d - 1 ∧
        ∀ a : S → K3, ∑ v : S, a v • vecTensor3 (emb3 v.1) = 0 →
          ∃ μ : K3, ∀ v : S, a v = μ * c v) := by
  classical
  -- Linear map Ψ_Q : (S → K3) → (Fin d × Fin d → K3) sending u ↦ ∑ v, u v • vecTensor2 (emb3 v)
  let Ψ : (S → K3) →ₗ[K3] (Fin d × Fin d → K3) :=
    { toFun := fun u => ∑ v : S, u v • vecTensor2 (emb3 v.1)
      map_add' := fun u1 u2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl }
  have hΨ_range : LinearMap.range Ψ =
      Submodule.span K3 (vecTensor2 '' ((S.image emb3 : Finset _) : Set (Fin d → K3))) := by
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      apply Submodule.sum_mem
      intro v _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨emb3 v.1, Finset.mem_image_of_mem emb3 v.2, rfl⟩)
    · intro hq
      refine Submodule.span_induction ?_ ⟨0, map_zero Ψ⟩
        (fun _ _ _ _ ⟨u1, h1⟩ ⟨u2, h2⟩ => ⟨u1 + u2, by rw [map_add, h1, h2]⟩)
        (fun r _ _ ⟨u, hu⟩ => ⟨r • u, by rw [map_smul, hu]⟩) hq
      rintro _ ⟨_, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨x, hxS, rfl⟩
      refine ⟨Pi.single ⟨x, hxS⟩ 1, ?_⟩
      change ∑ v : S, Pi.single (M := fun _ => K3) ⟨x, hxS⟩ 1 v • vecTensor2 (emb3 v.1) = vecTensor2 (emb3 x)
      rw [Finset.sum_eq_single ⟨x, hxS⟩]
      · simp
      · intro v _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hr2_range : Module.finrank K3 (LinearMap.range Ψ) = r2 K3 (S.image emb3) := by
    rw [hΨ_range]; rfl
  have hrn_Ψ : r2 K3 (S.image emb3) + Module.finrank K3 (LinearMap.ker Ψ) = S.card := by
    have h := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [hr2_range, Module.finrank_pi, Fintype.card_coe] at h
    exact h
  -- Linear evaluation map Φ : (Fin d → K3) → (S → K3) sending w ↦ (v ↦ ∑ i, w i * emb3 v i)
  let Φ : (Fin d → K3) →ₗ[K3] (S → K3) :=
    { toFun := fun w v => ∑ i : Fin d, w i * emb3 v.1 i
      map_add' := fun w1 w2 => by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by ext v; simp [Finset.mul_sum, mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    -- Since S spans (ZMod 3)^d, S.image emb3 spans K3^d
    have hspanK : Submodule.span K3 ((S.image emb3 : Finset _) : Set (Fin d → K3)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := r1_emb3_eq S
      simp only [r1] at h1
      rw [h1, hS.2.2.2, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
    have hkill_all : ∀ u : Fin d → K3, ∑ i : Fin d, w i * u i = 0 := by
      intro u
      have hu : u ∈ Submodule.span K3 ((S.image emb3 : Finset _) : Set (Fin d → K3)) := by rw [hspanK]; trivial
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp [mul_add, Finset.sum_add_distrib, ha, hb])
        (fun r a _ ha => by
          have h1 : ∑ i : Fin d, w i * (r • a) i = r * ∑ i : Fin d, w i * a i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp; ring
          rw [h1, ha, mul_zero]) hu
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hvS, rfl⟩
      exact congrFun hw ⟨v, hvS⟩
    ext i
    have hi := hkill_all (Pi.single i 1)
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- For any cubic relation a, the map w ↦ (fun v => a v * Φ w v) lands in ker Ψ!
  let diagMul (a : S → K3) : (Fin d → K3) →ₗ[K3] (S → K3) :=
    { toFun := fun w v => a v * Φ w v
      map_add' := fun w1 w2 => by ext v; simp [mul_add]
      map_smul' := fun r w => by
        ext v
        rw [map_smul]
        change a v * (r * Φ w v) = r * (a v * Φ w v)
        ring }
  have hdiag_mem_ker : ∀ (a : S → K3), ∑ v : S, a v • vecTensor3 (emb3 v.1) = 0 →
      ∀ w : Fin d → K3, diagMul a w ∈ LinearMap.ker Ψ := by
    intro a hrel w
    rw [LinearMap.mem_ker]
    ext ⟨i, j⟩
    simp only [Ψ, diagMul, Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, vecTensor2]
    have hrearr : ∑ v : S, a v * (∑ l : Fin d, w l * emb3 v.1 l) * (emb3 v.1 i * emb3 v.1 j) =
        ∑ l : Fin d, w l * (∑ v : S, a v * (emb3 v.1 l * emb3 v.1 i * emb3 v.1 j)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hrearr]
    apply Finset.sum_eq_zero
    intro l _
    have h0 := congrFun hrel (l, i, j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3] at h0
    rw [h0, mul_zero]
  have hdiagc_inj : Function.Injective (diagMul c) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply hΦ_inj
    rw [map_zero]
    ext v
    exact (mul_eq_zero.mp (congrFun hw v)).resolve_left (hc_ne v)
  have hd_le_ker : d ≤ Module.finrank K3 (LinearMap.ker Ψ) := by
    let f : (Fin d → K3) →ₗ[K3] LinearMap.ker Ψ :=
      LinearMap.codRestrict (LinearMap.ker Ψ) (diagMul c) (hdiag_mem_ker c hc_rel)
    have hfinj : Function.Injective f := fun w1 w2 h => hdiagc_inj (congrArg Subtype.val h)
    have hle := LinearMap.finrank_le_finrank_of_injective hfinj
    simpa [Module.finrank_fin_fun] using hle
  have hr2_ge : 2 * d - 1 ≤ r2 K3 (S.image emb3) := by
    have hr1_eq : r1 K3 (S.image emb3) = d := by
      rw [r1_emb3_eq, r1, hS.2.2.2, finrank_top, Module.finrank_fin_fun]
    have hne0K : ∀ v ∈ S.image emb3, v ≠ 0 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hxS, rfl⟩
      exact emb3_ne_zero (hS.2.1 x hxS)
    have hc := cubic_count_connected (S.image emb3) hne0K hconn
    rwa [hr1_eq] at hc
  refine ⟨by omega, fun hcard => ?_⟩
  have hr2_eq : r2 K3 (S.image emb3) = 2 * d - 1 := by omega
  have hker_eq : Module.finrank K3 (LinearMap.ker Ψ) = d := by omega
  refine ⟨hr2_eq, fun a ha_rel => ?_⟩
  -- Build the bijection f_c : (Fin d → K3) ≃ₗ[K3] ker Ψ
  let fc : (Fin d → K3) →ₗ[K3] LinearMap.ker Ψ :=
    LinearMap.codRestrict (LinearMap.ker Ψ) (diagMul c) (hdiag_mem_ker c hc_rel)
  have hfc_inj : Function.Injective fc := fun w1 w2 h => hdiagc_inj (congrArg Subtype.val h)
  have hfc_bij : Function.Bijective fc :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_fin_fun, hker_eq])).mp hfc_inj |>
      fun hsurj => ⟨hfc_inj, hsurj⟩
  let ec : (Fin d → K3) ≃ₗ[K3] LinearMap.ker Ψ := LinearEquiv.ofBijective fc hfc_bij
  let fa : (Fin d → K3) →ₗ[K3] LinearMap.ker Ψ :=
    LinearMap.codRestrict (LinearMap.ker Ψ) (diagMul a) (hdiag_mem_ker a ha_rel)
  let M : (Fin d → K3) →ₗ[K3] (Fin d → K3) := ec.symm.toLinearMap.comp fa
  have hM_spec : ∀ (w : Fin d → K3) (v : S), Φ (M w) v = (a v / c v) * Φ w v := by
    intro w v
    have h1 : fc (M w) = fa w := ec.apply_symm_apply (fa w)
    have h2 : c v * Φ (M w) v = a v * Φ w v := congrFun (congrArg Subtype.val h1) v
    have hc0 := hc_ne v
    calc Φ (M w) v = (c v)⁻¹ * (c v * Φ (M w) v) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      _ = (c v)⁻¹ * (a v * Φ w v) := by rw [h2]
      _ = (a v / c v) * Φ w v := by rw [div_eq_mul_inv]; ring
  -- Transpose T of M satisfies T (emb3 v) = (a v / c v) • emb3 v!
  let T : (Fin d → K3) →ₗ[K3] (Fin d → K3) :=
    { toFun := fun u i => ∑ j : Fin d, M (Pi.single i 1) j * u j
      map_add' := fun u1 u2 => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        ext i
        change ∑ j : Fin d, M (Pi.single i 1) j * (r * u j) = r * ∑ j : Fin d, M (Pi.single i 1) j * u j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hT_eig : ∀ v : S, T (emb3 v.1) = (a v / c v) • emb3 v.1 := by
    intro v
    ext i
    have h1 := hM_spec (Pi.single i 1) v
    have hΦ_single : Φ (Pi.single i 1) v = emb3 v.1 i := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simpa [T, Φ, hΦ_single] using h1
  -- Show all ratios a v / c v are equal by connectedness of S.image emb3!
  obtain ⟨v0, hv0S⟩ := hS.1
  let μ0 : K3 := a ⟨v0, hv0S⟩ / c ⟨v0, hv0S⟩
  refine ⟨μ0, fun v => ?_⟩
  have hratio : a v / c v = μ0 := by
    by_contra hne
    -- Walk along QuadRel K3 (S.image emb3) from emb3 v0 (ratio = μ0) to emb3 v.1 (ratio ≠ μ0)
    let ratioK : (Fin d → K3) → K3 := fun x =>
      if h : ∃ y : S, emb3 y.1 = x then a h.choose / c h.choose else 0
    have hratio_emb : ∀ y : S, ratioK (emb3 y.1) = a y / c y := by
      intro y
      have hex : ∃ z : S, emb3 z.1 = emb3 y.1 := ⟨y, rfl⟩
      simp only [ratioK, hex, dite_eq_left]
      have hzeq : hex.choose = y := Subtype.ext (emb3_injective hex.choose_spec)
      rw [hzeq]
    have hpath := hconn.2 (emb3 v0) (Finset.mem_image_of_mem emb3 hv0S) (emb3 v.1) (Finset.mem_image_of_mem emb3 v.2)
    obtain ⟨x1, x2, hx1_eq, hx2_ne, hrel⟩ :=
      exists_edge_crossing (P := fun x => ratioK x = μ0) hpath (hratio_emb ⟨v0, hv0S⟩) (by rwa [hratio_emb v])
    rcases hrel with ⟨_, _, T0, hT0sub, hx1T0, hx2T0, hT0dep, hT0min⟩
    -- T0 is a minimal linearly dependent subset of S.image emb3 meeting at least two distinct ratios!
    rw [Fintype.linearIndependent_iff] at hT0dep
    push Not at hT0dep
    obtain ⟨g, hg_sum, z0, hz0_ne⟩ := hT0dep
    -- Every coefficient g z is nonzero by minimality
    have hg_all : ∀ z : T0, g z ≠ 0 := by
      intro z hgz
      have hli_er := hT0min z.1 z.2
      rw [Fintype.linearIndependent_iff] at hli_er
      have hsum_er : ∑ y : T0.erase z.1, g ⟨y.1, Finset.mem_of_mem_erase y.2⟩ • vecTensor2 y.1 = 0 := by
        rw [← hg_sum]
        have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset T0))
          (f := fun y : T0 => g y • vecTensor2 y.1) (a := z) (Finset.mem_univ z)
        rw [hgz, zero_smul, zero_add] at hsplit
        rw [← hsplit]
        refine Finset.sum_bij (fun y _ => ⟨y.1, Finset.mem_of_mem_erase y.2⟩) ?_ ?_ ?_ ?_
        · intro y _
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)
        · intro y1 _ y2 _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro y hy
          have hne' : y.1 ≠ z.1 := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
          exact ⟨⟨y.1, Finset.mem_erase.mpr ⟨hne', y.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro _ _; rfl
      have hzero := hli_er _ hsum_er
      have hz0_ne_z : z0.1 ≠ z.1 := fun h => hz0_ne (by convert hgz using 1; exact congrArg g (Subtype.ext h))
      exact hz0_ne (hzero ⟨z0.1, Finset.mem_erase.mpr ⟨hz0_ne_z, z0.2⟩⟩)
    -- Group ∑ z : T0, g z • vecTensor2 z.1 = 0 by eigenvalue μ = ratioK z.1!
    let vals : Finset K3 := T0.image ratioK
    let q : K3 → (Fin d × Fin d → K3) := fun μ =>
      ∑ z ∈ T0.filter (fun x => ratioK x = μ), (if h : z ∈ T0 then g ⟨z, h⟩ else 0) • vecTensor2 z
    have hq_sum : ∑ μ ∈ vals, q μ = 0 := by
      have hpart : ∑ μ ∈ vals, q μ = ∑ z ∈ T0, (if h : z ∈ T0 then g ⟨z, h⟩ else 0) • vecTensor2 z := by
        simp only [q]
        rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem ratioK hz)]
      rw [hpart, ← Finset.sum_coe_sort T0 (fun z => (if h : z ∈ T0 then g ⟨z, h⟩ else 0) • vecTensor2 z)]
      convert hg_sum using 1
      refine Finset.sum_congr rfl fun z _ => by simp [z.2]
    -- Show q μ0 = 0 by applying quadToLin · w and sum_eigenvectors_eq_zero!
    have hq_zero : q μ0 = 0 := by
      by_contra hqne
      have hlin_ne := quadToLin_ne_zero hqne
      have hex_w : ∃ w, quadToLin (q μ0) w ≠ 0 := by
        by_contra h; push Not at h; exact hlin_ne (LinearMap.ext h)
      obtain ⟨w, hw⟩ := hex_w
      have hsum_w : ∑ μ ∈ vals, quadToLin (q μ) w = 0 := by
        have h1 : quadToLin (∑ μ ∈ vals, q μ) w = 0 := by rw [hq_sum]; ext i; simp [quadToLin]
        rw [quadToLin_sum, LinearMap.sum_apply] at h1
        exact h1
      have heig_w : ∀ μ ∈ vals, T (quadToLin (q μ) w) = μ • quadToLin (q μ) w := by
        intro μ _
        simp only [q, quadToLin_sum, LinearMap.sum_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzT0 : z ∈ T0 := (Finset.mem_filter.mp hz).1
        have hzμ : ratioK z = μ := (Finset.mem_filter.mp hz).2
        rcases Finset.mem_image.mp (hT0sub hzT0) with ⟨y, hyS, rfl⟩
        have hyμ : a ⟨y, hyS⟩ / c ⟨y, hyS⟩ = μ := by rw [← hratio_emb ⟨y, hyS⟩]; exact hzμ
        rw [quadToLin_smul, LinearMap.smul_apply, quadToLin_vecTensor2, map_smul, map_smul,
            hT_eig ⟨y, hyS⟩, hyμ]
        simp only [smul_smul]
        congr 1
        ring
      exact hw (sum_eigenvectors_eq_zero T vals (fun μ => quadToLin (q μ) w) heig_w hsum_w μ0
        (hx1_eq ▸ Finset.mem_image_of_mem ratioK hx1T0))
    -- But q μ0 is a nonempty nontrivial sum on a PROPER subset of T0 (missing x2!), contradicting hT0min!
    have hli_x2 := hT0min x2 hx2T0
    rw [Fintype.linearIndependent_iff] at hli_x2
    let coef_er : (T0.erase x2) → K3 := fun z =>
      if ratioK z.1 = μ0 then g ⟨z.1, Finset.mem_of_mem_erase z.2⟩ else 0
    have hcoef_sum : ∑ z : T0.erase x2, coef_er z • vecTensor2 z.1 = 0 := by
      rw [← hq_zero]
      simp only [q]
      symm
      refine Finset.sum_bij_ne_zero (fun z hz _ => ⟨z, Finset.mem_erase.mpr
        ⟨fun h => hx2_ne (h ▸ (Finset.mem_filter.mp hz).2), (Finset.mem_filter.mp hz).1⟩⟩)
        ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro z1 _ _ z2 _ _ h; exact Subtype.mk.inj h
      · intro z _ hz
        have hrm : ratioK z.1 = μ0 := by by_contra hn; exact hz (by simp [coef_er, hn])
        have hzT0 : z.1 ∈ T0 := Finset.mem_of_mem_erase z.2
        exact ⟨z.1, Finset.mem_filter.mpr ⟨hzT0, hrm⟩, by simpa [coef_er, hrm, hzT0] using hz, Subtype.ext rfl⟩
      · intro z hz _
        have hzT0 := (Finset.mem_filter.mp hz).1
        have hzμ := (Finset.mem_filter.mp hz).2
        simp [coef_er, hzT0, hzμ]
    have hzero := hli_x2 coef_er hcoef_sum
    have hx1_ne_x2 : x1 ≠ x2 := fun h => hx2_ne (h ▸ hx1_eq)
    have h1 := hzero ⟨x1, Finset.mem_erase.mpr ⟨hx1_ne_x2, hx1T0⟩⟩
    simp only [coef_er, hx1_eq, ↓reduceIte] at h1
    exact hg_all ⟨x1, hx1T0⟩ h1
  have hc0 := hc_ne v
  rw [← hratio, div_mul_cancel₀ _ hc0]

/-- Double counting over `𝔽₃`-hyperplanes: for `d ≥ 2` and a spanning set `S` of `3d - 1`
nonzero vectors in `𝔽₃^d`, there is a nonzero linear form `λ` whose support `A = {v ∈ S | λ v ≠ 0}`
is nonempty, has `|A| < 2d`, and whose complement `B = {v ∈ S | λ v = 0}` spans `ker λ`. -/
theorem exists_hyperplane_small_A {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (Fin d → ZMod 3))
    (hne0 : ∀ v ∈ S, v ≠ 0)
    (hspan : Submodule.span (ZMod 3) (S : Set (Fin d → ZMod 3)) = ⊤)
    (hcard : S.card = 3 * d - 1) :
    ∃ (lam : (Fin d → ZMod 3) →ₗ[ZMod 3] ZMod 3), lam ≠ 0 ∧
      (S.filter (fun v => lam v ≠ 0)).Nonempty ∧
      (S.filter (fun v => lam v ≠ 0)).card < 2 * d ∧
      Submodule.span (ZMod 3) ((S.filter (fun v => lam v = 0) : Finset _) : Set (Fin d → ZMod 3)) =
        LinearMap.ker lam := by
  classical
  -- Identify functionals with Fin d → ZMod 3 via dot product
  let toFunLin (a : Fin d → ZMod 3) : (Fin d → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun v => ∑ i : Fin d, a i * v i
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.mul_sum, mul_left_comm] }
  let nzDual : Finset (Fin d → ZMod 3) := Finset.univ.erase 0
  have hnz_ne : nzDual.Nonempty := by
    refine ⟨Pi.single ⟨0, by omega⟩ 1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp at this
  obtain ⟨a0, ha0_mem, ha0_min⟩ :=
    Finset.exists_min_image nzDual (fun a => (S.filter (fun v => toFunLin a v ≠ 0)).card) hnz_ne
  have ha0_ne0 : a0 ≠ 0 := (Finset.mem_erase.mp ha0_mem).1
  let lam := toFunLin a0
  have hlam_ne : lam ≠ 0 := by
    intro h0
    apply ha0_ne0
    ext i
    have hi := LinearMap.congr_fun h0 (Pi.single i 1)
    simp only [lam, toFunLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  set A := S.filter (fun v => lam v ≠ 0)
  set B := S.filter (fun v => lam v = 0)
  have hAne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hlam_ne
    apply LinearMap.ext
    intro w
    have hw : w ∈ Submodule.span (ZMod 3) (S : Set (Fin d → ZMod 3)) := by rw [hspan]; trivial
    refine Submodule.span_induction ?_ (map_zero lam)
      (fun x y _ _ hx hy => by simp [hx, hy])
      (fun r x _ hx => by simp [hx]) hw
    intro v hvS
    by_contra hne
    have : v ∈ A := Finset.mem_filter.mpr ⟨hvS, hne⟩
    rw [hempty] at this
    exact Finset.notMem_empty v this
  -- Double counting: (3^d - 1) * A.card ≤ ∑_{a ≠ 0} |{v ∈ S | toFunLin a v ≠ 0}| = S.card * 2 * 3^(d - 1)
  have hdouble : (3 ^ d - 1) * A.card ≤ S.card * (2 * 3 ^ (d - 1)) := by
    have hnz_card : nzDual.card = 3 ^ d - 1 := by
      simp [nzDual, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d → ZMod 3))]
    have hle1 : nzDual.card * A.card ≤ ∑ a ∈ nzDual, (S.filter (fun v => toFunLin a v ≠ 0)).card := by
      calc nzDual.card * A.card
          = ∑ _a ∈ nzDual, A.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ nzDual, (S.filter (fun v => toFunLin a v ≠ 0)).card :=
            Finset.sum_le_sum fun a ha => ha0_min a ha
    have hsum_eq : ∑ a ∈ nzDual, (S.filter (fun v => toFunLin a v ≠ 0)).card =
        ∑ v ∈ S, (nzDual.filter (fun a => toFunLin a v ≠ 0)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hper_v : ∀ v ∈ S, (nzDual.filter (fun a => toFunLin a v ≠ 0)).card = 2 * 3 ^ (d - 1) := by
      intro v hvS
      have hv0 := hne0 v hvS
      have hex_i : ∃ i : Fin d, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv0 (funext h)
      obtain ⟨i0, hi0⟩ := hex_i
      -- Count a ∈ Fin d → ZMod 3 with ∑ i, a i * v i = 0: for each choice of a on i ≠ i0, unique a i0!
      have hzero_card : (Finset.univ.filter (fun a : Fin d → ZMod 3 => toFunLin a v = 0)).card = 3 ^ (d - 1) := by
        let Rest := { i : Fin d // i ≠ i0 }
        let phi : (Rest → ZMod 3) → (Fin d → ZMod 3) := fun r i =>
          if h : i = i0 then -(v i0)⁻¹ * ∑ j : Rest, r j * v j.1 else r ⟨i, h⟩
        have hphi_inj : Function.Injective phi := by
          intro r1 r2 h
          ext ⟨j, hj⟩
          have := congrFun h j
          simpa [phi, hj] using this
        have hphi_mem : ∀ r, phi r ∈ Finset.univ.filter (fun a : Fin d → ZMod 3 => toFunLin a v = 0) := by
          intro r
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [toFunLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have h1 : phi r i0 * v i0 = -(∑ j : Rest, r j * v j.1) := by
            simp only [phi, ↓reduceDIte]
            calc -(v i0)⁻¹ * (∑ j : Rest, r j * v j.1) * v i0
                = -((v i0)⁻¹ * v i0) * ∑ j : Rest, r j * v j.1 := by ring
              _ = -(∑ j : Rest, r j * v j.1) := by rw [inv_mul_cancel₀ hi0]; ring
          have h2 : ∑ i ∈ Finset.univ.erase i0, phi r i * v i = ∑ j : Rest, r j * v j.1 := by
            refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact Subtype.mk.inj h
            · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
            · intro i hi; simp [phi, (Finset.mem_erase.mp hi).1]
          rw [h1, h2, neg_add_cancel]
        have hphi_surj : ∀ a ∈ Finset.univ.filter (fun a : Fin d → ZMod 3 => toFunLin a v = 0),
            ∃ r, phi r = a := by
          intro a ha
          have ha0 : ∑ i : Fin d, a i * v i = 0 := (Finset.mem_filter.mp ha).2
          refine ⟨fun j => a j.1, ?_⟩
          ext i
          by_cases hi : i = i0
          · subst hi
            simp only [phi, ↓reduceDIte]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ha0
            have h2 : ∑ j : Rest, a j.1 * v j.1 = ∑ j ∈ Finset.univ.erase i, a j * v j := by
              symm
              refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro _ _ _ _ h; exact Subtype.mk.inj h
              · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
              · intro _ _; rfl
            rw [h2]
            have h3 : a i * v i = -(∑ j ∈ Finset.univ.erase i, a j * v j) := eq_neg_of_add_eq_zero_left ha0
            calc -(v i)⁻¹ * ∑ j ∈ Finset.univ.erase i, a j * v j
                = (v i)⁻¹ * -(∑ j ∈ Finset.univ.erase i, a j * v j) := by ring
              _ = (v i)⁻¹ * (a i * v i) := by rw [← h3]
              _ = a i := by rw [mul_left_comm, inv_mul_cancel₀ hi0, mul_one]
          · simp [phi, hi]
        have hbij : Finset.univ.filter (fun a : Fin d → ZMod 3 => toFunLin a v = 0) =
            Finset.univ.image phi := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ha => hphi_surj a ha, fun ⟨r, hr⟩ => hr ▸ hphi_mem r⟩
        rw [hbij, Finset.card_image_of_injective _ hphi_inj]
        have hrcard : Fintype.card Rest = d - 1 := by
          have := Fintype.card_subtype_compl (fun i : Fin d => i = i0)
          simp only [Fintype.card_fin, Fintype.card_unique] at this
          exact this
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, hrcard]
      have hfilt_eq : nzDual.filter (fun a => toFunLin a v ≠ 0) =
          Finset.univ.filter (fun a : Fin d → ZMod 3 => toFunLin a v ≠ 0) := by
        ext a
        simp only [nzDual, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun h0 => h (by simp [h0, toFunLin]), h⟩⟩
      rw [hfilt_eq]
      have hsum_c : (Finset.univ.filter (fun a : Fin d → ZMod 3 => toFunLin a v = 0)).card +
          (Finset.univ.filter (fun a : Fin d → ZMod 3 => toFunLin a v ≠ 0)).card =
          (Finset.univ : Finset (Fin d → ZMod 3)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext a; simp [em]
        · rw [Finset.disjoint_filter]; intro a _ h1 h2; exact h2 h1
      simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum_c
      rw [hzero_card] at hsum_c
      have h3d : 3 ^ d = 3 * 3 ^ (d - 1) := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd1, pow_succ, mul_comm]
      omega
    rw [hnz_card] at hle1
    rw [hsum_eq, Finset.sum_congr rfl hper_v, Finset.sum_const, smul_eq_mul] at hle1
    exact hle1
  have hpow_gt : d < 3 ^ (d - 1) := by
    have aux : ∀ n : ℕ, 2 ≤ n → n < 3 ^ (n - 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hstep : 3 ^ m = 3 * 3 ^ (m - 1) := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm1, pow_succ, mul_comm]
        simp only [Nat.add_sub_cancel]
        rw [hstep]
        omega
    exact aux d hd
  have hA_lt : A.card < 2 * d := by
    rw [hcard] at hdouble
    have h3d : 3 ^ d = 3 * 3 ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ, mul_comm]
    have hpos : 0 < 3 ^ d - 1 := by
      have : 1 < 3 ^ d := by
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hstrict : (3 * d - 1) * (2 * 3 ^ (d - 1)) < 2 * d * (3 ^ d - 1) := by
      rw [h3d]
      have hsub : (3 * d - 1) * (2 * 3 ^ (d - 1)) = 3 * d * (2 * 3 ^ (d - 1)) - 2 * 3 ^ (d - 1) := by
        rw [Nat.sub_mul, one_mul]
      have hsub2 : 2 * d * (3 * 3 ^ (d - 1) - 1) = 2 * d * (3 * 3 ^ (d - 1)) - 2 * d := by
        rw [Nat.mul_sub, mul_one]
      have h1 : 3 * d * (2 * 3 ^ (d - 1)) = 2 * d * (3 * 3 ^ (d - 1)) := by ring
      have h2 : 2 * d < 2 * 3 ^ (d - 1) := by omega
      have h3 : 2 * 3 ^ (d - 1) ≤ 3 * d * (2 * 3 ^ (d - 1)) := by
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    by_contra hge
    push Not at hge
    have : 2 * d * (3 ^ d - 1) ≤ (3 ^ d - 1) * A.card := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ hge
    omega
  -- Show span B = ker lam by minimality of A.card
  have hB_span : Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3)) = LinearMap.ker lam := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hvB
      exact (Finset.mem_filter.mp hvB).2
    · by_contra hnotle
      have hlt : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3))) <
          Module.finrank (ZMod 3) (LinearMap.ker lam) := by
        have hle : Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3)) ≤ LinearMap.ker lam := by
          rw [Submodule.span_le]; intro v hvB; exact (Finset.mem_filter.mp hvB).2
        have hne : Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3)) ≠ LinearMap.ker lam :=
          fun heq => hnotle heq.ge
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
      have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker lam) = d - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker lam
        have hrange1 : Module.finrank (ZMod 3) (LinearMap.range lam) = 1 := by
          have htop : LinearMap.range lam = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            have hle1 : Module.finrank (ZMod 3) (LinearMap.range lam) ≤ 1 := by
              simpa using Submodule.finrank_le (LinearMap.range lam)
            have hpos : 0 < Module.finrank (ZMod 3) (LinearMap.range lam) := by
              have hex : ∃ w, lam w ≠ 0 := by
                by_contra h; push Not at h; exact hlam_ne (LinearMap.ext h)
              obtain ⟨w, hw⟩ := hex
              have hli : LinearIndependent (ZMod 3) (fun _ : Fin 1 => (⟨lam w, ⟨w, rfl⟩⟩ : LinearMap.range lam)) := by
                rw [Fintype.linearIndependent_iff]
                intro g hg i
                have hg' : g 0 • (⟨lam w, ⟨w, rfl⟩⟩ : LinearMap.range lam) = 0 := by simpa using hg
                have h0 : g 0 • lam w = 0 := congrArg Subtype.val hg'
                have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hw
                fin_cases i; exact hg0
              have hcard1 : 1 ≤ Module.finrank (ZMod 3) (LinearMap.range lam) := by
                simpa using hli.fintype_card_le_finrank
              omega
            rw [Module.finrank_self]; omega
          rw [htop, finrank_top, Module.finrank_self]
        rw [hrange1, Module.finrank_fin_fun] at hrn
        omega
      obtain ⟨vA, hvA⟩ := hAne
      let U : Submodule (ZMod 3) (Fin d → ZMod 3) :=
        Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3)) ⊔ Submodule.span (ZMod 3) ({vA} : Set (Fin d → ZMod 3))
      have hU_lt : Module.finrank (ZMod 3) U < d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3)))
          (Submodule.span (ZMod 3) ({vA} : Set (Fin d → ZMod 3)))
        have h2 : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({vA} : Set (Fin d → ZMod 3))) ≤ 1 := by
          have hvAne : vA ≠ 0 := hne0 vA (Finset.mem_filter.mp hvA).1
          rw [finrank_span_singleton hvAne]
        have hU_eq : U = Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3)) ⊔
            Submodule.span (ZMod 3) ({vA} : Set (Fin d → ZMod 3)) := rfl
        rw [hU_eq]
        omega
      have hU_ne_top : U ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top, Module.finrank_fin_fun] at hU_lt
        omega
      have hex_out : ∃ x : Fin d → ZMod 3, x ∉ U := by
        by_contra hall; push Not at hall
        apply hU_ne_top; rw [eq_top_iff]; intro x _; exact hall x
      obtain ⟨x_out, hx_out⟩ := hex_out
      obtain ⟨φ, hφU, hφx⟩ := exists_linearMap_vanishing_ne_zero U hx_out
      let a' : Fin d → ZMod 3 := fun i => φ (Pi.single i 1)
      have hφ_eq : φ = toFunLin a' := by
        apply LinearMap.ext; intro w
        have hw : w = ∑ i : Fin d, w i • Pi.single (M := fun _ => ZMod 3) i 1 := by
          ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        conv_lhs => rw [hw, map_sum]
        simp only [toFunLin, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, a']
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have ha'_ne0 : a' ≠ 0 := by
        intro h0; apply hφx; rw [hφ_eq, h0]; simp [toFunLin]
      have ha'_mem : a' ∈ nzDual := Finset.mem_erase.mpr ⟨ha'_ne0, Finset.mem_univ _⟩
      have hsub_A : S.filter (fun v => toFunLin a' v ≠ 0) ⊆ A.erase vA := by
        intro v hv
        have hvS := (Finset.mem_filter.mp hv).1
        have hvnz := (Finset.mem_filter.mp hv).2
        rw [← hφ_eq] at hvnz
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hvS, ?_⟩⟩
        · intro heq; subst heq
          exact hvnz (hφU v (Submodule.mem_sup_right (Submodule.subset_span rfl)))
        · intro hlam0
          exact hvnz (hφU v (Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_filter.mpr ⟨hvS, hlam0⟩))))
      have hlt_card : (S.filter (fun v => toFunLin a' v ≠ 0)).card < A.card :=
        (Finset.card_le_card hsub_A).trans_lt (Finset.card_erase_lt_of_mem hvA)
      have hmin_le := ha0_min a' ha'_mem
      omega
  exact ⟨lam, hlam_ne, hAne, hA_lt, hB_span⟩

/-- Cubic tensor characterization: if `X : Fin d × Fin d × Fin d → K3` is symmetric and killed
in slot 1 by every linear functional vanishing on `U`, then:
- if `U = ⊥`, then `X = 0`;
- if `Module.finrank K3 U = 1` with nonzero `w ∈ U`, then `∃ γ : K3, X = γ • vecTensor3 w`. -/
theorem cubic_tensor_of_slot1_ann {d : ℕ} (X : Fin d × Fin d × Fin d → K3)
    (hsym12 : ∀ i j l, X (i, j, l) = X (j, i, l))
    (hsym13 : ∀ i j l, X (i, j, l) = X (l, j, i))
    (U : Submodule K3 (Fin d → K3))
    (hkill : ∀ φ : (Fin d → K3) →ₗ[K3] K3, (∀ u ∈ U, φ u = 0) →
      ∀ j l : Fin d, ∑ i : Fin d, φ (Pi.single i 1) * X (i, j, l) = 0) :
    (U = ⊥ → X = 0) ∧
    (∀ w : Fin d → K3, w ∈ U → w ≠ 0 → Module.finrank K3 U = 1 →
      ∃ γ : K3, X = γ • vecTensor3 w) := by
  classical
  -- Extend a basis of U to a basis b of Fin d → K3
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  let kU := Module.finrank K3 U
  let kC := Module.finrank K3 C
  let bU : Module.Basis (Fin kU) K3 U := Module.finBasis K3 U
  let bC : Module.Basis (Fin kC) K3 C := Module.finBasis K3 C
  have hsum_d : kU + kC = d := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    simpa [Module.finrank_fin_fun] using this
  let vec : Fin (kU + kC) → (Fin d → K3) :=
    Fin.append (fun i => (bU i).1) (fun j => (bC j).1)
  have hvec_li : LinearIndependent K3 vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    have hmemU : ∑ i : Fin kU, g (Fin.castAdd kC i) • (bU i).1 ∈ U :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bU i).2
    have hmemC : ∑ j : Fin kC, g (Fin.natAdd kU j) • (bC j).1 ∈ C :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bC j).2
    have hU0 : ∑ i : Fin kU, g (Fin.castAdd kC i) • (bU i).1 = 0 := by
      have hneg : ∑ i : Fin kU, g (Fin.castAdd kC i) • (bU i).1 =
          -(∑ j : Fin kC, g (Fin.natAdd kU j) • (bC j).1) := eq_neg_of_add_eq_zero_left (by simpa [vec] using hg)
      exact hC.disjoint.le_bot ⟨hmemU, hneg ▸ Submodule.neg_mem _ hmemC⟩
    have hC0 : ∑ j : Fin kC, g (Fin.natAdd kU j) • bC j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
      simpa [vec, hU0] using hg
    have hgU : ∀ i : Fin kU, g (Fin.castAdd kC i) = 0 := by
      apply Fintype.linearIndependent_iff.mp bU.linearIndependent
      apply Subtype.ext
      simpa using hU0
    have hgC : ∀ j : Fin kC, g (Fin.natAdd kU j) = 0 :=
      Fintype.linearIndependent_iff.mp bC.linearIndependent _ hC0
    intro x
    exact Fin.addCases hgU hgC x
  let b : Module.Basis (Fin (kU + kC)) K3 (Fin d → K3) :=
    Module.Basis.mk hvec_li (by
      apply (Submodule.eq_top_of_finrank_eq _).ge
      rw [finrank_span_eq_card hvec_li, Fintype.card_fin, Module.finrank_fin_fun, hsum_d])
  -- Dual functionals b.coord r: for r ≥ kU, b.coord r vanishes on U!
  have hcoord_kill : ∀ (r : Fin (kU + kC)), kU ≤ r.1 → ∀ u ∈ U, b.coord r u = 0 := by
    intro r hr u hu
    have hdec : ∑ i : Fin kU, (bU.repr ⟨u, hu⟩ i) • (bU i).1 = u := by
      have h1 := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
      rw [Submodule.coe_sum] at h1
      exact h1
    have hu_eq : u = ∑ i : Fin kU, bU.repr ⟨u, hu⟩ i • b (Fin.castAdd kC i) := by
      conv_lhs => rw [← hdec]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Module.Basis.coe_mk]
      exact (Fin.append_left (fun i => (bU i).1) (fun j => (bC j).1) i).symm
    rw [hu_eq, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne]
    · simp
    · intro heq; have := congrArg Fin.val heq; simp at this; omega
  -- Key triple contraction: for ANY r1, r2, r3, define coeff(r1, r2, r3) = ∑ i j l, φ_{r1}(e_i) φ_{r2}(e_j) φ_{r3}(e_l) X(i, j, l)
  let cX (r1 r2 r3 : Fin (kU + kC)) : K3 :=
    ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      b.coord r1 (Pi.single i 1) * b.coord r2 (Pi.single j 1) * b.coord r3 (Pi.single l 1) * X (i, j, l)
  -- Express X(i, j, l) in terms of cX and b!
  have hX_expand : ∀ i j l : Fin d,
      X (i, j, l) = ∑ r1 : Fin (kU + kC), ∑ r2 : Fin (kU + kC), ∑ r3 : Fin (kU + kC),
        cX r1 r2 r3 * (b r1 i * b r2 j * b r3 l) := by
    intro i j l
    -- Completeness: ∑ r, b.coord r (Pi.single a 1) * b r p = if a = p then 1 else 0
    have hcomp : ∀ a p : Fin d,
        ∑ r : Fin (kU + kC), b.coord r (Pi.single a 1) * b r p = if p = a then 1 else 0 := by
      intro a p
      have hsum := congrFun (b.sum_repr (Pi.single (M := fun _ => K3) a 1)) p
      simpa [Pi.single_apply] using hsum
    -- Substitute cX and swap sums!
    simp only [cX]
    calc X (i, j, l)
        = ∑ a : Fin d, ∑ a2 : Fin d, ∑ a3 : Fin d,
            (if i = a then (1 : K3) else 0) * (if j = a2 then 1 else 0) * (if l = a3 then 1 else 0) * X (a, a2, a3) := by
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single j]
                · rw [Finset.sum_eq_single l]
                  · simp
                  · intro a3 _ hne; simp [hne.symm]
                  · intro h; exact absurd (Finset.mem_univ l) h
                · intro a2 _ hne; apply Finset.sum_eq_zero; intro a3 _; simp [hne.symm]
                · intro h; exact absurd (Finset.mem_univ j) h
              · intro a _ hne; apply Finset.sum_eq_zero; intro a2 _; apply Finset.sum_eq_zero; intro a3 _; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
      _ = ∑ a : Fin d, ∑ a2 : Fin d, ∑ a3 : Fin d,
            (∑ r1, b.coord r1 (Pi.single a 1) * b r1 i) *
            (∑ r2, b.coord r2 (Pi.single a2 1) * b r2 j) *
            (∑ r3, b.coord r3 (Pi.single a3 1) * b r3 l) * X (a, a2, a3) := by
              simp_rw [hcomp]
      _ = ∑ r1 : Fin (kU + kC), ∑ r2 : Fin (kU + kC), ∑ r3 : Fin (kU + kC),
            (∑ a : Fin d, ∑ a2 : Fin d, ∑ a3 : Fin d,
              b.coord r1 (Pi.single a 1) * b.coord r2 (Pi.single a2 1) * b.coord r3 (Pi.single a3 1) * X (a, a2, a3)) *
            (b r1 i * b r2 j * b r3 l) := by
              -- Rewrite both 6-fold sums as sums over (Fin d × Fin d × Fin d) × (Fin (kU+kC) × Fin (kU+kC) × Fin (kU+kC))
              let F : (Fin d × Fin d × Fin d) → (Fin (kU + kC) × Fin (kU + kC) × Fin (kU + kC)) → K3 :=
                fun p q => b.coord q.1 (Pi.single p.1 1) * b.coord q.2.1 (Pi.single p.2.1 1) *
                  b.coord q.2.2 (Pi.single p.2.2 1) * X p * (b q.1 i * b q.2.1 j * b q.2.2 l)
              have hlhs : (∑ a : Fin d, ∑ a2 : Fin d, ∑ a3 : Fin d,
                  (∑ r1, b.coord r1 (Pi.single a 1) * b r1 i) *
                  (∑ r2, b.coord r2 (Pi.single a2 1) * b r2 j) *
                  (∑ r3, b.coord r3 (Pi.single a3 1) * b r3 l) * X (a, a2, a3)) =
                  ∑ p : Fin d × Fin d × Fin d, ∑ q : Fin (kU + kC) × Fin (kU + kC) × Fin (kU + kC), F p q := by
                simp only [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
                have h3 : (∑ r1, b.coord r1 (Pi.single a 1) * b r1 i) *
                    (∑ r2, b.coord r2 (Pi.single a2 1) * b r2 j) *
                    (∑ r3, b.coord r3 (Pi.single a3 1) * b r3 l) * X (a, a2, a3) =
                    ∑ r1, ∑ r2, ∑ r3,
                      (b.coord r1 (Pi.single a 1) * b r1 i) *
                      (b.coord r2 (Pi.single a2 1) * b r2 j) *
                      (b.coord r3 (Pi.single a3 1) * b r3 l) * X (a, a2, a3) := by
                  calc (∑ r1, b.coord r1 (Pi.single a 1) * b r1 i) *
                        (∑ r2, b.coord r2 (Pi.single a2 1) * b r2 j) *
                        (∑ r3, b.coord r3 (Pi.single a3 1) * b r3 l) * X (a, a2, a3)
                      = (∑ r1, ∑ r2, (b.coord r1 (Pi.single a 1) * b r1 i) *
                          (b.coord r2 (Pi.single a2 1) * b r2 j)) *
                        (∑ r3, b.coord r3 (Pi.single a3 1) * b r3 l) * X (a, a2, a3) := by
                          congr 2; rw [Finset.sum_mul]
                          exact Finset.sum_congr rfl fun r1 _ => Finset.mul_sum _ _ _
                    _ = (∑ r1, ∑ r2, ∑ r3, (b.coord r1 (Pi.single a 1) * b r1 i) *
                          (b.coord r2 (Pi.single a2 1) * b r2 j) *
                          (b.coord r3 (Pi.single a3 1) * b r3 l)) * X (a, a2, a3) := by
                          congr 1; rw [Finset.sum_mul]
                          refine Finset.sum_congr rfl fun r1 _ => ?_
                          rw [Finset.sum_mul]
                          exact Finset.sum_congr rfl fun r2 _ => Finset.mul_sum _ _ _
                    _ = ∑ r1, ∑ r2, ∑ r3,
                          (b.coord r1 (Pi.single a 1) * b r1 i) *
                          (b.coord r2 (Pi.single a2 1) * b r2 j) *
                          (b.coord r3 (Pi.single a3 1) * b r3 l) * X (a, a2, a3) := by
                          rw [Finset.sum_mul]
                          refine Finset.sum_congr rfl fun r1 _ => ?_
                          rw [Finset.sum_mul]
                          exact Finset.sum_congr rfl fun r2 _ => Finset.sum_mul _ _ _
                rw [h3]
                refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun r3 _ => ?_
                dsimp only [F]; ring
              have hrhs : (∑ r1 : Fin (kU + kC), ∑ r2 : Fin (kU + kC), ∑ r3 : Fin (kU + kC),
                  (∑ a : Fin d, ∑ a2 : Fin d, ∑ a3 : Fin d,
                    b.coord r1 (Pi.single a 1) * b.coord r2 (Pi.single a2 1) * b.coord r3 (Pi.single a3 1) * X (a, a2, a3)) *
                  (b r1 i * b r2 j * b r3 l)) =
                  ∑ q : Fin (kU + kC) × Fin (kU + kC) × Fin (kU + kC), ∑ p : Fin d × Fin d × Fin d, F p q := by
                simp only [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun r3 _ => ?_
                simp_rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
                dsimp only [F]
              rw [hlhs, hrhs, Finset.sum_comm]
  -- Actually even cleaner: prove the 3-step contraction directly without 6-fold sum swapping!
  have h1_kill : ∀ r1 r2 r3 : Fin (kU + kC), kU ≤ r1.1 ∨ kU ≤ r2.1 ∨ kU ≤ r3.1 → cX r1 r2 r3 = 0 := by
    intro r1 r2 r3 hor
    rcases hor with h1 | h2 | h3
    · simp only [cX]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      have h0 := hkill (b.coord r1) (hcoord_kill r1 h1) j l
      have hfact : ∑ i : Fin d, b.coord r1 (Pi.single i 1) * b.coord r2 (Pi.single j 1) *
          b.coord r3 (Pi.single l 1) * X (i, j, l) =
          (b.coord r2 (Pi.single j 1) * b.coord r3 (Pi.single l 1)) *
          (∑ i : Fin d, b.coord r1 (Pi.single i 1) * X (i, j, l)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfact, h0, mul_zero]
    · simp only [cX]
      apply Finset.sum_eq_zero; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      have h0 := hkill (b.coord r2) (hcoord_kill r2 h2) i l
      have hfact : ∑ j : Fin d, b.coord r1 (Pi.single i 1) * b.coord r2 (Pi.single j 1) *
          b.coord r3 (Pi.single l 1) * X (i, j, l) =
          (b.coord r1 (Pi.single i 1) * b.coord r3 (Pi.single l 1)) *
          (∑ j : Fin d, b.coord r2 (Pi.single j 1) * X (j, i, l)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hsym12 i j l]; ring
      rw [hfact, h0, mul_zero]
    · simp only [cX]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      have h0 := hkill (b.coord r3) (hcoord_kill r3 h3) j i
      have hfact : ∑ l : Fin d, b.coord r1 (Pi.single i 1) * b.coord r2 (Pi.single j 1) *
          b.coord r3 (Pi.single l 1) * X (i, j, l) =
          (b.coord r1 (Pi.single i 1) * b.coord r2 (Pi.single j 1)) *
          (∑ l : Fin d, b.coord r3 (Pi.single l 1) * X (l, j, i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [hsym13 i j l]; ring
      rw [hfact, h0, mul_zero]
  constructor
  · intro hUbot
    have hkU0 : kU = 0 := by simp [kU, hUbot]
    ext ⟨i, j, l⟩
    rw [hX_expand i j l]
    apply Finset.sum_eq_zero; intro r1 _
    apply Finset.sum_eq_zero; intro r2 _
    apply Finset.sum_eq_zero; intro r3 _
    rw [h1_kill r1 r2 r3 (Or.inl (by omega)), zero_mul]
  · intro w hwU hwne hdim1
    have hkU1 : kU = 1 := hdim1
    let r0 : Fin (kU + kC) := ⟨0, by omega⟩
    -- Since U has dim 1, b r0 ∈ U is a nonzero multiple of w: b r0 = α • w
    have hbr0_U : b r0 ∈ U := by
      have hr0_eq : r0 = Fin.castAdd kC ⟨0, by omega⟩ := Fin.ext rfl
      have hval : b (Fin.castAdd kC ⟨0, by omega⟩) = (bU ⟨0, by omega⟩).1 := by
        rw [Module.Basis.coe_mk]
        exact Fin.append_left _ _ _
      rw [hr0_eq, hval]; exact (bU ⟨0, by omega⟩).2
    have hspan_w : Submodule.span K3 ({w} : Set (Fin d → K3)) = U := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hwU
      · rw [finrank_span_singleton hwne, hdim1]
    have hbr0_mem : b r0 ∈ Submodule.span K3 ({w} : Set (Fin d → K3)) := hspan_w ▸ hbr0_U
    rw [Submodule.mem_span_singleton] at hbr0_mem
    obtain ⟨α, hα⟩ := hbr0_mem
    refine ⟨cX r0 r0 r0 * α ^ 3, ?_⟩
    ext ⟨i, j, l⟩
    rw [hX_expand i j l]
    rw [Finset.sum_eq_single r0]
    · rw [Finset.sum_eq_single r0]
      · rw [Finset.sum_eq_single r0]
        · simp only [Pi.smul_apply, smul_eq_mul, vecTensor3, ← hα]
          ring
        · intro r3 _ hne
          have hge : kU ≤ r3.1 := by
            have : r3.1 ≠ 0 := fun h => hne (Fin.ext h)
            omega
          rw [h1_kill r0 r0 r3 (Or.inr (Or.inr hge)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ r0) h
      · intro r2 _ hne
        apply Finset.sum_eq_zero; intro r3 _
        have hge : kU ≤ r2.1 := by
          have : r2.1 ≠ 0 := fun h => hne (Fin.ext h)
          omega
        rw [h1_kill r0 r2 r3 (Or.inr (Or.inl hge)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ r0) h
    · intro r1 _ hne
      apply Finset.sum_eq_zero; intro r2 _
      apply Finset.sum_eq_zero; intro r3 _
      have hge : kU ≤ r1.1 := by
        have : r1.1 ≠ 0 := fun h => hne (Fin.ext h)
        omega
      rw [h1_kill r1 r2 r3 (Or.inl hge), zero_mul]
    · intro h; exact absurd (Finset.mem_univ r0) h

/-! ## Part 3: Subspace Transport and Final Induction Proof of Theorem 8.2 -/

/-- Any linear functional vanishing on `U ⊓ V` decomposes as `φ₁ + φ₂` with `φ₁` vanishing on `U`
and `φ₂` vanishing on `V`. -/
theorem linearMap_split_inf {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (U V : Submodule K E) (φ : E →ₗ[K] K) (hkill : ∀ x ∈ U ⊓ V, φ x = 0) :
    ∃ (φ1 φ2 : E →ₗ[K] K), (∀ u ∈ U, φ1 u = 0) ∧ (∀ v ∈ V, φ2 v = 0) ∧ φ = φ1 + φ2 := by
  let UV_in_V : Submodule K V := Submodule.comap V.subtype U
  obtain ⟨C1V, hC1V⟩ := Submodule.exists_isCompl UV_in_V
  let C1 : Submodule K E := C1V.map V.subtype
  have hUC1_disj : Disjoint U C1 := by
    rw [Submodule.disjoint_def]
    intro x hxU hxC1
    rcases Submodule.mem_map.mp hxC1 with ⟨⟨y, hyV⟩, hyC1, rfl⟩
    have hyUV : (⟨y, hyV⟩ : V) ∈ UV_in_V := hxU
    have h0 : (⟨y, hyV⟩ : V) = 0 := hC1V.disjoint.le_bot ⟨hyUV, hyC1⟩
    exact congrArg Subtype.val h0
  have hUC1_sup : U ⊔ C1 = U ⊔ V := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rintro _ ⟨⟨y, hyV⟩, _, rfl⟩
      exact Submodule.mem_sup_right hyV
    · refine sup_le le_sup_left ?_
      intro v hvV
      have hcod := hC1V.codisjoint
      have hv_top : (⟨v, hvV⟩ : V) ∈ UV_in_V ⊔ C1V := by rw [hcod.eq_top]; trivial
      rcases Submodule.mem_sup.mp hv_top with ⟨⟨a, haV⟩, haU, ⟨b, hbV⟩, hbC1, hab⟩
      have hv_eq : v = a + b := (congrArg Subtype.val hab).symm
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left haU)
        (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨⟨b, hbV⟩, hbC1, rfl⟩))
  obtain ⟨C2, hC2⟩ := Submodule.exists_isCompl (U ⊔ V)
  have hcompl : IsCompl U (C1 ⊔ C2) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxU hx12
      rcases Submodule.mem_sup.mp hx12 with ⟨c1, hc1, c2, hc2, rfl⟩
      have hc2_in : c2 ∈ U ⊔ V := by
        rw [← hUC1_sup]
        have : c2 = (c1 + c2) - c1 := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hxU) (Submodule.mem_sup_right hc1)
      have hc2_0 : c2 = 0 := hC2.disjoint.le_bot ⟨hc2_in, hc2⟩
      rw [hc2_0, add_zero] at hxU ⊢
      exact Submodule.disjoint_def.mp hUC1_disj c1 hxU hc1
    · rw [codisjoint_iff, ← sup_assoc, hUC1_sup]
      exact hC2.codisjoint.eq_top
  let eUC : (U × ↥(C1 ⊔ C2)) ≃ₗ[K] E := Submodule.prodEquivOfIsCompl U (C1 ⊔ C2) hcompl
  let p1 : E →ₗ[K] E := (C1 ⊔ C2).subtype.comp ((LinearMap.snd K U ↥(C1 ⊔ C2)).comp eUC.symm.toLinearMap)
  let φ1 : E →ₗ[K] K := φ.comp p1
  let φ2 : E →ₗ[K] K := φ - φ1
  refine ⟨φ1, φ2, ?_, ?_, by ext x; simp [φ2]⟩
  · intro u huU
    have hinv : eUC.symm u = (⟨u, huU⟩, 0) := by
      apply eUC.injective
      rw [eUC.apply_symm_apply]
      change u = u + 0; simp
    simp [φ1, p1, hinv]
  · intro v hvV
    -- Write v = a + b with a ∈ U ⊓ V and b ∈ C1
    have hv_top : (⟨v, hvV⟩ : V) ∈ UV_in_V ⊔ C1V := by rw [hC1V.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨⟨a, haV⟩, haU, ⟨b, hbV⟩, hbC1, hab⟩
    have hv_eq : v = a + b := (congrArg Subtype.val hab).symm
    have hb_in : b ∈ C1 ⊔ C2 := Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨⟨b, hbV⟩, hbC1, rfl⟩)
    have hinv : eUC.symm v = (⟨a, haU⟩, ⟨b, hb_in⟩) := by
      apply eUC.injective
      rw [eUC.apply_symm_apply]
      exact hv_eq
    have hp1v : p1 v = b := by simp [p1, hinv]
    simp only [φ2, LinearMap.sub_apply, φ1, LinearMap.comp_apply, hp1v]
    rw [hv_eq, map_add, hkill a ⟨haU, haV⟩, zero_add, sub_self]

/-- Subspace transport: if `T ⊆ 𝔽₃^d` is a set of distinct nonzero lines whose span `V` has
dimension `d'`, and `T` admits an all-nonzero cubic relation over `K3`, then transporting `T`
along `V ≃ₗ (Fin d' → ZMod 3)` yields a spanning line set `T'` in `𝔽₃^{d'}` of the same size
admitting an all-nonzero cubic relation over `K3`. -/
theorem transport_subspace_cubic_relation {d d' : ℕ}
    (T : Finset (Fin d → ZMod 3))
    (hTne : T.Nonempty) (hTnz : ∀ v ∈ T, v ≠ 0)
    (hTlines : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ s : ZMod 3, u ≠ s • v)
    (hdim : r1 (ZMod 3) T = d')
    (c : T → K3) (hc_ne : ∀ v : T, c v ≠ 0)
    (hc_rel : ∑ v : T, c v • vecTensor3 (emb3 v.1) = 0) :
    ∃ (T' : Finset (Fin d' → ZMod 3)) (c' : T' → K3),
      T'.card = T.card ∧
      IsSpanningLineSet (ZMod 3) T' ∧
      (∀ v : T', c' v ≠ 0) ∧
      ∑ v : T', c' v • vecTensor3 (emb3 v.1) = 0 := by
  classical
  let V : Submodule (ZMod 3) (Fin d → ZMod 3) := Submodule.span (ZMod 3) (T : Set (Fin d → ZMod 3))
  let bV : Module.Basis (Fin d') (ZMod 3) V := Module.finBasisOfFinrankEq (ZMod 3) V hdim
  -- Extend bV.equivFun : V ≃ (Fin d' → ZMod 3) to a linear map L : (Fin d → ZMod 3) → (Fin d' → ZMod 3)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl V
  let eVC : (V × C) ≃ₗ[ZMod 3] (Fin d → ZMod 3) := Submodule.prodEquivOfIsCompl V C hC
  let projV : (Fin d → ZMod 3) →ₗ[ZMod 3] V := (LinearMap.fst (ZMod 3) V C).comp eVC.symm.toLinearMap
  have hprojV : ∀ v : V, projV v.1 = v := by
    intro v
    have hinv : eVC.symm v.1 = (v, 0) := by
      apply eVC.injective
      rw [eVC.apply_symm_apply]
      change v.1 = v.1 + 0; simp
    simp [projV, hinv]
  let L : (Fin d → ZMod 3) →ₗ[ZMod 3] (Fin d' → ZMod 3) := bV.equivFun.toLinearMap.comp projV
  have hL_inj_on_V : ∀ u ∈ V, ∀ v ∈ V, L u = L v → u = v := by
    intro u hu v hv h
    have h1 : bV.equivFun ⟨u, hu⟩ = bV.equivFun ⟨v, hv⟩ := by
      simpa [L, hprojV ⟨u, hu⟩, hprojV ⟨v, hv⟩] using h
    exact congrArg Subtype.val (bV.equivFun.injective h1)
  let T' : Finset (Fin d' → ZMod 3) := T.image L
  have hT'_card : T'.card = T.card := by
    refine Finset.card_image_of_injOn ?_
    intro u hu v hv h
    exact hL_inj_on_V u (Submodule.subset_span hu) v (Submodule.subset_span hv) h
  have hT'_span : IsSpanningLineSet (ZMod 3) T' := by
    refine ⟨hTne.image L, ?_, ?_, ?_⟩
    · intro w hw h0
      rcases Finset.mem_image.mp hw with ⟨v, hvT, rfl⟩
      have hv0 : v = 0 := hL_inj_on_V v (Submodule.subset_span hvT) 0 (Submodule.zero_mem V) (by simpa using h0)
      exact hTnz v hvT hv0
    · intro w1 hw1 w2 hw2 hne s hs
      rcases Finset.mem_image.mp hw1 with ⟨u, huT, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨v, hvT, rfl⟩
      have huv_ne : u ≠ v := fun h => hne (congrArg L h)
      have hL_eq : L u = L (s • v) := by rw [map_smul, hs]
      have hu_eq : u = s • v := hL_inj_on_V u (Submodule.subset_span huT) (s • v)
        (Submodule.smul_mem V s (Submodule.subset_span hvT)) hL_eq
      exact hTlines u huT v hvT huv_ne s hu_eq
    · rw [eq_top_iff]
      intro y _
      let v : V := bV.equivFun.symm y
      have hv_span : v.1 ∈ Submodule.span (ZMod 3) (T : Set (Fin d → ZMod 3)) := v.2
      have hy_eq : y = L v.1 := by
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hprojV v, v,
          LinearEquiv.apply_symm_apply]
      rw [hy_eq]
      have hmem : L v.1 ∈ Submodule.map L (Submodule.span (ZMod 3) (T : Set (Fin d → ZMod 3))) :=
        Submodule.mem_map_of_mem hv_span
      rwa [Submodule.map_span, ← Finset.coe_image] at hmem
  -- Pull back coefficients along the bijection T ≃ T'
  have hbij : ∀ w : T', ∃! v : T, L v.1 = w.1 := by
    intro w
    rcases Finset.mem_image.mp w.2 with ⟨v, hvT, hLv⟩
    refine ⟨⟨v, hvT⟩, hLv, fun u hu => Subtype.ext ?_⟩
    exact hL_inj_on_V u.1 (Submodule.subset_span u.2) v (Submodule.subset_span hvT) (hu.trans hLv.symm)
  let c' : T' → K3 := fun w => c (hbij w).choose
  have hc'_ne : ∀ w : T', c' w ≠ 0 := fun w => hc_ne _
  -- Push the cubic relation forward via the matrix of L
  have hc'_rel : ∑ w : T', c' w • vecTensor3 (emb3 w.1) = 0 := by
    let A : Fin d' → Fin d → K3 := fun i j => algebraMap (ZMod 3) K3 (L (Pi.single j 1) i)
    have hL_emb : ∀ (v : Fin d → ZMod 3) (i : Fin d'),
        emb3 (L v) i = ∑ j : Fin d, A i j * emb3 v j := by
      intro v i
      have hv : v = ∑ j : Fin d, v j • Pi.single (M := fun _ => ZMod 3) j 1 := by
        ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hjr; simp [Pi.single_eq_of_ne hjr.symm]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hLv : L v i = ∑ j : Fin d, L (Pi.single j 1) i * v j := by
        conv_lhs => rw [hv, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp only [emb3, hLv, map_sum, map_mul, A]
    -- Reindex ∑ w : T' to ∑ v : T
    have hreindex : ∑ w : T', c' w • vecTensor3 (emb3 w.1) =
        ∑ v : T, c v • vecTensor3 (emb3 (L v.1)) := by
      symm
      refine Finset.sum_bij (fun v _ => ⟨L v.1, Finset.mem_image_of_mem L v.2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v1 _ v2 _ h
        exact Subtype.ext (hL_inj_on_V v1.1 (Submodule.subset_span v1.2) v2.1 (Submodule.subset_span v2.2) (Subtype.mk.inj h))
      · intro w _
        exact ⟨(hbij w).choose, Finset.mem_univ _, Subtype.ext (hbij w).choose_spec.1⟩
      · intro v _
        have hch : (hbij ⟨L v.1, Finset.mem_image_of_mem L v.2⟩).choose = v :=
          ((hbij ⟨L v.1, Finset.mem_image_of_mem L v.2⟩).choose_spec.2 v rfl).symm
        simp only [c', hch]
    rw [hreindex]
    ext ⟨i1, i2, i3⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3]
    simp_rw [hL_emb]
    have hexpand : ∑ v : T, c v * ((∑ j1, A i1 j1 * emb3 v.1 j1) * (∑ j2, A i2 j2 * emb3 v.1 j2) *
        (∑ j3, A i3 j3 * emb3 v.1 j3)) =
        ∑ p : Fin d × Fin d × Fin d, (A i1 p.1 * A i2 p.2.1 * A i3 p.2.2) *
          (∑ v : T, c v * (emb3 v.1 p.1 * emb3 v.1 p.2.1 * emb3 v.1 p.2.2)) := by
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ v : T,
          c v * ((∑ j1, A i1 j1 * emb3 v.1 j1) * (∑ j2, A i2 j2 * emb3 v.1 j2) *
            (∑ j3, A i3 j3 * emb3 v.1 j3)) =
          ∑ j1 : Fin d, ∑ j2 : Fin d, ∑ j3 : Fin d,
            (A i1 j1 * A i2 j2 * A i3 j3) * (c v * (emb3 v.1 j1 * emb3 v.1 j2 * emb3 v.1 j3)) := by
        intro v
        have h3 : (∑ j1, A i1 j1 * emb3 v.1 j1) * (∑ j2, A i2 j2 * emb3 v.1 j2) *
            (∑ j3, A i3 j3 * emb3 v.1 j3) =
            ∑ j1, ∑ j2, ∑ j3,
              (A i1 j1 * emb3 v.1 j1) * (A i2 j2 * emb3 v.1 j2) * (A i3 j3 * emb3 v.1 j3) := by
          calc (∑ j1, A i1 j1 * emb3 v.1 j1) * (∑ j2, A i2 j2 * emb3 v.1 j2) *
                (∑ j3, A i3 j3 * emb3 v.1 j3)
              = (∑ j1, ∑ j2, (A i1 j1 * emb3 v.1 j1) * (A i2 j2 * emb3 v.1 j2)) *
                (∑ j3, A i3 j3 * emb3 v.1 j3) := by
                  congr 1; rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun j1 _ => Finset.mul_sum _ _ _
            _ = ∑ j1, ∑ j2, ∑ j3,
                  (A i1 j1 * emb3 v.1 j1) * (A i2 j2 * emb3 v.1 j2) * (A i3 j3 * emb3 v.1 j3) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j1 _ => ?_
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun j2 _ => Finset.mul_sum _ _ _
        rw [h3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j3 _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j3 _ => ?_
      rw [← Finset.mul_sum]
    rw [hexpand]
    apply Finset.sum_eq_zero
    intro p _
    have h0 := congrFun hc_rel p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3] at h0
    rw [h0, mul_zero]
  exact ⟨T', c', hT'_card, hT'_span, hc'_ne, hc'_rel⟩

/-- Main induction theorem: any spanning line set `S ⊆ 𝔽₃^d` admitting an all-nonzero cubic
relation over `K3` has `3 * d ≤ S.card`. -/
theorem cubic_relation_card_bound (d : ℕ) :
    ∀ (S : Finset (Fin d → ZMod 3)),
      IsSpanningLineSet (ZMod 3) S →
      (∃ c : S → K3, (∀ v : S, c v ≠ 0) ∧ ∑ v : S, c v • vecTensor3 (emb3 v.1) = 0) →
      3 * d ≤ S.card := by
  induction d using Nat.strong_induction_on with
  | _ d ih_d =>
    -- Inner induction on S.card to handle multi-component sets with a full-rank component
    intro S
    induction hcard_S : S.card using Nat.strong_induction_on generalizing S with
    | _ nS ih_n =>
      intro hS ⟨c, hc_ne, hc_rel⟩
      classical
      by_cases hd0 : d = 0
      · subst hd0; omega
      by_cases hd1 : d = 1
      · subst hd1
        obtain ⟨v0, hv0S⟩ := hS.1
        have hS_eq : S = {v0} := by
          ext v
          simp only [Finset.mem_singleton]
          refine ⟨fun hvS => ?_, fun h => h ▸ hv0S⟩
          by_contra hne
          have hv0_nz : v0 0 ≠ 0 := fun h => hS.2.1 v0 hv0S (funext fun i => by fin_cases i; exact h)
          apply hS.2.2.1 v hvS v0 hv0S hne (v 0 * (v0 0)⁻¹)
          ext i; fin_cases i
          simp [mul_assoc, inv_mul_cancel₀ hv0_nz]
        have h0 := congrFun hc_rel (0, 0, 0)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3] at h0
        rw [Finset.sum_eq_single ⟨v0, hv0S⟩] at h0
        · have hv0_nz : emb3 v0 0 ≠ 0 := by
            intro h
            have : v0 0 = 0 := (algebraMap (ZMod 3) K3).injective (by simpa [emb3] using h)
            exact hS.2.1 v0 hv0S (funext fun i => by fin_cases i; exact this)
          have hcube : emb3 v0 0 * emb3 v0 0 * emb3 v0 0 ≠ 0 := mul_ne_zero (mul_ne_zero hv0_nz hv0_nz) hv0_nz
          exact absurd ((mul_eq_zero.mp h0).resolve_right hcube) (hc_ne ⟨v0, hv0S⟩)
        · intro v _ hne
          exfalso
          have : v.1 ∈ ({v0} : Finset _) := hS_eq ▸ v.2
          exact hne (Subtype.ext (Finset.mem_singleton.mp this))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hd2 : 2 ≤ d := by omega
      -- Partition S.image emb3 into quadratic components
      let SK := S.image emb3
      let comps := quadComps K3 SK
      -- For each component CK ∈ comps, pull back to C = S.filter (fun v => emb3 v ∈ CK)
      let pull (CK : Finset (Fin d → K3)) : Finset (Fin d → ZMod 3) := S.filter (fun v => emb3 v ∈ CK)
      have hpull_rel : ∀ CK ∈ comps,
          ∑ v : pull CK, c ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ • vecTensor3 (emb3 v.1) = 0 := by
        intro CK hCK
        ext ⟨i, j, l⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3]
        -- Fix slot 1 = i: apply quadComps_direct_sum to q(CK) = ∑ v ∈ pull CK, (c v * emb3 v i) • vecTensor2 (emb3 v)
        let q : Finset (Fin d → K3) → (Fin d × Fin d → K3) := fun C =>
          ∑ v ∈ pull C, (if h : v ∈ S then c ⟨v, h⟩ * emb3 v i else 0) • vecTensor2 (emb3 v)
        have hq_mem : ∀ C ∈ comps, q C ∈ Submodule.span K3 (vecTensor2 '' (C : Set (Fin d → K3))) := by
          intro C _
          apply Submodule.sum_mem
          intro v hv
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨emb3 v, (Finset.mem_filter.mp hv).2, rfl⟩)
        have hq_sum : ∑ C ∈ comps, q C = 0 := by
          have hdisj : Set.PairwiseDisjoint (↑comps : Set (Finset (Fin d → K3))) pull := by
            intro C1 h1 C2 h2 hne
            change Disjoint (pull C1) (pull C2)
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            exact Finset.disjoint_left.mp (quadComp_disjoint_of_ne h1 h2 hne)
              (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
          have hbiU : comps.biUnion pull = S := by
            ext v
            simp only [Finset.mem_biUnion, pull, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, hvS, _⟩; exact hvS
            · intro hvS
              have hmemSK : emb3 v ∈ SK := Finset.mem_image_of_mem emb3 hvS
              exact ⟨quadComp K3 SK (emb3 v), Finset.mem_image_of_mem _ hmemSK, hvS, mem_quadComp_self hmemSK⟩
          simp only [q]
          rw [← Finset.sum_biUnion hdisj, hbiU]
          ext ⟨r, t⟩
          have h0 := congrFun hc_rel (i, r, t)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3, vecTensor2] at h0 ⊢
          rw [← Finset.sum_coe_sort S]
          rw [← h0]
          refine Finset.sum_congr rfl fun v _ => by simp [v.2]; ring
        have hqCK := congrFun (quadComps_direct_sum SK q hq_mem hq_sum CK hCK) (j, l)
        simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor2] at hqCK
        rw [← Finset.sum_coe_sort (pull CK)] at hqCK
        rw [← hqCK]
        refine Finset.sum_congr rfl fun v _ => by
          simp [(Finset.mem_filter.mp v.2).1]; ring
      -- Case 1: ≥ 2 quadratic components
      by_cases hmult : 2 ≤ comps.card
      · have hdisj : Set.PairwiseDisjoint (↑comps : Set (Finset (Fin d → K3))) pull := by
          intro C1 h1 C2 h2 hne
          change Disjoint (pull C1) (pull C2)
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact Finset.disjoint_left.mp (quadComp_disjoint_of_ne h1 h2 hne)
            (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
        have hbiU : comps.biUnion pull = S := by
          ext v
          simp only [Finset.mem_biUnion, pull, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hvS, _⟩; exact hvS
          · intro hvS
            have hmemSK : emb3 v ∈ SK := Finset.mem_image_of_mem emb3 hvS
            exact ⟨quadComp K3 SK (emb3 v), Finset.mem_image_of_mem _ hmemSK, hvS, mem_quadComp_self hmemSK⟩
        have hpull_ne : ∀ CK ∈ comps, (pull CK).Nonempty := by
          intro CK hCK
          rcases Finset.mem_image.mp hCK with ⟨x, hxSK, rfl⟩
          rcases Finset.mem_image.mp hxSK with ⟨v, hvS, rfl⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hvS, mem_quadComp_self hxSK⟩⟩
        have hcard_sum : ∑ CK ∈ comps, (pull CK).card = S.card := by
          rw [← Finset.card_biUnion hdisj, hbiU]
        -- If some component has r1 = d, apply inner IH (smaller cardinality!)
        by_cases hfull : ∃ CK ∈ comps, r1 (ZMod 3) (pull CK) = d
        · obtain ⟨CK, hCK, hr1_CK⟩ := hfull
          have hlt_card : (pull CK).card < nS := by
            rw [← hcard_S, ← hcard_sum]
            obtain ⟨CK2, hCK2, hne2⟩ : ∃ CK2 ∈ comps, CK2 ≠ CK := by
              have hcard_er : (comps.erase CK).card ≥ 1 := by
                rw [Finset.card_erase_of_mem hCK]; omega
              obtain ⟨CK2, hmem⟩ := Finset.card_pos.mp (by omega : 0 < (comps.erase CK).card)
              exact ⟨CK2, (Finset.mem_erase.mp hmem).2, (Finset.mem_erase.mp hmem).1⟩
            have hpos2 : 0 < (pull CK2).card := Finset.Nonempty.card_pos (hpull_ne CK2 hCK2)
            have hsum_split : (pull CK).card + (pull CK2).card ≤ ∑ C ∈ comps, (pull C).card := by
              have hsub : ({CK, CK2} : Finset _) ⊆ comps := Finset.insert_subset hCK (Finset.singleton_subset_iff.mpr hCK2)
              have hle := Finset.sum_le_sum_of_subset hsub (f := fun C => (pull C).card)
              rw [Finset.sum_pair hne2.symm] at hle
              exact hle
            omega
          have hspan_CK : IsSpanningLineSet (ZMod 3) (pull CK) := by
            refine ⟨hpull_ne CK hCK, fun v hv => hS.2.1 v (Finset.mem_filter.mp hv).1,
              fun u hu v hv => hS.2.2.1 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1, ?_⟩
            apply Submodule.eq_top_of_finrank_eq
            rw [Module.finrank_fin_fun]; exact hr1_CK
          have hle_CK := ih_n (pull CK).card hlt_card (pull CK) rfl hspan_CK
            ⟨fun v => c ⟨v.1, (Finset.mem_filter.mp v.2).1⟩, fun v => hc_ne _, hpull_rel CK hCK⟩
          exact hle_CK.trans (by rw [← hcard_S]; exact Finset.card_le_card (Finset.filter_subset _ _))
        · push Not at hfull
          have hcomp_bd : ∀ CK ∈ comps, 3 * r1 (ZMod 3) (pull CK) ≤ (pull CK).card := by
            intro CK hCK
            have hlt_d : r1 (ZMod 3) (pull CK) < d := by
              have hle_d : r1 (ZMod 3) (pull CK) ≤ d := by
                simpa [r1, Module.finrank_fin_fun] using Submodule.finrank_le (Submodule.span (ZMod 3) ((pull CK : Finset _) : Set (Fin d → ZMod 3)))
              exact lt_of_le_of_ne hle_d (hfull CK hCK)
            obtain ⟨T', c', hT'card, hT'span, hc'ne, hc'rel⟩ :=
              transport_subspace_cubic_relation (pull CK) (hpull_ne CK hCK)
                (fun v hv => hS.2.1 v (Finset.mem_filter.mp hv).1)
                (fun u hu v hv => hS.2.2.1 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
                rfl (fun v => c ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) (fun v => hc_ne _) (hpull_rel CK hCK)
            rw [← hT'card]
            exact ih_d (r1 (ZMod 3) (pull CK)) hlt_d T' hT'span ⟨c', hc'ne, hc'rel⟩
          have hsum_r1 : d ≤ ∑ CK ∈ comps, r1 (ZMod 3) (pull CK) := by
            have hsup : (⨆ CK ∈ comps, Submodule.span (ZMod 3) ((pull CK : Finset _) : Set (Fin d → ZMod 3))) = ⊤ := by
              rw [eq_top_iff, ← hS.2.2.2, Submodule.span_le]
              intro v hvS
              have hmem : v ∈ comps.biUnion pull := hbiU.symm ▸ hvS
              rcases Finset.mem_biUnion.mp hmem with ⟨CK, hCK, hvCK⟩
              exact Submodule.mem_iSup_of_mem CK (Submodule.mem_iSup_of_mem hCK (Submodule.subset_span hvCK))
            have hsubadd : ∀ F : Finset (Finset (Fin d → K3)),
                Module.finrank (ZMod 3) ↥(⨆ CK ∈ F, Submodule.span (ZMod 3) ((pull CK : Finset _) : Set (Fin d → ZMod 3))) ≤
                  ∑ CK ∈ F, r1 (ZMod 3) (pull CK) := by
              intro F
              induction F using Finset.induction_on with
              | empty =>
                have hbot : (⨆ CK ∈ (∅ : Finset (Finset (Fin d → K3))),
                    Submodule.span (ZMod 3) ((pull CK : Finset _) : Set (Fin d → ZMod 3))) = ⊥ := by simp
                rw [hbot, finrank_bot]
                simp
              | @insert a s ha ih =>
                rw [Finset.iSup_insert, Finset.sum_insert ha]
                let Ma : Submodule (ZMod 3) (Fin d → ZMod 3) :=
                  Submodule.span (ZMod 3) ((pull a : Finset _) : Set (Fin d → ZMod 3))
                let Ms : Submodule (ZMod 3) (Fin d → ZMod 3) :=
                  ⨆ CK ∈ s, Submodule.span (ZMod 3) ((pull CK : Finset _) : Set (Fin d → ZMod 3))
                have h1 := Submodule.finrank_sup_add_finrank_inf_eq Ma Ms
                change Module.finrank (ZMod 3) ↥(Ma ⊔ Ms) ≤ Module.finrank (ZMod 3) ↥Ma + ∑ CK ∈ s, r1 (ZMod 3) (pull CK)
                have ih' : Module.finrank (ZMod 3) ↥Ms ≤ ∑ CK ∈ s, r1 (ZMod 3) (pull CK) := ih
                omega
            have h1 := hsubadd comps
            rw [hsup, finrank_top, Module.finrank_fin_fun] at h1
            exact h1
          calc 3 * d ≤ 3 * ∑ CK ∈ comps, r1 (ZMod 3) (pull CK) := Nat.mul_le_mul_left 3 hsum_r1
            _ = ∑ CK ∈ comps, 3 * r1 (ZMod 3) (pull CK) := Finset.mul_sum _ _ _
            _ ≤ ∑ CK ∈ comps, (pull CK).card := Finset.sum_le_sum hcomp_bd
            _ = nS := hcard_sum.trans hcard_S
      · have hconn : IsQuadConnected K3 SK := by
          obtain ⟨v0, hv0S⟩ := hS.1
          have hv0SK : emb3 v0 ∈ SK := Finset.mem_image_of_mem emb3 hv0S
          have hcard1 : comps.card = 1 := by
            have hpos : 0 < comps.card := Finset.card_pos.mpr ⟨quadComp K3 SK (emb3 v0), Finset.mem_image_of_mem _ hv0SK⟩
            omega
          obtain ⟨C0, hC0_eq⟩ := Finset.card_eq_one.mp hcard1
          have hC0_mem : C0 ∈ comps := by rw [hC0_eq]; exact Finset.mem_singleton_self C0
          have hC0_SK : C0 = SK := by
            have hbi := quadComps_biUnion SK
            change comps.biUnion id = SK at hbi
            rw [hC0_eq, Finset.singleton_biUnion, id_eq] at hbi
            exact hbi
          rw [← hC0_SK]
          exact quadComp_isQuadConnected hC0_mem
        obtain ⟨hge_3d1, huniq_all⟩ := single_component_card_and_unique hd2 S hS hconn c hc_ne hc_rel
        by_contra hlt_3d
        have hcard_eq : S.card = 3 * d - 1 := by omega
        obtain ⟨hr2_eq, huniq⟩ := huniq_all hcard_eq
        obtain ⟨lam, hlam_ne, hAne, hA_lt, hB_span⟩ := exists_hyperplane_small_A hd2 S hS.2.1 hS.2.2.2 hcard_eq
        set A := S.filter (fun v => lam v ≠ 0)
        set B := S.filter (fun v => lam v = 0)
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_filter]; intro v _ h1 h2; exact h1 h2
        have hAB_union : A ∪ B = S := by
          ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
        have hAB_card : A.card + B.card = S.card := by
          rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
        -- Contracting hc_rel with lam gives quadratic relation on A with all coeffs nonzero -> 2 * r ≤ A.card!
        set r := r1 (ZMod 3) A
        have h2r_le_A : 2 * r ≤ A.card := by
          let AK := A.image emb3
          let cA_all : (Fin d → K3) → K3 := fun x =>
            if h : ∃ v : S, emb3 v.1 = x then c h.choose * algebraMap (ZMod 3) K3 (lam h.choose.1) else 0
          let cA : AK → K3 := fun x => cA_all x.1
          have hcA_at : ∀ v : S, cA_all (emb3 v.1) = c v * algebraMap (ZMod 3) K3 (lam v.1) := by
            intro v
            have hex : ∃ w : S, emb3 w.1 = emb3 v.1 := ⟨v, rfl⟩
            have hch : hex.choose = v := Subtype.ext (emb3_injective hex.choose_spec)
            dsimp only [cA_all]
            rw [dif_pos hex, hch]
          have hcA_ne : ∀ x : AK, cA x ≠ 0 := by
            intro x
            rcases Finset.mem_image.mp x.2 with ⟨v, hvA, hvx⟩
            have hvS : v ∈ S := (Finset.mem_filter.mp hvA).1
            have hlam_nz : lam v ≠ 0 := (Finset.mem_filter.mp hvA).2
            change cA_all x.1 ≠ 0
            rw [← hvx, hcA_at ⟨v, hvS⟩]
            refine mul_ne_zero (hc_ne _) ?_
            intro h0
            exact hlam_nz ((algebraMap (ZMod 3) K3).injective (by simpa using h0))
          have hsum_A0 : ∑ x : AK, cA x • vecTensor2 x.1 = 0 := by
            have hlam_lin : ∀ v : Fin d → ZMod 3,
                algebraMap (ZMod 3) K3 (lam v) = ∑ i : Fin d, algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * emb3 v i := by
              intro v
              have hv : v = ∑ i : Fin d, v i • Pi.single (M := fun _ => ZMod 3) i 1 := by
                ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [Finset.sum_eq_single j]
                · simp
                · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
                · intro h; exact absurd (Finset.mem_univ j) h
              have hl : lam v = ∑ i : Fin d, lam (Pi.single i 1) * v i := by
                conv_lhs => rw [hv, map_sum]
                simp only [map_smul, smul_eq_mul]
                refine Finset.sum_congr rfl fun i _ => mul_comm _ _
              simp only [hl, map_sum, map_mul, emb3]
            have hreidx : ∑ x : AK, cA x • vecTensor2 x.1 =
                ∑ v : S, (c v * algebraMap (ZMod 3) K3 (lam v.1)) • vecTensor2 (emb3 v.1) := by
              have h1 : ∑ x : AK, cA x • vecTensor2 x.1 = ∑ x ∈ AK, cA_all x • vecTensor2 x :=
                Finset.sum_coe_sort AK (fun x => cA_all x • vecTensor2 x)
              rw [h1, Finset.sum_image (fun _ _ _ _ h => emb3_injective h)]
              have h2 : ∑ v ∈ A, cA_all (emb3 v) • vecTensor2 (emb3 v) =
                  ∑ v ∈ S, (if lam v ≠ 0 then cA_all (emb3 v) • vecTensor2 (emb3 v) else 0) := by
                rw [Finset.sum_filter]
              rw [h2, ← Finset.sum_coe_sort S]
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hlv : lam v.1 ≠ 0
              · rw [if_pos hlv, hcA_at v]
              · push Not at hlv
                rw [if_neg (not_not.mpr hlv), hlv, map_zero, mul_zero, zero_smul]
            rw [hreidx]
            ext ⟨j, l⟩
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor2]
            have hexp : ∑ v : S, c v * algebraMap (ZMod 3) K3 (lam v.1) * (emb3 v.1 j * emb3 v.1 l) =
                ∑ v : S, ∑ i : Fin d,
                  c v * (algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * emb3 v.1 i) *
                    (emb3 v.1 j * emb3 v.1 l) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [hlam_lin v.1, Finset.mul_sum, Finset.sum_mul]
            rw [hexp, Finset.sum_comm]
            apply Finset.sum_eq_zero
            intro i _
            have h0 := congrFun hc_rel (i, j, l)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3] at h0
            have hfact : ∑ v : S, c v * (algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * emb3 v.1 i) *
                (emb3 v.1 j * emb3 v.1 l) =
                algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) *
                (∑ v : S, c v * (emb3 v.1 i * emb3 v.1 j * emb3 v.1 l)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
            rw [hfact, h0, mul_zero]
          have hbd := two_mul_finrank_span_le_card_add_finrank_quadToLin AK cA hcA_ne
          rw [hsum_A0] at hbd
          have hlin0 : quadToLin (0 : Fin d × Fin d → K3) = 0 := by ext w i; simp [quadToLin]
          rw [hlin0, LinearMap.range_zero, finrank_bot, add_zero] at hbd
          have hAK_card : AK.card = A.card := Finset.card_image_of_injective A emb3_injective
          have hAK_r1 : Module.finrank K3 (Submodule.span K3 (AK : Set (Fin d → K3))) = r := r1_emb3_eq A
          omega
        have hr_lt_d : r < d := by omega
        -- Step C: Quadratic components of B in H = ker lam
        let BK := B.image emb3
        let compsB := quadComps K3 BK
        let pullB (CK : Finset (Fin d → K3)) : Finset (Fin d → ZMod 3) := B.filter (fun v => emb3 v ∈ CK)
        have hdisjB : Set.PairwiseDisjoint (↑compsB : Set (Finset (Fin d → K3))) pullB := by
          intro C1 h1 C2 h2 hne
          change Disjoint (pullB C1) (pullB C2)
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          exact Finset.disjoint_left.mp (quadComp_disjoint_of_ne h1 h2 hne)
            (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
        have hbiUB : compsB.biUnion pullB = B := by
          ext v
          simp only [Finset.mem_biUnion, pullB, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hvB, _⟩; exact hvB
          · intro hvB
            have hmemBK : emb3 v ∈ BK := Finset.mem_image_of_mem emb3 hvB
            exact ⟨quadComp K3 BK (emb3 v), Finset.mem_image_of_mem _ hmemBK, hvB, mem_quadComp_self hmemBK⟩
        have hpullB_ne : ∀ CK ∈ compsB, (pullB CK).Nonempty := by
          intro CK hCK
          rcases Finset.mem_image.mp hCK with ⟨x, hxBK, rfl⟩
          rcases Finset.mem_image.mp hxBK with ⟨v, hvB, rfl⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hvB, mem_quadComp_self hxBK⟩⟩
        have hpullB_img : ∀ CK ∈ compsB, (pullB CK).image emb3 = CK := by
          intro CK hCK
          ext x
          simp only [Finset.mem_image, pullB, Finset.mem_filter]
          constructor
          · rintro ⟨v, ⟨_, hvCK⟩, rfl⟩; exact hvCK
          · intro hxCK
            rcases Finset.mem_image.mp hCK with ⟨y, _, rfl⟩
            have hxBK : x ∈ BK := quadComp_subset BK y hxCK
            rcases Finset.mem_image.mp hxBK with ⟨v, hvB, rfl⟩
            exact ⟨v, ⟨hvB, hxCK⟩, rfl⟩
        -- Step C1: Contraction of span (vecTensor2 '' SK) by lam gives 2d - 1 ≥ r + r2 B
        have hr2_S_ge : r + r2 K3 BK ≤ r2 K3 SK := by
          let lamK : (Fin d → K3) →ₗ[K3] K3 :=
            { toFun := fun u => ∑ i : Fin d, algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * u i
              map_add' := fun u1 u2 => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun s u => by
                change ∑ i, algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * (s * u i) =
                  s * ∑ i, algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * u i
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
          have hlamK_emb : ∀ v : Fin d → ZMod 3, lamK (emb3 v) = algebraMap (ZMod 3) K3 (lam v) := by
            intro v
            have hv : v = ∑ i : Fin d, v i • Pi.single (M := fun _ => ZMod 3) i 1 := by
              ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
              · intro h; exact absurd (Finset.mem_univ j) h
            have hl : lam v = ∑ i : Fin d, lam (Pi.single i 1) * v i := by
              conv_lhs => rw [hv, map_sum]
              simp only [map_smul, smul_eq_mul]
              refine Finset.sum_congr rfl fun i _ => mul_comm _ _
            simp only [lamK, LinearMap.coe_mk, AddHom.coe_mk, hl, map_sum, map_mul, emb3]
          -- Linear map contractLam : (Fin d × Fin d → K3) →ₗ[K3] (Fin d → K3)
          let contractLam : (Fin d × Fin d → K3) →ₗ[K3] (Fin d → K3) :=
            { toFun := fun q j => ∑ i : Fin d, algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * q (i, j)
              map_add' := fun q1 q2 => by ext j; simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun s q => by
                ext j
                change ∑ i, algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * (s * q (i, j)) =
                  s * ∑ i, algebraMap (ZMod 3) K3 (lam (Pi.single i 1)) * q (i, j)
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
          have hcontract_v : ∀ v : Fin d → ZMod 3,
              contractLam (vecTensor2 (emb3 v)) = algebraMap (ZMod 3) K3 (lam v) • emb3 v := by
            intro v; ext j
            simp only [contractLam, vecTensor2, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
            rw [← hlamK_emb v]
            simp only [lamK, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          let QSK := Submodule.span K3 (vecTensor2 '' (SK : Set (Fin d → K3)))
          let QBK := Submodule.span K3 (vecTensor2 '' (BK : Set (Fin d → K3)))
          let f := contractLam.domRestrict QSK
          have hQBK_le_ker : QBK ≤ Submodule.map QSK.subtype (LinearMap.ker f) := by
            rw [Submodule.span_le]
            rintro _ ⟨x, hxBK, rfl⟩
            rcases Finset.mem_image.mp hxBK with ⟨v, hvB, rfl⟩
            have hvS : v ∈ S := (Finset.mem_filter.mp hvB).1
            have hlam0 : lam v = 0 := (Finset.mem_filter.mp hvB).2
            have hmemQSK : vecTensor2 (emb3 v) ∈ QSK :=
              Submodule.subset_span ⟨emb3 v, Finset.mem_image_of_mem emb3 hvS, rfl⟩
            refine Submodule.mem_map.mpr ⟨⟨vecTensor2 (emb3 v), hmemQSK⟩, ?_, rfl⟩
            change contractLam (vecTensor2 (emb3 v)) = 0
            rw [hcontract_v v, hlam0, map_zero, zero_smul]
          have hWK_le_range : Submodule.span K3 ((A.image emb3 : Finset _) : Set (Fin d → K3)) ≤ LinearMap.range f := by
            rw [Submodule.span_le]
            rintro _ hvAK
            rcases Finset.mem_image.mp hvAK with ⟨v, hvA, rfl⟩
            have hvS : v ∈ S := (Finset.mem_filter.mp hvA).1
            have hlam_nz : lam v ≠ 0 := (Finset.mem_filter.mp hvA).2
            have hlamK_nz : algebraMap (ZMod 3) K3 (lam v) ≠ 0 := fun h0 =>
              hlam_nz ((algebraMap (ZMod 3) K3).injective (by simpa using h0))
            have hmemQSK : (algebraMap (ZMod 3) K3 (lam v))⁻¹ • vecTensor2 (emb3 v) ∈ QSK :=
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨emb3 v, Finset.mem_image_of_mem emb3 hvS, rfl⟩)
            refine ⟨⟨_, hmemQSK⟩, ?_⟩
            change contractLam ((algebraMap (ZMod 3) K3 (lam v))⁻¹ • vecTensor2 (emb3 v)) = emb3 v
            rw [map_smul, hcontract_v v, smul_smul, inv_mul_cancel₀ hlamK_nz, one_smul]
          have hrn := LinearMap.finrank_range_add_finrank_ker f
          have h1 : r ≤ Module.finrank K3 (LinearMap.range f) := by
            change r1 (ZMod 3) A ≤ _
            rw [← r1_emb3_eq A]
            exact Submodule.finrank_mono hWK_le_range
          have h2 : r2 K3 BK ≤ Module.finrank K3 (LinearMap.ker f) := by
            have hle := Submodule.finrank_mono hQBK_le_ker
            have hmap_eq : Module.finrank K3 (Submodule.map QSK.subtype (LinearMap.ker f)) =
                Module.finrank K3 (LinearMap.ker f) :=
              Submodule.finrank_map_subtype_eq QSK (LinearMap.ker f)
            rwa [hmap_eq] at hle
          change r + r2 K3 BK ≤ Module.finrank K3 QSK
          omega
        -- Direct sum of r2 over compsB: ∑ CK ∈ compsB, r2 K3 CK ≤ r2 K3 BK
        have hr2_B_ge : ∑ CK ∈ compsB, (2 * r1 (ZMod 3) (pullB CK) - 1) ≤ r2 K3 BK := by
          let QCK (CK : compsB) : Submodule K3 (Fin d × Fin d → K3) :=
            Submodule.span K3 (vecTensor2 '' (CK.1 : Set (Fin d → K3)))
          let sumQ : (∀ CK : compsB, QCK CK) →ₗ[K3] Submodule.span K3 (vecTensor2 '' (BK : Set (Fin d → K3))) :=
            { toFun := fun f => ⟨∑ CK : compsB, (f CK).1, Submodule.sum_mem _ fun CK _ => by
                have hsub : CK.1 ⊆ BK := by
                  rcases Finset.mem_image.mp CK.2 with ⟨y, _, hCy⟩
                  rw [← hCy]; exact quadComp_subset BK y
                exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) (f CK).2⟩
              map_add' := fun f1 f2 => Subtype.ext (by simp [Finset.sum_add_distrib])
              map_smul' := fun s f => Subtype.ext (by simp [Finset.smul_sum]) }
          have hsumQ_inj : Function.Injective sumQ := by
            rw [injective_iff_map_eq_zero]
            intro f hf
            have hsum0 : ∑ CK ∈ compsB, (if h : CK ∈ compsB then (f ⟨CK, h⟩).1 else 0) = 0 := by
              have h1 : ∑ CK : compsB, (f CK).1 = 0 := congrArg Subtype.val hf
              rw [← Finset.sum_coe_sort compsB]
              simpa [dite_eq_left] using h1
            have hq0 := quadComps_direct_sum BK (fun CK => if h : CK ∈ compsB then (f ⟨CK, h⟩).1 else 0)
              (fun CK hCK => by rw [dif_pos hCK]; exact (f ⟨CK, hCK⟩).2) hsum0
            funext CK
            apply Subtype.ext
            have h1 := hq0 CK.1 CK.2
            rwa [dif_pos CK.2] at h1
          have hfin_sum : ∑ CK ∈ compsB, r2 K3 CK ≤ r2 K3 BK := by
            have hle := LinearMap.finrank_le_finrank_of_injective hsumQ_inj
            rw [Module.finrank_pi_fintype] at hle
            have hcoe : ∑ CK : compsB, Module.finrank K3 (QCK CK) = ∑ CK ∈ compsB, r2 K3 CK :=
              Finset.sum_coe_sort compsB (fun CK => r2 K3 CK)
            rw [hcoe] at hle
            exact hle
          refine (Finset.sum_le_sum fun CK hCK => ?_).trans hfin_sum
          have hne0_CK : ∀ x ∈ CK, x ≠ 0 := by
            intro x hx
            rw [← hpullB_img CK hCK] at hx
            rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
            exact emb3_ne_zero (hS.2.1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1)
          have hconn_CK : IsQuadConnected K3 CK := quadComp_isQuadConnected hCK
          have hbd_CK := cubic_count_connected CK hne0_CK hconn_CK
          have hr1_CK : r1 K3 CK = r1 (ZMod 3) (pullB CK) := by
            have h1 := r1_emb3_eq (pullB CK)
            rw [hpullB_img CK hCK] at h1
            exact h1
          rwa [hr1_CK] at hbd_CK
        -- Define e = (∑ CK ∈ compsB, r1 (pullB CK)) - (d - 1)
        let H := LinearMap.ker lam
        have hH_dim : Module.finrank (ZMod 3) H = d - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker lam
          have hrange1 : Module.finrank (ZMod 3) (LinearMap.range lam) = 1 := by
            have htop : LinearMap.range lam = ⊤ := by
              apply Submodule.eq_top_of_finrank_eq
              have hle1 : Module.finrank (ZMod 3) (LinearMap.range lam) ≤ 1 := by
                simpa using Submodule.finrank_le (LinearMap.range lam)
              have hpos : 0 < Module.finrank (ZMod 3) (LinearMap.range lam) := by
                obtain ⟨vA, hvA⟩ := hAne
                have hlamA : lam vA ≠ 0 := (Finset.mem_filter.mp hvA).2
                have hli : LinearIndependent (ZMod 3) (fun _ : Fin 1 => (⟨lam vA, ⟨vA, rfl⟩⟩ : LinearMap.range lam)) := by
                  rw [Fintype.linearIndependent_iff]
                  intro g hg i
                  have hg' : g 0 • (⟨lam vA, ⟨vA, rfl⟩⟩ : LinearMap.range lam) = 0 := by simpa using hg
                  have hg0 : g 0 = 0 := (smul_eq_zero.mp (congrArg Subtype.val hg')).resolve_right hlamA
                  fin_cases i; exact hg0
                have h1 : 1 ≤ Module.finrank (ZMod 3) (LinearMap.range lam) := by simpa using hli.fintype_card_le_finrank
                omega
              rw [Module.finrank_self]; omega
            rw [htop, finrank_top, Module.finrank_self]
          rw [hrange1, Module.finrank_fin_fun] at hrn
          change Module.finrank (ZMod 3) (LinearMap.ker lam) = d - 1
          omega
        -- Summation map ∑ : (∀ CK : compsB, V_CK) →ₗ[ZMod 3] H is surjective!
        let Vsub (CK : compsB) : Submodule (ZMod 3) (Fin d → ZMod 3) :=
          Submodule.span (ZMod 3) ((pullB CK.1 : Finset _) : Set (Fin d → ZMod 3))
        let sumV : (∀ CK : compsB, Vsub CK) →ₗ[ZMod 3] H :=
          { toFun := fun f => ⟨∑ CK : compsB, (f CK).1, Submodule.sum_mem _ fun CK _ => by
              have hle : Vsub CK ≤ H := by
                rw [Submodule.span_le]; intro v hv
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
              exact hle (f CK).2⟩
            map_add' := fun f1 f2 => Subtype.ext (by simp [Finset.sum_add_distrib])
            map_smul' := fun s f => Subtype.ext (by simp [Finset.smul_sum]) }
        have hsumV_surj : Function.Surjective sumV := by
          rintro ⟨h, hhH⟩
          have hhB : h ∈ Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3)) := hB_span.symm ▸ hhH
          have hmem_range : (⟨h, hhH⟩ : H) ∈ LinearMap.range sumV := by
            have hle : ∀ x ∈ Submodule.span (ZMod 3) (B : Set (Fin d → ZMod 3)),
                ∀ (hxH : x ∈ H), (⟨x, hxH⟩ : H) ∈ LinearMap.range sumV := by
              intro x hx
              refine Submodule.span_induction ?_ (fun _ => ⟨0, map_zero sumV⟩)
                (fun a b ha hb iha ihb habH => ?_) (fun s a ha iha hsaH => ?_) hx
              · intro v hvB hvH
                have hv_mem : v ∈ compsB.biUnion pullB := hbiUB.symm ▸ hvB
                rcases Finset.mem_biUnion.mp hv_mem with ⟨CK, hCK, hvCK⟩
                refine ⟨fun C => if h : C = ⟨CK, hCK⟩ then ⟨v, h ▸ Submodule.subset_span hvCK⟩ else 0, Subtype.ext ?_⟩
                change ∑ C : compsB, (if h : C = ⟨CK, hCK⟩ then (⟨v, _⟩ : Vsub C) else 0).1 = v
                rw [Finset.sum_eq_single ⟨CK, hCK⟩]
                · simp
                · intro C _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · have haH : a ∈ H := by change a ∈ LinearMap.ker lam; rwa [← hB_span]
                have hbH : b ∈ H := by change b ∈ LinearMap.ker lam; rwa [← hB_span]
                obtain ⟨fa, hfa⟩ := iha haH
                obtain ⟨fb, hfb⟩ := ihb hbH
                exact ⟨fa + fb, by rw [map_add, hfa, hfb]; rfl⟩
              · have haH : a ∈ H := by change a ∈ LinearMap.ker lam; rwa [← hB_span]
                obtain ⟨fa, hfa⟩ := iha haH
                exact ⟨s • fa, by rw [map_smul, hfa]; rfl⟩
            exact hle h hhB hhH
          exact hmem_range
        have hcoe_Vsub : ∑ CK : compsB, Module.finrank (ZMod 3) (Vsub CK) =
            ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK) :=
          Finset.sum_coe_sort compsB (fun CK => r1 (ZMod 3) (pullB CK))
        have hsum_d_ge : d - 1 ≤ ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker sumV
          rw [LinearMap.range_eq_top.mpr hsumV_surj, finrank_top, hH_dim,
              Module.finrank_pi_fintype, hcoe_Vsub] at hrn
          omega
        set e : ℕ := (∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK)) - (d - 1)
        have hker_sumV_dim : Module.finrank (ZMod 3) (LinearMap.ker sumV) = e := by
          have hrn := LinearMap.finrank_range_add_finrank_ker sumV
          rw [LinearMap.range_eq_top.mpr hsumV_surj, finrank_top, hH_dim,
              Module.finrank_pi_fintype, hcoe_Vsub] at hrn
          omega
        have hcB_ge : r - 1 + 2 * e ≤ compsB.card := by
          have hsum_2d : 2 * (∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK)) - compsB.card ≤
              ∑ CK ∈ compsB, (2 * r1 (ZMod 3) (pullB CK) - 1) := by
            have h1 : ∀ CK ∈ compsB, 1 ≤ r1 (ZMod 3) (pullB CK) := by
              intro CK hCK
              obtain ⟨v, hv⟩ := hpullB_ne CK hCK
              have hv_nz : v ≠ 0 := hS.2.1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
              have hle : Submodule.span (ZMod 3) ({v} : Set _) ≤ Submodule.span (ZMod 3) ((pullB CK : Finset _) : Set _) :=
                Submodule.span_mono (Set.singleton_subset_iff.mpr hv)
              have h1 := Submodule.finrank_mono hle
              rw [finrank_span_singleton hv_nz] at h1
              exact h1
            have hadd : (∑ CK ∈ compsB, (2 * r1 (ZMod 3) (pullB CK) - 1)) + compsB.card =
                2 * ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK) := by
              have h1' : ∑ CK ∈ compsB, ((2 * r1 (ZMod 3) (pullB CK) - 1) + 1) =
                  ∑ CK ∈ compsB, 2 * r1 (ZMod 3) (pullB CK) := by
                refine Finset.sum_congr rfl fun CK hCK => ?_
                have := h1 CK hCK; omega
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at h1'
              exact h1'
            omega
          have hr2_SK_eq : r2 K3 SK = 2 * d - 1 := hr2_eq
          have he_def : e = (∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK)) - (d - 1) := rfl
          have hcB_le_sum : compsB.card ≤ ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK) := by
            calc compsB.card = ∑ _CK ∈ compsB, 1 := by simp
              _ ≤ ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK) := Finset.sum_le_sum fun CK hCK => by
                  obtain ⟨v, hv⟩ := hpullB_ne CK hCK
                  have hv_nz := hS.2.1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
                  have hle : Submodule.span (ZMod 3) ({v} : Set _) ≤
                      Submodule.span (ZMod 3) ((pullB CK : Finset _) : Set _) :=
                    Submodule.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hv))
                  have h1 := Submodule.finrank_mono hle
                  rw [finrank_span_singleton hv_nz] at h1
                  exact h1
          have hd1 : 1 ≤ d := by omega
          have hr1 : 1 ≤ r := by
            obtain ⟨vA, hvA⟩ := hAne
            have hv_nz := hS.2.1 vA (Finset.mem_filter.mp hvA).1
            have hle : Submodule.span (ZMod 3) ({vA} : Set _) ≤
                Submodule.span (ZMod 3) (A : Set (Fin d → ZMod 3)) :=
              Submodule.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hvA))
            have h1 := Submodule.finrank_mono hle
            rw [finrank_span_singleton hv_nz] at h1
            exact h1
          omega
        -- Step C2: For each CK ∈ compsB, X_CK = ∑ v ∈ pullB CK, c v • vecTensor3 (emb3 v) ≠ 0
        -- and lies in (V_CK ∩ W)^{⊗ 3}!
        let W : Submodule (ZMod 3) (Fin d → ZMod 3) := Submodule.span (ZMod 3) (A : Set (Fin d → ZMod 3))
        let WK : Submodule K3 (Fin d → K3) := Submodule.span K3 ((A.image emb3 : Finset _) : Set (Fin d → K3))
        let Xof (CK : Finset (Fin d → K3)) : Fin d × Fin d × Fin d → K3 :=
          ∑ v : pullB CK, c ⟨v.1, (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).1⟩ • vecTensor3 (emb3 v.1)
        have hX_ne : ∀ CK ∈ compsB, Xof CK ≠ 0 := by
          intro CK hCK hX0
          let a : S → K3 := fun v => if v.1 ∈ pullB CK then c v else 0
          have ha_rel : ∑ v : S, a v • vecTensor3 (emb3 v.1) = 0 := by
            rw [← hX0]
            refine Finset.sum_bij_ne_zero (fun v _ hv => ⟨v.1, by
              by_contra hn; exact hv (by simp [a, hn])⟩) ?_ ?_ ?_ ?_
            · intro _ _ _; exact Finset.mem_univ _
            · intro v1 _ _ v2 _ _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro v _ hv
              have hvS : v.1 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).1
              exact ⟨⟨v.1, hvS⟩, Finset.mem_univ _, by simpa [a, v.2] using hv, Subtype.ext rfl⟩
            · intro v _ hv
              have hvP : v.1 ∈ pullB CK := by by_contra hn; exact hv (by simp [a, hn])
              simp [a, hvP]
          obtain ⟨μ, hμ⟩ := huniq a ha_rel
          obtain ⟨vA, hvA⟩ := hAne
          have hvAS : vA ∈ S := (Finset.mem_filter.mp hvA).1
          have hvA_notP : vA ∉ pullB CK := fun h =>
            (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          have hμ0 : μ = 0 := by
            have h1 := hμ ⟨vA, hvAS⟩
            simp only [a, hvA_notP, ↓reduceIte] at h1
            exact (mul_eq_zero.mp h1.symm).resolve_right (hc_ne ⟨vA, hvAS⟩)
          obtain ⟨vB, hvBP⟩ := hpullB_ne CK hCK
          have hvBS : vB ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hvBP).1).1
          have h2 := hμ ⟨vB, hvBS⟩
          simp only [a, hvBP, ↓reduceIte, hμ0, zero_mul] at h2
          exact hc_ne ⟨vB, hvBS⟩ h2
        -- For each CK ∈ compsB, Xof CK is killed in slot 1 by every φ vanishing on (Vsub_K CK) ⊓ WK
        have hX_kill : ∀ CK (hCK : CK ∈ compsB),
            ∀ φ : (Fin d → K3) →ₗ[K3] K3,
              (∀ u ∈ Submodule.span K3 (CK : Set (Fin d → K3)) ⊓ WK, φ u = 0) →
              ∀ j l : Fin d, ∑ i : Fin d, φ (Pi.single i 1) * Xof CK (i, j, l) = 0 := by
          intro CK hCK φ hφ_inf j l
          obtain ⟨φ1, φ2, hφ1_CK, hφ2_WK, hφ_eq⟩ :=
            linearMap_split_inf (Submodule.span K3 (CK : Set (Fin d → K3))) WK φ hφ_inf
          -- Helper: ∑ i, ψ(e_i) * Xof CK (i, j, l) = ∑ v : pullB CK, c v * ψ(emb3 v) * emb3 v j * emb3 v l
          have hcontract_X : ∀ ψ : (Fin d → K3) →ₗ[K3] K3,
              ∑ i : Fin d, ψ (Pi.single i 1) * Xof CK (i, j, l) =
              ∑ v : pullB CK, (c ⟨v.1, (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).1⟩ * ψ (emb3 v.1)) *
                (emb3 v.1 j * emb3 v.1 l) := by
            intro ψ
            simp only [Xof, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecTensor3, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hψv : ψ (emb3 v.1) = ∑ i : Fin d, emb3 v.1 i * ψ (Pi.single i 1) := by
              have hv : emb3 v.1 = ∑ i : Fin d, emb3 v.1 i • Pi.single (M := fun _ => K3) i 1 := by
                ext p; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [Finset.sum_eq_single p]
                · simp
                · intro i _ hip; simp [Pi.single_eq_of_ne hip.symm]
                · intro h; exact absurd (Finset.mem_univ p) h
              conv_lhs => rw [hv, map_sum]
              simp only [map_smul, smul_eq_mul]
            rw [hψv, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hcontract_X φ, hφ_eq]
          simp only [LinearMap.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          -- Part 1 (φ1 kills CK): zero term by term!
          have hpart1 : ∑ v : pullB CK,
              c ⟨v.1, (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).1⟩ * φ1 (emb3 v.1) *
                (emb3 v.1 j * emb3 v.1 l) = 0 := by
            apply Finset.sum_eq_zero; intro v _
            rw [hφ1_CK (emb3 v.1) (Submodule.subset_span (Finset.mem_filter.mp v.2).2), mul_zero, zero_mul]
          -- Part 2 (φ2 kills WK = span(A.image emb3)): contract full hc_rel by φ2 and apply quadComps_direct_sum on BK!
          have hpart2 : ∑ v : pullB CK,
              c ⟨v.1, (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).1⟩ * φ2 (emb3 v.1) *
                (emb3 v.1 j * emb3 v.1 l) = 0 := by
            let q : Finset (Fin d → K3) → (Fin d × Fin d → K3) := fun C =>
              ∑ v ∈ pullB C, (if h : v ∈ S then c ⟨v, h⟩ * φ2 (emb3 v) else 0) • vecTensor2 (emb3 v)
            have hq_mem : ∀ C ∈ compsB, q C ∈ Submodule.span K3 (vecTensor2 '' (C : Set (Fin d → K3))) := by
              intro C _
              apply Submodule.sum_mem; intro v hv
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨emb3 v, (Finset.mem_filter.mp hv).2, rfl⟩)
            have hq_sum : ∑ C ∈ compsB, q C = 0 := by
              simp only [q]
              rw [← Finset.sum_biUnion hdisjB, hbiUB]
              ext ⟨r1, r2⟩
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor2]
              -- Since φ2 vanishes on A.image emb3, sum over B equals sum over S!
              have hsum_SB : ∑ v ∈ B, (if h : v ∈ S then c ⟨v, h⟩ * φ2 (emb3 v) else 0) * (emb3 v r1 * emb3 v r2) =
                  ∑ v : S, (c v * φ2 (emb3 v.1)) * (emb3 v.1 r1 * emb3 v.1 r2) := by
                let term : (Fin d → ZMod 3) → K3 := fun v =>
                  (if h : v ∈ S then c ⟨v, h⟩ * φ2 (emb3 v) else 0) * (emb3 v r1 * emb3 v r2)
                have hA0 : ∑ v ∈ A, term v = 0 := by
                  apply Finset.sum_eq_zero; intro v hvA
                  dsimp only [term]
                  rw [hφ2_WK (emb3 v) (Submodule.subset_span (Finset.mem_image_of_mem emb3 hvA))]
                  simp
                have hS_eq : ∑ v : S, c v * φ2 (emb3 v.1) * (emb3 v.1 r1 * emb3 v.1 r2) =
                    ∑ v ∈ S, term v := by
                  rw [← Finset.sum_coe_sort S term]
                  refine Finset.sum_congr rfl fun v _ => by simp [term, v.2]
                change ∑ v ∈ B, term v = _
                rw [hS_eq, ← hAB_union, Finset.sum_union hAB_disj, hA0, zero_add]
              rw [hsum_SB]
              -- Expand φ2(emb3 v) = ∑ i, φ2(e_i) * emb3 v i and apply hc_rel!
              have hφ2_exp : ∀ v : S, φ2 (emb3 v.1) = ∑ i : Fin d, φ2 (Pi.single i 1) * emb3 v.1 i := by
                intro v
                have hv : emb3 v.1 = ∑ i : Fin d, emb3 v.1 i • Pi.single (M := fun _ => K3) i 1 := by
                  ext p; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                  rw [Finset.sum_eq_single p]
                  · simp
                  · intro i _ hip; simp [Pi.single_eq_of_ne hip.symm]
                  · intro h; exact absurd (Finset.mem_univ p) h
                conv_lhs => rw [hv, map_sum]
                simp only [map_smul, smul_eq_mul]
                refine Finset.sum_congr rfl fun i _ => mul_comm _ _
              simp_rw [hφ2_exp, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_eq_zero; intro i _
              have h0 := congrFun hc_rel (i, r1, r2)
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor3] at h0
              have hfact : ∑ v : S, c v * (φ2 (Pi.single i 1) * emb3 v.1 i) * (emb3 v.1 r1 * emb3 v.1 r2) =
                  φ2 (Pi.single i 1) * ∑ v : S, c v * (emb3 v.1 i * emb3 v.1 r1 * emb3 v.1 r2) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
              rw [hfact, h0, mul_zero]
            have hqCK := congrFun (quadComps_direct_sum BK q hq_mem hq_sum CK hCK) (j, l)
            simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecTensor2] at hqCK
            rw [← Finset.sum_coe_sort (pullB CK)] at hqCK
            rw [← hqCK]
            refine Finset.sum_congr rfl fun v _ => by
              simp [(Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).1]
          rw [hpart1, hpart2, add_zero]
        -- Helper: finrank_K3 (span_K3 CK ⊓ WK) = finrank_{ZMod 3} (Vsub CK ⊓ W)
        have hinf_dim : ∀ (CK : compsB),
            Module.finrank K3 (Submodule.span K3 (CK.1 : Set (Fin d → K3)) ⊓ WK : Submodule K3 _) =
              Module.finrank (ZMod 3) (Vsub CK ⊓ W : Submodule (ZMod 3) _) := by
          intro CK
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K3 (CK.1 : Set (Fin d → K3))) WK
          have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Vsub CK) W
          have hCK_dim : Module.finrank K3 (Submodule.span K3 (CK.1 : Set (Fin d → K3))) =
              Module.finrank (ZMod 3) (Vsub CK) := by
            rw [← hpullB_img CK.1 CK.2]; exact r1_emb3_eq (pullB CK.1)
          have hWK_dim : Module.finrank K3 WK = Module.finrank (ZMod 3) W := r1_emb3_eq A
          have hsup_dim : Module.finrank K3 (Submodule.span K3 (CK.1 : Set (Fin d → K3)) ⊔ WK : Submodule K3 _) =
              Module.finrank (ZMod 3) (Vsub CK ⊔ W : Submodule (ZMod 3) _) := by
            have hl : (Submodule.span K3 (CK.1 : Set (Fin d → K3)) ⊔ WK) =
                Submodule.span K3 (((pullB CK.1 ∪ A).image emb3 : Finset _) : Set (Fin d → K3)) := by
              rw [Finset.image_union, Finset.coe_union, Submodule.span_union, hpullB_img CK.1 CK.2]
            have hr : (Vsub CK ⊔ W) =
                Submodule.span (ZMod 3) (((pullB CK.1 ∪ A : Finset _) : Set (Fin d → ZMod 3))) := by
              change Submodule.span (ZMod 3) ((pullB CK.1 : Finset _) : Set (Fin d → ZMod 3)) ⊔
                Submodule.span (ZMod 3) (A : Set (Fin d → ZMod 3)) = _
              rw [Finset.coe_union, Submodule.span_union]
            rw [hl, hr]
            exact r1_emb3_eq (pullB CK.1 ∪ A)
          omega
        -- Each u_CK := finrank (Vsub CK ⊓ W) ≥ 1 because Xof CK ≠ 0!
        have hu_pos : ∀ CK : compsB, 1 ≤ Module.finrank (ZMod 3) (Vsub CK ⊓ W : Submodule (ZMod 3) _) := by
          intro CK
          by_contra h0
          have hdim0 : Module.finrank K3 (Submodule.span K3 (CK.1 : Set (Fin d → K3)) ⊓ WK : Submodule K3 _) = 0 := by
            rw [hinf_dim CK]; omega
          have hbot : (Submodule.span K3 (CK.1 : Set (Fin d → K3)) ⊓ WK : Submodule K3 _) = ⊥ :=
            Submodule.finrank_eq_zero.mp hdim0
          have hsym12 : ∀ i j l, Xof CK.1 (i, j, l) = Xof CK.1 (j, i, l) := fun i j l => by
            simp only [Xof, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecTensor3]
            refine Finset.sum_congr rfl fun v _ => by ring
          have hsym13 : ∀ i j l, Xof CK.1 (i, j, l) = Xof CK.1 (l, j, i) := fun i j l => by
            simp only [Xof, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecTensor3]
            refine Finset.sum_congr rfl fun v _ => by ring
          exact hX_ne CK.1 CK.2 ((cubic_tensor_of_slot1_ann (Xof CK.1) hsym12 hsym13 _ (hX_kill CK.1 CK.2)).1 hbot)
        -- Step C3: ∑ u_CK ≤ (r - 1) + e via restricting sumV to Π (Vsub CK ⊓ W) → H ⊓ W!
        have hsum_u_le : ∑ CK : compsB, Module.finrank (ZMod 3) (Vsub CK ⊓ W : Submodule (ZMod 3) _) ≤ (r - 1) + e := by
          let f : (∀ CK : compsB, (Vsub CK ⊓ W : Submodule (ZMod 3) _)) →ₗ[ZMod 3] (Fin d → ZMod 3) :=
            { toFun := fun g => ∑ CK : compsB, (g CK).1
              map_add' := fun g1 g2 => by simp [Finset.sum_add_distrib]
              map_smul' := fun c g => by simp [Finset.smul_sum] }
          have hrange_le' : LinearMap.range f ≤ H ⊓ W := by
            rintro _ ⟨g, rfl⟩
            refine ⟨Submodule.sum_mem H fun CK _ => ?_, Submodule.sum_mem W fun CK _ => (g CK).2.2⟩
            have hVleH : Vsub CK ≤ H := by
              rw [Submodule.span_le]
              intro v hv
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            exact hVleH (g CK).2.1
          have hHW_dim' : Module.finrank (ZMod 3) (H ⊓ W : Submodule (ZMod 3) _) = r - 1 := by
            have hker_W : LinearMap.ker (lam.domRestrict W) = Submodule.comap W.subtype H := by
              ext ⟨x, hx⟩; rfl
            have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker (lam.domRestrict W)) =
                Module.finrank (ZMod 3) (H ⊓ W : Submodule (ZMod 3) _) := by
              rw [hker_W]
              let eWH : Submodule.comap W.subtype H ≃ₗ[ZMod 3] (H ⊓ W : Submodule (ZMod 3) _) :=
                { toFun := fun z => ⟨z.1.1, z.2, z.1.2⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2.1⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              exact LinearEquiv.finrank_eq eWH
            have hrnW := LinearMap.finrank_range_add_finrank_ker (lam.domRestrict W)
            have hrangeW1 : Module.finrank (ZMod 3) (LinearMap.range (lam.domRestrict W)) = 1 := by
              obtain ⟨vA, hvA⟩ := hAne
              have hlamA : lam vA ≠ 0 := (Finset.mem_filter.mp hvA).2
              have hle1 : Module.finrank (ZMod 3) (LinearMap.range (lam.domRestrict W)) ≤ 1 := by
                simpa using Submodule.finrank_le (LinearMap.range (lam.domRestrict W))
              have hli : LinearIndependent (ZMod 3)
                  (fun _ : Fin 1 => (⟨lam vA, ⟨⟨vA, Submodule.subset_span hvA⟩, rfl⟩⟩ : LinearMap.range (lam.domRestrict W))) := by
                rw [Fintype.linearIndependent_iff]
                intro g hg i
                have hg' : g 0 • (⟨lam vA, ⟨⟨vA, Submodule.subset_span hvA⟩, rfl⟩⟩ : LinearMap.range (lam.domRestrict W)) = 0 := by simpa using hg
                have hg0 : g 0 = 0 := (smul_eq_zero.mp (congrArg Subtype.val hg')).resolve_right hlamA
                fin_cases i; exact hg0
              have hge1 : 1 ≤ Module.finrank (ZMod 3) (LinearMap.range (lam.domRestrict W)) := by
                simpa using hli.fintype_card_le_finrank
              omega
            rw [hrangeW1, hker_dim] at hrnW
            change Module.finrank (ZMod 3) (H ⊓ W : Submodule (ZMod 3) _) = Module.finrank (ZMod 3) W - 1
            omega
          have hker_le : Module.finrank (ZMod 3) (LinearMap.ker f) ≤ e := by
            rw [← hker_sumV_dim]
            let embK : LinearMap.ker f →ₗ[ZMod 3] LinearMap.ker sumV :=
              { toFun := fun z => ⟨fun CK => ⟨(z.1 CK).1, (z.1 CK).2.1⟩, Subtype.ext z.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            have hembK_inj : Function.Injective embK := fun a b h => by
              apply Subtype.ext; funext CK; apply Subtype.ext
              exact congrArg (fun u => (u CK).1) (Subtype.mk.inj h)
            exact LinearMap.finrank_le_finrank_of_injective hembK_inj
          have hrn_f := LinearMap.finrank_range_add_finrank_ker f
          rw [Module.finrank_pi_fintype] at hrn_f
          have hrange_le_dim : Module.finrank (ZMod 3) (LinearMap.range f) ≤ r - 1 :=
            (Submodule.finrank_mono hrange_le').trans (le_of_eq hHW_dim')
          omega
        -- Squeeze: r - 1 + 2 * e ≤ compsB.card ≤ ∑ u_CK ≤ r - 1 + e → e = 0, compsB.card = r - 1, ∀ CK, u_CK = 1!
        have hcB_le_u : compsB.card ≤ ∑ CK : compsB, Module.finrank (ZMod 3) (Vsub CK ⊓ W : Submodule (ZMod 3) _) := by
          calc compsB.card = ∑ _CK : compsB, 1 := by simp
            _ ≤ ∑ CK : compsB, Module.finrank (ZMod 3) (Vsub CK ⊓ W : Submodule (ZMod 3) _) :=
                Finset.sum_le_sum fun CK _ => hu_pos CK
        have he0 : e = 0 := by omega
        have hcB_eq : compsB.card = r - 1 := by omega
        have hu_eq1 : ∀ CK : compsB, Module.finrank (ZMod 3) (Vsub CK ⊓ W : Submodule (ZMod 3) _) = 1 := by
          intro CK
          by_contra hne1
          have hge2 : 2 ≤ Module.finrank (ZMod 3) (Vsub CK ⊓ W : Submodule (ZMod 3) _) := by
            have := hu_pos CK; omega
          have hsum_gt : compsB.card < ∑ C : compsB, Module.finrank (ZMod 3) (Vsub C ⊓ W : Submodule (ZMod 3) _) := by
            have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset compsB))
              (f := fun C : compsB => Module.finrank (ZMod 3) (Vsub C ⊓ W : Submodule (ZMod 3) _))
              (a := CK) (Finset.mem_univ CK)
            have h2 : (Finset.univ.erase CK).card ≤
                ∑ C ∈ Finset.univ.erase CK, Module.finrank (ZMod 3) (Vsub C ⊓ W : Submodule (ZMod 3) _) := by
              calc (Finset.univ.erase CK).card = ∑ _C ∈ Finset.univ.erase CK, 1 := by simp
                _ ≤ _ := Finset.sum_le_sum fun C _ => hu_pos C
            have h3 : (Finset.univ.erase CK).card = compsB.card - 1 := by simp
            have hpos_cB : 1 ≤ compsB.card := Finset.card_pos.mpr ⟨CK.1, CK.2⟩
            omega
          omega
        -- Step C4: For each CK with d_CK ≥ 2, |pullB CK| ≥ 3 * d_CK - 1; for d_CK = 1, |pullB CK| ≥ 1 = 3 * d_CK - 2!
        have hcompB_bd : ∀ CK ∈ compsB,
            (if 2 ≤ r1 (ZMod 3) (pullB CK) then 3 * r1 (ZMod 3) (pullB CK) - 1
             else 3 * r1 (ZMod 3) (pullB CK) - 2) ≤ (pullB CK).card := by
          intro CK hCK
          by_cases hdCK : 2 ≤ r1 (ZMod 3) (pullB CK)
          · simp only [hdCK, ↓reduceIte]
            -- Pick prime-field generator w ∈ (Vsub ⟨CK, hCK⟩ ⊓ W) \ {0}
            have hdim1 : Module.finrank (ZMod 3) (Vsub ⟨CK, hCK⟩ ⊓ W : Submodule (ZMod 3) _) = 1 := hu_eq1 ⟨CK, hCK⟩
            have hne_bot : (Vsub ⟨CK, hCK⟩ ⊓ W : Submodule (ZMod 3) _) ≠ ⊥ := by
              intro hbot; rw [hbot, finrank_bot] at hdim1; omega
            obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
            have hwK_mem : emb3 w ∈ Submodule.span K3 (CK : Set (Fin d → K3)) ⊓ WK := by
              constructor
              · rw [← hpullB_img CK hCK]
                have hv_span : w ∈ Submodule.span (ZMod 3) ((pullB CK : Finset _) : Set (Fin d → ZMod 3)) := hw_mem.1
                rw [Finsupp.mem_span_iff_linearCombination] at hv_span
                obtain ⟨l, hl⟩ := hv_span
                rw [Finsupp.linearCombination_apply,
                    Finsupp.sum_fintype l (fun i a => a • (i : Fin d → ZMod 3)) (fun _ => zero_smul _ _)] at hl
                have hfw : emb3 w = ∑ x : pullB CK, algebraMap (ZMod 3) K3 (l x) • emb3 x.1 := by
                  ext j
                  have hj := congrFun hl.symm j
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
                  simpa [emb3, map_sum, map_mul] using congrArg (algebraMap (ZMod 3) K3) hj
                rw [hfw]
                exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
                  (Submodule.subset_span (Finset.mem_image_of_mem emb3 x.2))
              · have hv_span : w ∈ Submodule.span (ZMod 3) (A : Set (Fin d → ZMod 3)) := hw_mem.2
                rw [Finsupp.mem_span_iff_linearCombination] at hv_span
                obtain ⟨l, hl⟩ := hv_span
                rw [Finsupp.linearCombination_apply,
                    Finsupp.sum_fintype l (fun i a => a • (i : Fin d → ZMod 3)) (fun _ => zero_smul _ _)] at hl
                have hfw : emb3 w = ∑ x : A, algebraMap (ZMod 3) K3 (l x) • emb3 x.1 := by
                  ext j
                  have hj := congrFun hl.symm j
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
                  simpa [emb3, map_sum, map_mul] using congrArg (algebraMap (ZMod 3) K3) hj
                rw [hfw]
                exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
                  (Submodule.subset_span (Finset.mem_image_of_mem emb3 x.2))
            have hsym12 : ∀ i j l, Xof CK (i, j, l) = Xof CK (j, i, l) := fun i j l => by
              simp only [Xof, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecTensor3]
              refine Finset.sum_congr rfl fun v _ => by ring
            have hsym13 : ∀ i j l, Xof CK (i, j, l) = Xof CK (l, j, i) := fun i j l => by
              simp only [Xof, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecTensor3]
              refine Finset.sum_congr rfl fun v _ => by ring
            have hdim1K : Module.finrank K3 (Submodule.span K3 (CK : Set (Fin d → K3)) ⊓ WK : Submodule K3 _) = 1 := by
              rw [hinf_dim ⟨CK, hCK⟩, hdim1]
            obtain ⟨γ, hγ⟩ := (cubic_tensor_of_slot1_ann (Xof CK) hsym12 hsym13 _ (hX_kill CK hCK)).2
              (emb3 w) hwK_mem (emb3_ne_zero hw_ne) hdim1K
            have hγ_ne : γ ≠ 0 := by
              intro h0; apply hX_ne CK hCK; rw [hγ, h0, zero_smul]
            -- Show w is not proportional to any v ∈ pullB CK (otherwise subtracting γ w^[3] gives a nonzero proper relation!)
            have hw_fresh : ∀ v ∈ pullB CK, ∀ s : ZMod 3, w ≠ s • v := by
              intro v hvP s hws
              -- Since d_CK ≥ 2, pullB CK has at least 2 elements, so ∃ v' ∈ pullB CK, v' ≠ v
              have hex_v' : ∃ v' ∈ pullB CK, v' ≠ v := by
                by_contra hnone
                push Not at hnone
                have hle : Submodule.span (ZMod 3) ((pullB CK : Finset _) : Set _) ≤ Submodule.span (ZMod 3) ({v} : Set _) := by
                  rw [Submodule.span_le]; intro x hx; rw [hnone x hx]; exact Submodule.subset_span rfl
                have h1 := Submodule.finrank_mono hle
                have hv_nz := hS.2.1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hvP).1).1
                rw [finrank_span_singleton hv_nz] at h1
                change r1 (ZMod 3) (pullB CK) ≤ 1 at h1
                omega
              obtain ⟨v', hv'P, hv'ne⟩ := hex_v'
              -- vecTensor3 (emb3 w) = (algebraMap s)^3 • vecTensor3 (emb3 v)
              have hcube_w : vecTensor3 (emb3 w) = (algebraMap (ZMod 3) K3 s) ^ 3 • vecTensor3 (emb3 v) := by
                ext ⟨i, j, l⟩
                simp only [hws, emb3_smul, vecTensor3, Pi.smul_apply, smul_eq_mul]
                ring
              let a : S → K3 := fun x =>
                if x.1 ∈ pullB CK then
                  c x - (if x.1 = v then γ * (algebraMap (ZMod 3) K3 s) ^ 3 else 0)
                else 0
              have ha_rel : ∑ x : S, a x • vecTensor3 (emb3 x.1) = 0 := by
                have hsum_P : ∑ x : S, a x • vecTensor3 (emb3 x.1) =
                    Xof CK - γ • vecTensor3 (emb3 w) := by
                  rw [hcube_w, smul_smul]
                  -- Split sum over pullB CK
                  have hsub_P : ∑ x : S, a x • vecTensor3 (emb3 x.1) =
                      ∑ x : pullB CK, (c ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1⟩ -
                        (if x.1 = v then γ * (algebraMap (ZMod 3) K3 s) ^ 3 else 0)) • vecTensor3 (emb3 x.1) := by
                    refine Finset.sum_bij_ne_zero (fun x _ hx => ⟨x.1, by
                      by_contra hn; exact hx (by simp [a, hn])⟩) ?_ ?_ ?_ ?_
                    · intro _ _ _; exact Finset.mem_univ _
                    · intro x1 _ _ x2 _ _ h; exact Subtype.ext (Subtype.mk.inj h)
                    · intro x _ hx
                      have hxS := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1
                      exact ⟨⟨x.1, hxS⟩, Finset.mem_univ _, by simpa [a, x.2] using hx, Subtype.ext rfl⟩
                    · intro x _ hx
                      have hxP : x.1 ∈ pullB CK := by by_contra hn; exact hx (by simp [a, hn])
                      simp [a, hxP]
                  rw [hsub_P]
                  simp_rw [sub_smul]
                  rw [Finset.sum_sub_distrib]
                  congr 1
                  rw [Finset.sum_eq_single ⟨v, hvP⟩]
                  · simp
                  · intro x _ hne; have : x.1 ≠ v := fun h => hne (Subtype.ext h); simp [this]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hsum_P, hγ, sub_self]
              obtain ⟨μ, hμ⟩ := huniq a ha_rel
              obtain ⟨vA, hvA⟩ := hAne
              have hvAS := (Finset.mem_filter.mp hvA).1
              have hvA_notP : vA ∉ pullB CK := fun h =>
                (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
              have hμ0 : μ = 0 := by
                have h1 := hμ ⟨vA, hvAS⟩
                simp only [a, hvA_notP, ↓reduceIte] at h1
                exact (mul_eq_zero.mp h1.symm).resolve_right (hc_ne ⟨vA, hvAS⟩)
              have hv'S := (Finset.mem_filter.mp (Finset.mem_filter.mp hv'P).1).1
              have h2 := hμ ⟨v', hv'S⟩
              simp only [a, hv'P, hv'ne, ↓reduceIte, sub_zero, hμ0, zero_mul] at h2
              exact hc_ne ⟨v', hv'S⟩ h2
            -- Apply outer IH to T_aug = insert w (pullB CK) inside Vsub ⟨CK, hCK⟩ (dim = r1 < d)!
            have hw_not_mem : w ∉ pullB CK := fun hwP => hw_fresh w hwP 1 (by simp)
            let Taug := insert w (pullB CK)
            have hr1_aug : r1 (ZMod 3) Taug = r1 (ZMod 3) (pullB CK) := by
              have hspan_eq : Submodule.span (ZMod 3) ((Taug : Finset _) : Set (Fin d → ZMod 3)) =
                  Submodule.span (ZMod 3) ((pullB CK : Finset _) : Set (Fin d → ZMod 3)) := by
                simp only [Taug, Finset.coe_insert]
                apply le_antisymm
                · rw [Submodule.span_le, Set.insert_subset_iff]
                  exact ⟨hw_mem.1, Submodule.subset_span⟩
                · exact Submodule.span_mono (Set.subset_insert _ _)
              change Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ((Taug : Finset _) : Set (Fin d → ZMod 3))) =
                Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ((pullB CK : Finset _) : Set (Fin d → ZMod 3)))
              rw [hspan_eq]
            have hTaug_lines : ∀ u ∈ Taug, ∀ v ∈ Taug, u ≠ v → ∀ s : ZMod 3, u ≠ s • v := by
              intro u hu v hv huv s hus
              rcases Finset.mem_insert.mp hu with rfl | huP
              · rcases Finset.mem_insert.mp hv with rfl | hvP
                · exact huv rfl
                · exact hw_fresh v hvP s hus
              · rcases Finset.mem_insert.mp hv with rfl | hvP
                · by_cases hs0 : s = 0
                  · subst hs0; simp at hus
                    exact hS.2.1 u (Finset.mem_filter.mp (Finset.mem_filter.mp huP).1).1 hus
                  · exact hw_fresh u huP s⁻¹ (by rw [hus, inv_smul_smul₀ hs0])
                · exact hS.2.2.1 u (Finset.mem_filter.mp (Finset.mem_filter.mp huP).1).1
                    v (Finset.mem_filter.mp (Finset.mem_filter.mp hvP).1).1 huv s hus
            let cAug : Taug → K3 := fun x =>
              if h : x.1 ∈ pullB CK then c ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1⟩ else -γ
            have hcAug_ne : ∀ x : Taug, cAug x ≠ 0 := by
              intro x; dsimp only [cAug]
              by_cases h : x.1 ∈ pullB CK
              · simp [h, hc_ne]
              · simp [h, hγ_ne]
            have hcAug_rel : ∑ x : Taug, cAug x • vecTensor3 (emb3 x.1) = 0 := by
              have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset Taug))
                (f := fun x : Taug => cAug x • vecTensor3 (emb3 x.1))
                (a := ⟨w, Finset.mem_insert_self w _⟩) (Finset.mem_univ _)
              rw [← hsplit]
              have hw_term : cAug ⟨w, Finset.mem_insert_self w _⟩ • vecTensor3 (emb3 w) = -(γ • vecTensor3 (emb3 w)) := by
                simp [cAug, hw_not_mem]
              have hrest : ∑ x ∈ (Finset.univ : Finset Taug).erase ⟨w, Finset.mem_insert_self w _⟩,
                  cAug x • vecTensor3 (emb3 x.1) = Xof CK := by
                symm
                refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ?_ ?_ ?_ ?_
                · intro x _
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                  intro h; exact hw_not_mem (Subtype.mk.inj h ▸ x.2)
                · intro x1 _ x2 _ h; exact Subtype.ext (Subtype.mk.inj h)
                · intro y hy
                  rcases Finset.mem_insert.mp y.2 with h | h
                  · exact absurd (Subtype.ext h) (Finset.mem_erase.mp hy).1
                  · exact ⟨⟨y.1, h⟩, Finset.mem_univ _, Subtype.ext rfl⟩
                · intro x _; simp [cAug, x.2]
              rw [hw_term, hrest, hγ, neg_add_cancel]
            have hlt_d : r1 (ZMod 3) (pullB CK) < d := by
              have hleH : Vsub ⟨CK, hCK⟩ ≤ H := by
                rw [Submodule.span_le]; intro v hv
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
              have h1 := Submodule.finrank_mono hleH
              rw [hH_dim] at h1
              change r1 (ZMod 3) (pullB CK) ≤ d - 1 at h1
              omega
            obtain ⟨T', c', hT'card, hT'span, hc'ne, hc'rel⟩ :=
              transport_subspace_cubic_relation Taug ⟨w, Finset.mem_insert_self w _⟩
                (fun v hv => by
                  rcases Finset.mem_insert.mp hv with rfl | hvP
                  · exact hw_ne
                  · exact hS.2.1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hvP).1).1)
                hTaug_lines hr1_aug cAug hcAug_ne hcAug_rel
            have hbd_aug := ih_d (r1 (ZMod 3) (pullB CK)) hlt_d T' hT'span ⟨c', hc'ne, hc'rel⟩
            rw [hT'card, Finset.card_insert_of_notMem hw_not_mem] at hbd_aug
            omega
          · simp only [hdCK, ↓reduceIte]
            have hpos := Finset.Nonempty.card_pos (hpullB_ne CK hCK)
            omega
        -- At least one component has d_CK ≥ 2 since ∑ d_CK = d - 1 > r - 1 = compsB.card!
        have hsum_d_eq : ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK) = d - 1 := by omega
        have hex_ge2 : ∃ CK0 ∈ compsB, 2 ≤ r1 (ZMod 3) (pullB CK0) := by
          by_contra hall
          push Not at hall
          have hle : ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK) ≤ compsB.card := by
            calc ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK)
                ≤ ∑ _CK ∈ compsB, 1 := Finset.sum_le_sum fun CK hCK => by have := hall CK hCK; omega
              _ = compsB.card := by simp
          omega
        obtain ⟨CK0, hCK0, hge2_0⟩ := hex_ge2
        -- Sum the component bounds: B.card ≥ 3 * (d - 1) - 2 * (r - 1) + 1 = 3 * d - 2 * r!
        have hB_card_ge : 3 * d - 2 * r ≤ B.card := by
          have hB_sum : ∑ CK ∈ compsB, (pullB CK).card = B.card := by
            rw [← Finset.card_biUnion hdisjB, hbiUB]
          have hr1_pos : ∀ CK ∈ compsB, 1 ≤ r1 (ZMod 3) (pullB CK) := by
            intro CK hCK
            obtain ⟨v, hv⟩ := hpullB_ne CK hCK
            have hv_nz := hS.2.1 v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
            have hle : Submodule.span (ZMod 3) ({v} : Set _) ≤
                Submodule.span (ZMod 3) ((pullB CK : Finset _) : Set _) :=
              Submodule.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hv))
            have h1 := Submodule.finrank_mono hle
            rw [finrank_span_singleton hv_nz] at h1
            exact h1
          have hsum_lb : (∑ CK ∈ compsB, (3 * r1 (ZMod 3) (pullB CK) - 2)) + 1 ≤ B.card := by
            rw [← hB_sum, ← Finset.add_sum_erase _ _ hCK0, ← Finset.add_sum_erase _ _ hCK0]
            have h0 := hcompB_bd CK0 hCK0
            simp only [hge2_0, ↓reduceIte] at h0
            have hrest : ∑ CK ∈ compsB.erase CK0, (3 * r1 (ZMod 3) (pullB CK) - 2) ≤
                ∑ CK ∈ compsB.erase CK0, (pullB CK).card := by
              refine Finset.sum_le_sum fun CK hCK => ?_
              have hCK' := (Finset.mem_erase.mp hCK).2
              have hbd := hcompB_bd CK hCK'
              split_ifs at hbd <;> omega
            omega
          have hsum_arith : (∑ CK ∈ compsB, (3 * r1 (ZMod 3) (pullB CK) - 2)) + 2 * compsB.card =
              3 * ∑ CK ∈ compsB, r1 (ZMod 3) (pullB CK) := by
            have h1 : ∑ CK ∈ compsB, ((3 * r1 (ZMod 3) (pullB CK) - 2) + 2) =
                ∑ CK ∈ compsB, 3 * r1 (ZMod 3) (pullB CK) := by
              refine Finset.sum_congr rfl fun CK hCK => ?_
              have := hr1_pos CK hCK; omega
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h1
            omega
          have hr_pos : 1 ≤ r := by
            obtain ⟨vA, hvA⟩ := hAne
            have hv_nz := hS.2.1 vA (Finset.mem_filter.mp hvA).1
            have hle : Submodule.span (ZMod 3) ({vA} : Set _) ≤
                Submodule.span (ZMod 3) (A : Set (Fin d → ZMod 3)) :=
              Submodule.span_mono (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hvA))
            have h1 := Submodule.finrank_mono hle
            rw [finrank_span_singleton hv_nz] at h1
            exact h1
          omega
        -- Final contradiction: S.card = A.card + B.card ≥ 2 * r + (3 * d - 2 * r) = 3 * d!
        omega

/-- **Theorem 8.2 (`cub:count:main`).** Any spanning set `S` of distinct lines in `𝔽₃^d`
admitting no isolating homogeneous cubic over `𝔽₃` has cardinality at least `3d`. -/
theorem cubic_separation_bound {d : ℕ} (S : Finset (Fin d → ZMod 3))
    (hS : IsSpanningLineSet (ZMod 3) S)
    (hnosep : HasNoCubicSeparator (ZMod 3) S) :
    3 * d ≤ S.card :=
  cubic_relation_card_bound d S hS (exists_all_nonzero_cubic_relation S hnosep)

end CarlssonTopLength
