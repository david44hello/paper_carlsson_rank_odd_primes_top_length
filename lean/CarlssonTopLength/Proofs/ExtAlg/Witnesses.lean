-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTopLength.Defs
public import CarlssonTopLength.Proofs.ExtAlg.Basic

@[expose] public section

namespace CarlssonTopLength

/-!
# Concrete Non-Vacuous Witnesses for Algebraic Definitions

Every core definition in `Defs.lean` is tested on an explicit non-degenerate concrete example
to confirm non-vacuity and agreement with ordinary mathematical definitions:
1. `witness_stdVol2`: the standard determinant `e₀* ∧ e₁*` on `ℚ²` is a nonzero volume 2-form.
2. `witness_stdSymp4_nonzero`: the symplectic 2-form `e₀* ∧ e₁* + e₂* ∧ e₃*` on `ℚ⁴` is nonzero.
-/

/-- The standard volume 2-form `e₀* ∧ e₁*` on `Fin 2 → ℚ`. -/
noncomputable def stdVol2 : (Fin 2 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ :=
  wedgeLinearForms (fun i : Fin 2 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) i)

/-- The standard symplectic 2-form `e₀* ∧ e₁* + e₂* ∧ e₃*` on `Fin 4 → ℚ`. -/
noncomputable def stdSymp4 : (Fin 4 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ :=
  wedgeLinearForms
    ![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) (0 : Fin 4),
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) (1 : Fin 4)] +
  wedgeLinearForms
    ![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) (2 : Fin 4),
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) (3 : Fin 4)]

/-- Witness 1: `stdVol2` is nonzero and is a volume 2-form on `ℚ²`. -/
theorem witness_stdVol2 : stdVol2 ≠ 0 ∧ IsVolumeForm stdVol2 := by
  have hne : stdVol2 ≠ 0 := by
    intro h
    have hval := congrArg (fun f => f ![Pi.single 0 1, Pi.single 1 1]) h
    change Matrix.det (Matrix.of (fun i j : Fin 2 =>
        (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) j)
          ((![Pi.single 0 (1 : ℚ), Pi.single 1 1]) i))) = 0 at hval
    rw [Matrix.det_fin_two] at hval
    simp at hval
  exact ⟨hne, hne, _, rfl⟩

/-- Witness 2: `stdSymp4` is nonzero. -/
theorem witness_stdSymp4_nonzero : stdSymp4 ≠ 0 := by
  intro h
  have hval := congrArg (fun f => f ![Pi.single 0 1, Pi.single 1 1]) h
  change Matrix.det (Matrix.of (fun i j : Fin 2 =>
        ((![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) (0 : Fin 4),
            LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) (1 : Fin 4)]) j)
          ((![Pi.single 0 (1 : ℚ), Pi.single 1 1]) i))) +
      Matrix.det (Matrix.of (fun i j : Fin 2 =>
        ((![LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) (2 : Fin 4),
            LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) (3 : Fin 4)]) j)
          ((![Pi.single 0 (1 : ℚ), Pi.single 1 1]) i))) = 0 at hval
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at hval
  simp at hval

end CarlssonTopLength
