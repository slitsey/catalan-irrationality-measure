module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Diagonal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Geometry

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- The scalar factors in either diagonal gauge are nonzero. -/
theorem gauge_entries_ne_zero {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) :
    (∀ a : Fin 4, outerConstant C j a a ≠ 0) ∧ (∀ a : Fin 4, outer C j z a a ≠ 0) := by
  constructor <;> intro a <;> fin_cases a <;>
    simp [outerConstant, outer, freePhase, Complex.exp_ne_zero]

/-- A normalized forward bound gives the exact real phase for a physical diagonal entry. -/
theorem physical_diagonal_bound {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ)
    (Y : Mat) (L : Mat) (c : ℂ) (hL : L = 1 + single (1 : Fin 4) (0 : Fin 4) c)
    (a : Fin 4) (ha : a ≠ 0) {A : ℝ}
    (hA : ‖outerConstant C j * Y * L * (outer C j z)⁻¹‖ ≤ A) :
    ‖Y a a‖ ≤ A * Real.exp ((P.n0 * j : ℝ) * ((phase C a z).re - C.l a)) := by
  let d : Fin 4 → ℂ := fun a => outerConstant C j a a
  let e : Fin 4 → ℂ := fun a => outer C j z a a
  have hd : ∀ a, d a ≠ 0 := (gauge_entries_ne_zero C j z).1
  have he : ∀ a, e a ≠ 0 := (gauge_entries_ne_zero C j z).2
  have hdM : diagonal d = outerConstant C j := by
    ext r s
    by_cases hrs : r = s
    · subst s; rw [diagonal_apply_eq]
    · simp [d, outerConstant, diagonal_apply, hrs]
  have heM : diagonal e = outer C j z := by
    ext r s
    by_cases hrs : r = s
    · subst s; rw [diagonal_apply_eq]
    · simp [e, outer, diagonal_apply, hrs]
  have hb := diagonal_entry_bound d e hd he Y c a ha (by simpa [hdM, heM, ← hL] using hA)
  have hdn : ‖d a‖ = Real.exp ((P.n0 * j : ℝ) * C.l a) := norm_outerConstant_entry C j a
  have hen : ‖e a‖ = Real.exp ((P.n0 * j : ℝ) * (phase C a z).re) := norm_outer_entry C j z a
  rw [hdn, hen] at hb
  convert hb using 1
  rw [mul_sub, Real.exp_sub]
  ring

/-- A selected normalized inverse-row bound gives the physical inverse diagonal phase. -/
theorem physical_inverse_diagonal_bound {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ)
    (Y : Mat) (L : Mat) (c : ℂ) (hL : L = 1 + single (1 : Fin 4) (0 : Fin 4) c)
    (a : Fin 4) (ha : a ≠ 1) {A : ℝ}
    (hA : ‖(outerConstant C j * Y * L * (outer C j z)⁻¹)⁻¹ a‖ ≤ A) :
    ‖Y⁻¹ a a‖ ≤ A * Real.exp ((P.n0 * j : ℝ) * (C.l a - (phase C a z).re)) := by
  let d : Fin 4 → ℂ := fun a => outerConstant C j a a
  let e : Fin 4 → ℂ := fun a => outer C j z a a
  have hd : ∀ a, d a ≠ 0 := (gauge_entries_ne_zero C j z).1
  have he : ∀ a, e a ≠ 0 := (gauge_entries_ne_zero C j z).2
  have hdM : diagonal d = outerConstant C j := by
    ext r s
    by_cases hrs : r = s
    · subst s; rw [diagonal_apply_eq]
    · simp [d, outerConstant, diagonal_apply, hrs]
  have heM : diagonal e = outer C j z := by
    ext r s
    by_cases hrs : r = s
    · subst s; rw [diagonal_apply_eq]
    · simp [e, outer, diagonal_apply, hrs]
  have hb := inverse_diagonal_entry_bound d e hd he Y c a ha
    (by simpa [hdM, heM, ← hL] using hA)
  have hdn : ‖d a‖ = Real.exp ((P.n0 * j : ℝ) * C.l a) := norm_outerConstant_entry C j a
  have hen : ‖e a‖ = Real.exp ((P.n0 * j : ℝ) * (phase C a z).re) := norm_outer_entry C j z a
  rw [hdn, hen] at hb
  convert hb using 1
  rw [mul_sub, Real.exp_sub]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
