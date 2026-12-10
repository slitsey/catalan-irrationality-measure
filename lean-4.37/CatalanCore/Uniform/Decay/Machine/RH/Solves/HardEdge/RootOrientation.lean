/-
The proof of principal_half_re_pos_iff below is adapted from
TauCeti/Analysis/Complex/Sqrt.lean, sqrt_re_pos_iff / cpow_one_half_re_pos_iff.
Copyright (c) 2026 The Tau Ceti contributors. Apache License 2.0.
No Tau Ceti module is imported.
-/
module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveData

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

theorem principal_half_re_pos_iff (z : ℂ) : 0 < (z ^ (1 / 2 : ℂ)).re ↔ z ∈ Complex.slitPlane := by
  rw [one_div, Complex.cpow_inv_two_re, Real.sqrt_pos, div_pos_iff_of_pos_right (by norm_num),
    Complex.mem_slitPlane_iff_not_le_zero, ← Complex.neg_re_eq_norm]
  have h := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  constructor
  · intro hz heq
    linarith
  · intro hz
    have hlt := lt_of_le_of_ne h hz
    linarith

theorem phaseRoot_reflected {H : ℂ → ℂ} {z : ℂ} (hz : z.im ≠ 0)
    (hH : H (star z) = star (H z)) : phaseRoot H (star z) = star (phaseRoot H z) := by
  have hs : z + 1 ∈ Complex.slitPlane := Or.inr (by simpa using hz)
  have hh : (star z + 1) ^ (1 / 2 : ℂ) = star ((z + 1) ^ (1 / 2 : ℂ)) := by
    simpa only [Complex.star_def, map_add, map_one, map_div₀, map_ofNat] using Complex.conj_cpow (z + 1) (1 / 2 : ℂ) (Complex.slitPlane_arg_ne_pi hs)
  change (star z + 1) ^ (1 / 2 : ℂ) * H (star z) / 4 = star ((z + 1) ^ (1 / 2 : ℂ) * H z / 4)
  rw [hh, hH]
  simp [star_div₀, star_mul']

theorem CurveData.root_re_pos_upper {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {z : ℂ} (hz : z ∈ X.U) (him : 0 < z.im) : 0 < (phaseRoot X.H z).re := by
  have hu := X.upper z hz him
  have he : X.f z ^ (1 / 2 : ℂ) = phaseRoot X.H z :=
    mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hu.2.2.1
  rw [← he]
  exact (principal_half_re_pos_iff _).mpr (Or.inr (ne_of_gt hu.2.1))

/-- Reflection gives the positive phase on either nonreal face of a symmetric subdomain. -/
theorem CurveData.root_re_pos {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {z : ℂ} (hz : z ∈ X.U) (hcz : star z ∈ X.U) (him : z.im ≠ 0) :
    0 < (phaseRoot X.H z).re := by
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have hupper : 0 < (phaseRoot X.H (star z)).re :=
      X.root_re_pos_upper hcz (by simpa [Complex.star_def] using neg_pos.mpr hneg)
    rw [phaseRoot_reflected him (X.coefficient_reflection z hz)] at hupper
    simpa [Complex.star_def] using hupper
  · exact X.root_re_pos_upper hz hpos

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
