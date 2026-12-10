module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Joukowski
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LogNorm
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Boundary

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex
open CatalanMeasure.Parametric

namespace Beta

theorem rotated_real_mem_slitPlane {t : ℝ} (ht : t ≠ 0) :
    -I * (t : ℂ) ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  simpa using ht

theorem rotated_sub_mem_slitPlane {x e : ℝ} (hx : x ≠ e) :
    -I * ((x : ℂ) - e) ∈ slitPlane := by
  rw [show (x : ℂ) - e = ((x - e : ℝ) : ℂ) by push_cast; rfl]
  exact rotated_real_mem_slitPlane (sub_ne_zero.mpr hx)

theorem analyticAt_sqUpper_real {x : ℝ} (hm : x ≠ -1) (hp : x ≠ 1) :
    AnalyticAt ℂ sqUpper (x : ℂ) := by
  apply analyticAt_sqUpper
  · exact rotated_sub_mem_slitPlane hp
  · convert rotated_sub_mem_slitPlane hm using 1 <;> norm_num

theorem hasDerivAt_sqUpper_real {x : ℝ} (hm : x ≠ -1) (hp : x ≠ 1) :
    HasDerivAt sqUpper ((x : ℂ) / sqUpper x) (x : ℂ) := by
  apply hasDerivAt_sqUpper
  · exact rotated_sub_mem_slitPlane hp
  · convert rotated_sub_mem_slitPlane hm using 1 <;> norm_num
  · apply sqUpper_ne_zero
    · exact_mod_cast hm
    · exact_mod_cast hp
/-- The derivative of the exterior elementary logarithm. -/
theorem hasDerivAt_real_log_z₂ {x : ℝ} (hm : x ≠ -1) (hp : x ≠ 1) :
    HasDerivAt (fun t : ℝ => Real.log ‖z₂ t‖) (1 / sq (x : ℂ)).re x := by
  have hs := hasDerivAt_sqUpper_real hm hp
  have hn : sqUpper (x : ℂ) ≠ 0 := by
    apply sqUpper_ne_zero
    · exact_mod_cast hm
    · exact_mod_cast hp
  have hd := (hasDerivAt_id (x : ℂ)).add hs
  have hh := hasDerivAt_log_norm hd.comp_ofReal (add_sqUpper_ne_zero (x : ℂ))
  have he : (1 + (x : ℂ) / sqUpper x) / ((x : ℂ) + sqUpper x) = 1 / sqUpper x := by
    field_simp [hn, add_sqUpper_ne_zero (x : ℂ)]
    ring
  change HasDerivAt (fun t : ℝ => Real.log ‖(t : ℂ) + sqUpper t‖)
    ((1 + (x : ℂ) / sqUpper x) / ((x : ℂ) + sqUpper x)).re x at hh
  have hfun : (fun t : ℝ => Real.log ‖(t : ℂ) + sqUpper t‖) =
      (fun t : ℝ => Real.log ‖z₂ t‖) := by
    funext t
    rw [z₂, sqUpper_eq_sq (show 0 ≤ (t : ℂ).im by simp)]
  rw [hfun, he, sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp)] at hh
  exact hh
end Beta

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- Boundary derivatives of all four primitives at ordinary real points. -/
theorem hasDerivAt_real_g {I : Fin 9} {x : ℝ} (hx : x ∈ C.interval I)
    (hm : x ≠ -1) (hzero : x ≠ 0) (hp : x ≠ 1) (k : Fin 4) :
    HasDerivAt (fun t : ℝ => C.g k t) (C.y k x + (![
      (P.g0 / P.n0 : ℝ) / Beta.sq x - (P.h0 / P.n0 : ℝ) / ((x : ℂ) - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / x,
      -((P.g0 / P.n0 : ℝ) / Beta.sq x) - (P.h0 / P.n0 : ℝ) / ((x : ℂ) - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / x,
      0, (P.b0 / P.n0 : ℝ) / (x : ℂ) + (P.q0 / P.n0 : ℝ) / ((x : ℂ) - 1)] : Fin 4 → ℂ) k) x := by
  obtain ⟨F, hF, he⟩ := (C.y_real I x hx hzero k).1
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hzero
  have hpC : (x : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hp
  have hs : Beta.sqUpper (x : ℂ) ≠ 0 := by
    apply Beta.sqUpper_ne_zero
    · exact_mod_cast hm
    · exact_mod_cast hp
  let A : ℂ → ℂ := fun z => (![
    (P.g0 / P.n0 : ℝ) / Beta.sqUpper z - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
    -((P.g0 / P.n0 : ℝ) / Beta.sqUpper z) - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
    0, (P.b0 / P.n0 : ℝ) / z + (P.q0 / P.n0 : ℝ) / (z - 1)] : Fin 4 → ℂ) k
  have ha (c : ℝ) : AnalyticAt ℂ (fun z : ℂ => (c : ℂ) / Beta.sqUpper z) (x : ℂ) :=
    analyticAt_const.mul ((Beta.analyticAt_sqUpper_real hm hp).inv hs)
  have hb (c : ℝ) : AnalyticAt ℂ (fun z : ℂ => (c : ℂ) / (z - 1)) (x : ℂ) :=
    analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hpC)
  have hc (c : ℝ) : AnalyticAt ℂ (fun z : ℂ => (c : ℂ) / z) (x : ℂ) :=
    analyticAt_const.mul (analyticAt_id.inv hxC)
  have hA : AnalyticAt ℂ A (x : ℂ) := by
    fin_cases k
    · exact ((ha _).sub (hb _)).add (hc _)
    · exact ((ha _).neg.sub (hb _)).add (hc _)
    · exact analyticAt_const
    · exact (hc _).add (hb _)
  have hd : HasDerivAt (fun t : ℝ => C.g k t) (F x + A x) x := by
    apply hasDerivAt_real_boundary (C.g_cont k) (hF.add hA)
    filter_upwards [he] with z hz hzim
    simpa [A, hz (le_of_lt hzim), Beta.sqUpper_eq_sq (le_of_lt hzim)] using C.g_deriv k z hzim
  have hFx := he.self_of_nhds (show 0 ≤ (x : ℂ).im by simp)
  simpa [A, ← hFx, Beta.sqUpper_eq_sq (show 0 ≤ (x : ℂ).im by simp)] using hd

end Curve
end CatalanCore.Uniform.Decay.Machine.RH


