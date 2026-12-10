module
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.BandPotential
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Heights
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

theorem corrected_potential_interval_integral {f Y : ℂ → ℂ} {α β κ η : ℝ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) (hη : 0 < η)
    (hfd : ∀ z : ℂ, 0 < z.im → HasDerivAt f
      (Y z-(α : ℂ)/Beta.sqUpper z-(β : ℂ)/(z-1)-(κ : ℂ)/z) z)
    (l r : ℝ) (hle : l≤r) (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc l r))
    (hu : ∀ t ∈ Icc l r, 0 ≤ (γ t).im)
    (hi : ∀ t ∈ Ioo l r, 0 < (γ t).im)
    (hd : ∀ t ∈ Ioo l r, HasDerivAt γ (γ' t) t)
    (hn : ∀ t ∈ Ioo l r, η < ‖γ t‖ ∧ η < ‖γ t-1‖)
    (hint : IntervalIntegrable (fun t => (γ' t*Y (γ t)).re) volume l r) :
    (∫ t in l..r, (γ' t*Y (γ t)).re) =
      correctedPotential f α β κ η (γ r)-correctedPotential f α β κ η (γ l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    ((continuous_correctedPotential hf hη).continuousOn.comp hc (fun _ _ => mem_univ _)) _ hint
  intro t ht
  exact hasDerivAt_correctedPotential_line (hd t ht) (hi t ht) hη (hn t ht).1 (hn t ht).2
    (hfd (γ t) (hi t ht))

theorem corrected_potential_path_integral {f Y : ℂ → ℂ} {α β κ η : ℝ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) (hη : 0 < η)
    (hfd : ∀ z : ℂ, 0 < z.im → HasDerivAt f
      (Y z-(α : ℂ)/Beta.sqUpper z-(β : ℂ)/(z-1)-(κ : ℂ)/z) z)
    (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im)
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hn : ∀ t ∈ Ioo (0 : ℝ) 1, η < ‖γ t‖ ∧ η < ‖γ t-1‖)
    (hint : IntervalIntegrable (fun t => (γ' t*Y (γ t)).re) volume 0 1) :
    (∫ t in (0 : ℝ)..1, (γ' t*Y (γ t)).re) =
      correctedPotential f α β κ η (γ 1)-correctedPotential f α β κ η (γ 0) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    ((continuous_correctedPotential hf hη).continuousOn.comp hc (fun _ _ => mem_univ _)) _ hint
  intro t ht
  exact hasDerivAt_correctedPotential_line (hd t ht) (hi t ht) hη (hn t ht).1 (hn t ht).2
    (hfd (γ t) (hi t ht))

theorem height₀_from_potentials {P : Parameters} (hP : Admissible P)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) {η : ℝ} {z : ℂ}
    (hz : 0 ≤ z.im) (hn : η ≤ ‖z‖) (hn1 : η ≤ ‖z-1‖) :
    height₀ C z = (P.n0 : ℝ)*(C.rowBandPotential η z+C.columnBandPotential η z) := by
  have hn0 : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  unfold Curve.rowBandPotential Curve.columnBandPotential correctedPotential height₀
  rw [upperFold_eq hz,regularizedLogNorm_eq hn,regularizedLogNorm_eq hn1,Beta.sqUpper_eq_sq hz]
  simp only [Complex.sub_re,zero_mul,add_zero,Beta.z₂,norm_sub_rev (1 : ℂ) z]
  push_cast
  field_simp [hn0]
  ring

theorem height₀_from_two_potential_integrals {P : Parameters} (hP : Admissible P)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) {η : ℝ} {z r c : ℂ} {IR IC : ℝ}
    (hz : 0 ≤ z.im) (hn : η ≤ ‖z‖) (hn1 : η ≤ ‖z-1‖)
    (hR : IR = C.rowBandPotential η z-C.rowBandPotential η r)
    (hC : IC = C.columnBandPotential η z-C.columnBandPotential η c)
    (hr : C.rowBandPotential η r = 0) (hc : C.columnBandPotential η c = 0) :
    height₀ C z = (P.n0 : ℝ)*(IR+IC) := by
  rw [height₀_from_potentials hP C hz hn hn1]
  rw [hr,sub_zero] at hR
  rw [hc,sub_zero] at hC
  rw [hR,hC]

#print axioms corrected_potential_path_integral
#print axioms height₀_from_potentials
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
