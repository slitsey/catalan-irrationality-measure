module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AbsoluteTransport
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem row_potential_path_integral {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) {η : ℝ} (hη : 0 < η)
    (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im)
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hn : ∀ t ∈ Ioo (0 : ℝ) 1, η < ‖γ t‖ ∧ η < ‖γ t-1‖)
    (hint : IntervalIntegrable (fun t => (γ' t*(C.y 0 (γ t)-C.y 2 (γ t))).re) volume 0 1) :
    (∫ t in (0 : ℝ)..1, (γ' t*(C.y 0 (γ t)-C.y 2 (γ t))).re) =
      C.rowBandPotential η (γ 1)-C.rowBandPotential η (γ 0) := by
  unfold Curve.rowBandPotential
  exact corrected_potential_path_integral (f := fun z => C.g 0 z-C.g 2 z)
    (Y := fun z => C.y 0 z-C.y 2 z) (α := -(P.g0/P.n0 : ℝ)) (β := P.h0/P.n0)
    (κ := -((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ)) ((C.g_cont 0).sub (C.g_cont 2)) hη
    (fun _ hz => by simpa only [Complex.ofReal_neg] using C.hasDerivAt_row_difference hz) γ γ' hc hu hi hd hn hint

theorem column_potential_path_integral {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) {η : ℝ} (hη : 0 < η)
    (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im)
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hn : ∀ t ∈ Ioo (0 : ℝ) 1, η < ‖γ t‖ ∧ η < ‖γ t-1‖)
    (hint : IntervalIntegrable (fun t => (γ' t*(C.y 2 (γ t)-C.y 3 (γ t))).re) volume 0 1) :
    (∫ t in (0 : ℝ)..1, (γ' t*(C.y 2 (γ t)-C.y 3 (γ t))).re) =
      C.columnBandPotential η (γ 1)-C.columnBandPotential η (γ 0) := by
  unfold Curve.columnBandPotential
  exact corrected_potential_path_integral ((C.g_cont 2).sub (C.g_cont 3)) hη
    (fun _ hz => C.hasDerivAt_column_difference hz) γ γ' hc hu hi hd hn hint

theorem row_anchor_zero {P : Parameters} (hP : Admissible P)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) {η a : ℝ}
    (ha : a ∈ C.interval 1 ∪ C.interval 7) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hn : η ≤ ‖(a : ℂ)‖) (hn1 : η ≤ ‖(a : ℂ)-1‖) : C.rowBandPotential η a = 0 := by
  rw [C.rowBandPotential_real ha0 ha1 hn hn1]
  exact C.rowPhase_eq_zero_on_bands hP a ha

theorem column_anchor_zero {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) {η b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (hband : b ∈ Icc C.s₁ C.s₂)
    (hn : η ≤ ‖(b : ℂ)‖) (hn1 : η ≤ ‖(b : ℂ)-1‖) : C.columnBandPotential η b = 0 := by
  rw [C.columnBandPotential_real hb hn hn1]
  exact C.colPhase_eq_zero_on_band b hband

#print axioms row_potential_path_integral
#print axioms column_potential_path_integral
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
