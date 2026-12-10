module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PhysicalIntegrals
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem row_potential_interval_integral {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) {η : ℝ} (hη : 0 < η)
    (l r : ℝ) (hle : l ≤ r) (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc l r))
    (hu : ∀ t ∈ Icc l r, 0 ≤ (γ t).im)
    (hi : ∀ t ∈ Ioo l r, 0 < (γ t).im)
    (hd : ∀ t ∈ Ioo l r, HasDerivAt γ (γ' t) t)
    (hn : ∀ t ∈ Ioo l r, η < ‖γ t‖ ∧ η < ‖γ t-1‖)
    (hint : IntervalIntegrable (fun t => (γ' t*(C.y 0 (γ t)-C.y 2 (γ t))).re) volume l r) :
    (∫ t in l..r, (γ' t*(C.y 0 (γ t)-C.y 2 (γ t))).re) =
      C.rowBandPotential η (γ r)-C.rowBandPotential η (γ l) := by
  unfold Curve.rowBandPotential
  exact corrected_potential_interval_integral (f := fun z => C.g 0 z-C.g 2 z)
    (Y := fun z => C.y 0 z-C.y 2 z) (α := -(P.g0/P.n0 : ℝ)) (β := P.h0/P.n0)
    (κ := -((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ)) ((C.g_cont 0).sub (C.g_cont 2)) hη
    (fun _ hz => by simpa only [Complex.ofReal_neg] using C.hasDerivAt_row_difference hz) l r hle γ γ' hc hu hi hd hn hint

theorem column_potential_interval_integral {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) {η : ℝ} (hη : 0 < η)
    (l r : ℝ) (hle : l ≤ r) (γ γ' : ℝ → ℂ) (hc : ContinuousOn γ (Icc l r))
    (hu : ∀ t ∈ Icc l r, 0 ≤ (γ t).im)
    (hi : ∀ t ∈ Ioo l r, 0 < (γ t).im)
    (hd : ∀ t ∈ Ioo l r, HasDerivAt γ (γ' t) t)
    (hn : ∀ t ∈ Ioo l r, η < ‖γ t‖ ∧ η < ‖γ t-1‖)
    (hint : IntervalIntegrable (fun t => (γ' t*(C.y 2 (γ t)-C.y 3 (γ t))).re) volume l r) :
    (∫ t in l..r, (γ' t*(C.y 2 (γ t)-C.y 3 (γ t))).re) =
      C.columnBandPotential η (γ r)-C.columnBandPotential η (γ l) := by
  unfold Curve.columnBandPotential
  exact corrected_potential_interval_integral ((C.g_cont 2).sub (C.g_cont 3)) hη
    (fun _ hz => C.hasDerivAt_column_difference hz) l r hle γ γ' hc hu hi hd hn hint


#print axioms row_potential_interval_integral
#print axioms column_potential_interval_integral
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
