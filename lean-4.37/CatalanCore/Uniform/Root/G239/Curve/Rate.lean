module

public import CatalanCore.Uniform.Root.G239.Curve.Period
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyReaches
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Heights
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.GapEstimate
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.BoundBinding

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FinalHeightAssembly

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

/-! all quantities use the same period-selected point and the normalized
primitives in IntegralFields. The bounds remain proof obligations. -/

theorem selectedCurve_rate : 6519.75127*(4 : ℝ)^2 ≤ selectedCurve.rate := by
  exact RateIntegrals.selected_rate_proof

theorem selectedCurve_height₀ :
    height₀ selectedCurve (familyData selectedParameter).w < 265.483*(4 : ℝ) := by
  exact RateIntegrals.family_height_zero selectedParameter selectedCurve rfl rfl

theorem selectedCurve_height_gap :
    height₁ selectedCurve (familyData selectedParameter).w-
      height₀ selectedCurve (familyData selectedParameter).w ≤ -65.6 := by
  exact RateIntegrals.family_height_gap selectedParameter selectedCurve rfl

/-- The curve reaches the required height along the loop. The proof uses the generic
whole-path criterion and the shared node, sheets and height enclosures above. -/
theorem selectedCurve_reaches : selectedCurve.Reaches (265.483*(4 : ℝ)) := by
  exact Compact.G239.family_reaches_of_node_bounds selectedParameter selectedCurve rfl
    selectedCurve_height₀ selectedCurve_height_gap

#print axioms selectedCurve_height₀
#print axioms selectedCurve_rate
#print axioms selectedCurve_reaches

end CatalanCore.Uniform.Root.G239.Curve


