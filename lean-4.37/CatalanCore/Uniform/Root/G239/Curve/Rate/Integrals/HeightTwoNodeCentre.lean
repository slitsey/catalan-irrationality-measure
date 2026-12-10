module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightTwoNodeBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightOrdinaryLabel
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightCheck
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootChecks
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootConditions
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

private theorem height_two_input_valid : heightTwoU.valid = true := by
  have hh := heightJoint_checked
  simp only [heightJointCheck,quadraticHeightCheck,Bool.and_eq_true] at hh
  have htwo := hh.1.1.1.1.2
  change (quadraticRootPrepare _ _ _ _ _ heightTwoInput _ _).checked = true at htwo
  simp only [quadraticRootPrepare,Bool.and_eq_true] at htwo
  exact htwo.1.1.1.1

theorem height_two_centre_label : 1 ≤ ‖heightNodeCentre‖ ∧ 1 ≤ ‖heightNodeCentre-1‖ ∧
    ‖inputFunction oneU (1/2)+inputFunction heightTwoU (1/2)+2*nodeYwCentre-
      ((18:ℂ)/232/(heightNodeCentre-1)-(665:ℂ)/232/heightNodeCentre)‖ ≤ 1/200 := by
  have hv : oneU.valid = true := (rootCheck_valid oneRoot_checked).1
  have he := ordinaryNodeLabel_sound unitScale 200 18 665 232
    (nodeListCentre[6]!,nodeListCentre[7]!) (nodeListCentre[8]!,nodeListCentre[9]!)
    oneU heightTwoU heightOrdinaryLabel_checked
  rw [inputFunction_half_point oneU hv rfl,
    inputFunction_half_point heightTwoU height_two_input_valid rfl]
  exact he

#print axioms height_two_centre_label
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
