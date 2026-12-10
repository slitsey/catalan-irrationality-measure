module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Checks
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Checks
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic

theorem half_inputs_valid : H0.approximation.valid=true ∧ H1.approximation.valid=true ∧
    H2.approximation.valid=true := by
  have getValid (n bases width scale d v k anchor height power approximation inverse bounds)
      (h : unitCheck n bases width scale d v k anchor height power approximation inverse bounds=true) :
      approximation.valid=true := by
    simp only [unitCheck,Bool.and_eq_true] at h
    tauto
  exact ⟨getValid _ _ _ _ _ _ _ _ _ _ _ _ _ H0.checked,
    getValid _ _ _ _ _ _ _ _ _ _ _ _ _ H1.checked,getValid _ _ _ _ _ _ _ _ _ _ _ _ _ H2.checked⟩

#print axioms half_inputs_valid
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
