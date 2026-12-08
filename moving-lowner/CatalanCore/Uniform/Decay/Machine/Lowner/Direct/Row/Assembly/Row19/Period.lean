module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row19.LeftIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row19.RightIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row19.FamilyIntegral
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19


theorem period_checked : RowPeriod.packedPeriodCheck KernelCache.certifiedFactory packedNumericTest
    ResidualKernel.packedResidualKernel.check data=true :=
  RowPeriod.check_of_parts _ _ _ data period_dimension period_coordinates_checked period_cover_checked
    period_algebra_checked period_wide_algebra_checked period_selection_checked
    left_cache_checked right_cache_checked left_integral_checked right_integral_checked family_integral_checked

#print axioms period_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row19
