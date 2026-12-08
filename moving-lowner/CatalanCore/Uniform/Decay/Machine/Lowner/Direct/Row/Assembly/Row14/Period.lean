module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row14.LeftIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row14.RightIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row14.FamilyIntegral
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)

theorem period_checked : RowPeriod.packedPeriodCheck KernelCache.certifiedFactory packedNumericTest
    ResidualKernel.packedResidualKernel.check (data s hs)=true :=
  RowPeriod.check_of_parts _ _ _ (data s hs) (period_dimension s hs) (period_coordinates_checked s hs) (period_cover_checked s hs)
    (period_algebra_checked s hs) (period_wide_algebra_checked s hs) (period_selection_checked s hs)
    (left_cache_checked s hs) (right_cache_checked s hs) (left_integral_checked s hs) (right_integral_checked s hs) (family_integral_checked s hs)

#print axioms period_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row14
