module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.LeftIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.RightIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.FamilyIntegral
@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

theorem period_checked : RowPeriod.packedPeriodCheck KernelCache.certifiedFactory packedNumericTest
    ResidualKernel.packedResidualKernel.check (data a ha hb )=true :=
  RowPeriod.check_of_parts _ _ _ (data a ha hb ) (period_dimension a ha hb ) (period_coordinates_checked a ha hb ) (period_cover_checked a ha hb )
    (period_algebra_checked a ha hb ) (period_wide_algebra_checked a ha hb ) (period_selection_checked a ha hb )
    (left_cache_checked a ha hb ) (right_cache_checked a ha hb ) (left_integral_checked a ha hb ) (right_integral_checked a ha hb ) (family_integral_checked a ha hb )

#print axioms period_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
