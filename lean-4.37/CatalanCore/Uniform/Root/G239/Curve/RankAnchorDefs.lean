module
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBranchChoice
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RankAnchors
def rankIndex : Fin 3 → Fin 6 := ![0,1,5]
noncomputable def rankLower : Fin 3 → ℝ := ![(-5620560316725/1099511627777 : ℝ),(-548339789533/1099511627777 : ℝ),(5782392762971/1099511627777 : ℝ)]
noncomputable def rankUpper : Fin 3 → ℝ := ![(-5620558117701/1099511627777 : ℝ),(-548337590509/1099511627777 : ℝ),(5782394961995/1099511627777 : ℝ)]
noncomputable def rankSign : Fin 3 → ℝ := ![-1,1,1]
end CatalanCore.Uniform.Root.G239.Curve.RankAnchors
