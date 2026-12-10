module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Normalized
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Junction
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy

noncomputable def row2V (v : Row2.Numbers.Values) : ℝ → ℝ :=
  Primitive.V v.xi v.eta row2Charges

theorem row2V_hasDerivAt (v : Row2.Numbers.Values) (hv : Row2.Numbers.AlgebraicN1 v) (t : ℝ) :
    HasDerivAt (row2V v) (row2U v t) t :=
  Primitive.V_hasDerivAt v.xi v.eta row2Charges t hv.eta_pos

#print axioms row2V_hasDerivAt
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
