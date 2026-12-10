module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Types
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open CatalanCore.Uniform.Decay.Class
/-- Exact pole data in collected-term order: offset, order, weight, head rate. -/
noncomputable def poleTable (D : ClassDRationalDesign) : List (ℚ × ℕ × ℚ × ℚ) :=
  List.ofFn fun j : Fin D.poleCount =>
    ((D.pole j).offset,(D.pole j).order,(D.pole j).weight,(D.pole j).headRate)

end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
