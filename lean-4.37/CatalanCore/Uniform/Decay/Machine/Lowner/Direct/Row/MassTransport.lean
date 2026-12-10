module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryTransport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.Class

def shapeMassCheck {D : ClassDRationalDesign} (s : DesignShape D) (mass : ℚ) : Bool :=
  decide (1+s.extension/2=mass)

theorem mass_of_check {D : ClassDRationalDesign} (s : DesignShape D) (mass : ℚ)
    (h : shapeMassCheck s mass=true) : D.blocks.totalMass=mass :=
  s.mass_checked.trans (of_decide_eq_true h)

namespace EndpointSyntax
theorem check_of_parts {D : ClassDRationalDesign} (B : BoxFormat D) (P : BoxProgram B)
    (c : EndpointCode D B.values.leaves B.values.J)
    (bank : bankCheck B.family c=true) (gaps : gapsCheck P.phase B.family c=true)
    (points : pointsCheck B.family c=true) (bands : bandsCheck B.family c=true)
    (heads : headsCheck c=true) : check B P c=true := by
  simp only [check,Bool.and_eq_true]
  exact ⟨⟨⟨⟨bank,gaps⟩,points⟩,bands⟩,heads⟩
end EndpointSyntax
#print axioms mass_of_check
#print axioms EndpointSyntax.check_of_parts
end CatalanCore.Uniform.Decay.Machine.Direct
