module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.OrdinaryFields
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Zero
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.One
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.MinusOne

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem quartic_end_fields {P : Parameters} (d : AlgebraicData P) (e : Ends)
    (h : QuarticRegular d e) (y : Fin 4 → ℂ → ℂ) (hy : SheetFields P d e y) :
    EndFields P e y := by
  obtain ⟨huL,hcb,hs₁,hs₂,hm₁,hm₂⟩ := ordinary_fields h hy
  exact {
    end_uL := huL
    end_cb := hcb
    end_s₁ := hs₁
    end_s₂ := hs₂
    end_m₁ := hm₁
    end_m₂ := hm₂
    end_neg_one := minus_one_fields h hy
    end_zero := zero_fields hy
    end_one := one_fields hy
  }

#print axioms quartic_end_fields

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
