module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.RealInfinity
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.SumZero
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Normalize

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_integrals_proof {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∃ g l, IntegralFields P e y g l := by
  obtain ⟨g,l,hc,hd,hi⟩ := exists_real_continuous_primitives h hy he
  obtain ⟨g',l',hc',hd',hi',hs'⟩ := sum_zero_primitives h hy hc hd hi
  exact normalize_integrals hc' hd' hi' hs'

#print axioms quartic_integrals_proof
end CatalanCore.Uniform.Root.G239.Curve
