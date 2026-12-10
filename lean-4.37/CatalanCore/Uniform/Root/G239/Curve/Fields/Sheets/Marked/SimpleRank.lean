module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.SimpleEndDiscriminant
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Complex CatalanMeasure.Parametric

theorem ranked_double_is_simple_end {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e)
    (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂]) (y : ℂ)
    (hy : d.G y a=0) (hdy : d.Gy y a=0) : d.Gyy y a ≠ 0 ∧ d.Gt y a ≠ 0 := by
  obtain ⟨v,hv,hdv,hddv,htv⟩ := h.simple_ends a ha
  have he : y=v := by
    by_contra hn
    exact simple_end_other_roots_simple h a ha v hv hdv hn hy hdy
  simpa only [he] using And.intro hddv htv

theorem minimum_uL_double {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e) :
    ∃ y : ℝ, d.G y e.uL=0 ∧ d.Gy y e.uL=0 ∧ d.Gyy y e.uL ≠ 0 ∧
      d.Gt y e.uL ≠ 0 ∧ ∀ r : ℝ, d.G r e.uL=0 → y ≤ r := by
  obtain ⟨y,hy,hdy,hm⟩ := h.rank_uL
  have hh := ranked_double_is_simple_end h e.uL (by simp) y hy hdy
  exact ⟨y,hy,hdy,hh.1,hh.2,hm⟩

#print axioms ranked_double_is_simple_end
#print axioms minimum_uL_double
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
