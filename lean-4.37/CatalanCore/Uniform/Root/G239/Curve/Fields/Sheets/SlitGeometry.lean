module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.SlitDomains

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Set Complex

theorem slitDomain_union (w a b : ℂ) (ha : a.im < w.im) (hb : w.im < b.im) :
    slitDomain w a ∪ slitDomain w b = {z : ℂ | 0 < z.im ∧ z ≠ w} := by
  ext z
  constructor
  · intro hz
    rcases hz with hz|hz
    · exact slitDomain_regular hz
    · exact slitDomain_regular hz
  · rintro ⟨hz,hzw⟩
    by_cases hre : z.re = w.re
    · have him : z.im ≠ w.im := by
        intro hi
        exact hzw (Complex.ext hre hi)
      rcases lt_or_gt_of_ne him with hlo|hhi
      · exact Or.inl ⟨hz,Or.inr (mul_pos_of_neg_of_neg (sub_neg.mpr hlo) (sub_neg.mpr ha))⟩
      · exact Or.inr ⟨hz,Or.inr (mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hb))⟩
    · exact Or.inl ⟨hz,Or.inl hre⟩

theorem slitDomain_inter (w a b : ℂ) (ha : a.im < w.im) (hb : w.im < b.im) :
    slitDomain w a ∩ slitDomain w b = {z : ℂ | 0 < z.im ∧ z.re ≠ w.re} := by
  ext z
  constructor
  · rintro ⟨hza,hzb⟩
    refine ⟨hza.1,?_⟩
    intro he
    obtain hpa := hza.2.resolve_left (not_not.mpr he)
    obtain hpb := hzb.2.resolve_left (not_not.mpr he)
    rcases mul_pos_iff.mp hpa with hpa|hpa <;>
      rcases mul_pos_iff.mp hpb with hpb|hpb <;> rcases hpa with ⟨hpa0,hpa1⟩ <;>
      rcases hpb with ⟨hpb0,hpb1⟩ <;> linarith
  · rintro ⟨hz,hr⟩
    exact ⟨⟨hz,Or.inl hr⟩,⟨hz,Or.inl hr⟩⟩

theorem slitDomain_ball_connected (w c : ℂ) (hc : 0 < c.im) (hre : c.re = w.re)
    (hne : c.im ≠ w.im) {R : ℝ} (hcR : c ∈ Metric.ball w R) :
    IsPreconnected (slitDomain w c ∩ Metric.ball w R) := by
  have hs := (slitDomain_starConvex w c hc hre hne).inter ((convex_ball w R).starConvex hcR)
  exact (hs.isPathConnected ⟨slitDomain_center w c hc hne,hcR⟩).isConnected.isPreconnected

#print axioms slitDomain_union
#print axioms slitDomain_inter
#print axioms slitDomain_ball_connected

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
