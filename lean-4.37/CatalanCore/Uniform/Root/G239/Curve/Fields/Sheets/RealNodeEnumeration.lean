module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.NodeLocalEnumeration

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem real_node_local_enumeration {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ r : Fin 4 → ℂ → ℂ, (∀ i, AnalyticAt ℂ (r i) (d.ca : ℂ)) ∧
      r 0 d.ca = d.ya ∧ r 3 d.ca = d.ya ∧
      (∀ᶠ z in 𝓝 (d.ca : ℂ), ∀ i, d.G (r i z) z = 0) ∧
      ∀ᶠ z in 𝓝[≠] (d.ca : ℂ), Function.Injective (fun i => r i z) := by
  obtain ⟨h0,h1,hm⟩ := real_node_away_marks h
  have hd := h.degree d.ca (by exact_mod_cast h0) (by exact_mod_cast h1) (by exact_mod_cast hm)
  have hH : d.Gyy d.ya d.ca*d.Gtt d.ya d.ca-(d.Gyt d.ya d.ca)^2 ≠ 0 := by
    intro he
    have hp := h.real_ordinary.2
    rw [he] at hp
    norm_num at hp
  exact ordinary_node_local_enumeration d d.ca d.ya hd h.nodes.1 h.nodes.2.1 h.nodes.2.2.1
    h.real_ordinary.1 hH (real_node_discriminant_second h)

#print axioms real_node_local_enumeration

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
