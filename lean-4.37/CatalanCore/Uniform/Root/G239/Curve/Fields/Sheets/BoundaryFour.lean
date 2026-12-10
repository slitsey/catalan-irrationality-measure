module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryCount

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem node_in_interval_four (e : Ends) (c : ℝ) (hc : e.s₁<c ∧ c<e.s₂)
    (I : Fin 9) (hx : c ∈ e.interval I) : I=4 := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  obtain ⟨hc0,hc1⟩ := hc
  fin_cases I
  all_goals try rfl
  all_goals norm_num [Ends.interval] at hx
  all_goals try rcases hx with ⟨hx0,hx1⟩
  all_goals linarith

theorem four_root_interval_away_node {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I)
    (hfour : (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I = 4) : x ≠ d.ca := by
  intro he
  rw [he] at hx
  have hI := node_in_interval_four e d.ca h.ca_between I hx
  subst I
  norm_num at hfour

theorem boundary_conjugation_four_root_intervals {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) (hfour : (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I = 4)
    {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (k : Fin 4) :
    (starRingEnd ℂ) (boundaryValue (y k) x) = boundaryValue (y (Ends.sheet I k)) x := by
  have hr := boundary_all_real_of_count_four h hy I hx hx0 (four_root_interval_away_node h I hx hfour) hfour
  have hs : Ends.sheet I k=k := by
    fin_cases I <;> norm_num at hfour
    all_goals simp [Ends.sheet]
  rw [hs,starRingEnd_apply]
  exact hr k

#print axioms boundary_conjugation_four_root_intervals

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
