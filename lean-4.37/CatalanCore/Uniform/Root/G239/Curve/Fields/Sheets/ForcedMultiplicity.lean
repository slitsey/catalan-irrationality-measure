module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.MultiplicityBudget

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open CatalanCore.Uniform.Decay.Machine.RH

open Polynomial CatalanMeasure.Parametric
open AlgebraicData

noncomputable def branchPoints {P : Parameters} (d : AlgebraicData P) (e : Ends) : Fin 11 → ℂ :=
  ![e.uL,e.cb,0,e.s₁,d.ca,e.s₂,1,e.m₁,e.m₂,d.w,star d.w]

def branchWeights : Fin 11 → ℕ := ![1,1,2,1,2,1,1,1,1,2,2]

set_option maxHeartbeats 800000 in
theorem branchPoints_injective {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) : Function.Injective (branchPoints d e) := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  obtain ⟨hc0,hc1⟩ := h.ca_between
  have hw := h.w_im
  intro i j hij
  have hre := congrArg Complex.re hij
  have him := congrArg Complex.im hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals norm_num [branchPoints] at hre
  all_goals norm_num [branchPoints] at him
  all_goals linarith

theorem delta_map_conjugation {P : Parameters} (d : AlgebraicData P) :
    d.deltaPolynomial.map (starRingEnd ℂ) = d.deltaPolynomial := by
  simp [deltaPolynomial, reducedDiscriminant, N2Polynomial, N3Polynomial, N4Polynomial, map_ofNat]

theorem delta_conjugate_multiplicity {P : Parameters} (d : AlgebraicData P) (z : ℂ) :
    d.deltaPolynomial.rootMultiplicity z = d.deltaPolynomial.rootMultiplicity (star z) := by
  have he := Polynomial.eq_rootMultiplicity_map (p := d.deltaPolynomial)
    (f := starRingEnd ℂ) (starRingEnd ℂ).injective z
  simpa only [delta_map_conjugation, starRingEnd_apply] using he

theorem simple_end_away_marks (e : Ends) (a : ℝ)
    (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂]) : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨?_,?_,?_⟩
  all_goals intro he; linarith

theorem delta_end_root {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂]) :
    d.deltaPolynomial.eval (a : ℂ) = 0 := by
  have hn := simple_end_away_marks e a ha
  obtain ⟨y,hy,hgy,_⟩ := h.simple_ends a ha
  exact d.deltaPolynomial_zero_of_multiple y a (by exact_mod_cast hn.1)
    (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2) hy hgy

#print axioms branchPoints_injective
#print axioms delta_end_root
#print axioms delta_conjugate_multiplicity

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
