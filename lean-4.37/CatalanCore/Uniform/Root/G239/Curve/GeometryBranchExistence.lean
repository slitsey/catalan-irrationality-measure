module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryValues
public import CatalanCore.Uniform.Root.G239.Curve.DiscriminantPolynomial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.AlgebraicData

open Polynomial CatalanMeasure.Parametric

theorem branchDiscriminant_continuousOn {P : Parameters} (d : AlgebraicData P) (s : Set ℝ)
    (h0 : ∀ t∈s, t≠0) (h1 : ∀ t∈s, t≠1) : ContinuousOn d.branchDiscriminant s := by
  have hn : Continuous (fun t : ℝ => reducedDiscriminant t (t-1) (t+1)
      ((a2 P-b2 P)*t-(2*a3 P+b1 P)*(t-1)) (d.N2Real t) (d.N3Real t) (d.N4Real t)) := by
    unfold reducedDiscriminant N2Real N3Real N4Real
    fun_prop
  have hd : Continuous (fun t : ℝ => t^2*(t-1)) := by fun_prop
  exact hn.continuousOn.div hd.continuousOn
    (fun t ht => mul_ne_zero (pow_ne_zero 2 (h0 t ht)) (sub_ne_zero.mpr (h1 t ht)))

theorem deltaPolynomial_of_branch_zero {P : Parameters} (d : AlgebraicData P) (t : ℝ)
    (h0 : t≠0) (h1 : t≠1) (hz : d.branchDiscriminant t=0) :
    d.deltaPolynomial.eval (t : ℂ)=0 := by
  have hden : t^2*(t-1)≠0 := mul_ne_zero (pow_ne_zero 2 h0) (sub_ne_zero.mpr h1)
  have hn : reducedDiscriminant t (t-1) (t+1)
      ((a2 P-b2 P)*t-(2*a3 P+b1 P)*(t-1)) (d.N2Real t) (d.N3Real t) (d.N4Real t)=0 := by
    simpa only [branchDiscriminant,div_eq_zero_iff,hden,or_false] using hz
  rw [deltaPolynomial_eval]
  have hc := congrArg (fun r : ℝ => (r : ℂ)) hn
  simpa [reducedDiscriminant,N2Real,N3Real,N4Real,N2,N3,N4] using hc

theorem exists_bracketed_delta_root {P : Parameters} (d : AlgebraicData P) (a b : ℝ)
    (hab : a<b) (h0 : ∀ t∈Set.Icc a b, t≠0) (h1 : ∀ t∈Set.Icc a b, t≠1)
    (hchange : d.branchDiscriminant a*d.branchDiscriminant b<0) :
    ∃ t∈Set.Ioo a b, d.deltaPolynomial.eval (t : ℂ)=0 := by
  have hcont := branchDiscriminant_continuousOn d (Set.Icc a b) h0 h1
  obtain ⟨t,ht,hz⟩ : ∃ t∈Set.Icc a b, d.branchDiscriminant t=0 := by
    rcases mul_neg_iff.mp hchange with h | h
    · exact intermediate_value_Icc' hab.le hcont ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc hab.le hcont ⟨h.1.le,h.2.le⟩
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,
    deltaPolynomial_of_branch_zero d t (h0 t ht) (h1 t ht) hz⟩
  · rintro rfl
    simp [hz] at hchange
  · rintro rfl
    simp [hz] at hchange

#print axioms exists_bracketed_delta_root

end CatalanCore.Uniform.Root.G239.Curve.AlgebraicData
