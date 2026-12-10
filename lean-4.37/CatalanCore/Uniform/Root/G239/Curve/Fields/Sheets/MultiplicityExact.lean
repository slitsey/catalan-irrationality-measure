module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.ForcedMultiplicity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open CatalanCore.Uniform.Decay.Machine.RH

open Polynomial CatalanMeasure.Parametric
open AlgebraicData

theorem forced_multiplicity_bounds {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∀ i, branchWeights i ≤ d.deltaPolynomial.rootMultiplicity (branchPoints d e i) := by
  have hn := delta_nonzero h
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  obtain ⟨hc0,hc1⟩ := h.ca_between
  have hca : d.ca ≠ 0 ∧ d.ca ≠ 1 ∧ d.ca ≠ -1 := by
    refine ⟨?_,?_,?_⟩ <;> intro he <;> linarith
  have hDca := delta_node_double d (by exact_mod_cast hca.1)
    (by exact_mod_cast hca.2.1) (by exact_mod_cast hca.2.2)
    h.nodes.1 h.nodes.2.1 h.nodes.2.2.1
  have hDw := delta_node_double d (upper_ne_real h.w_im 0) (upper_ne_real h.w_im 1)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using upper_ne_real h.w_im (-1))
    h.nodes.2.2.2.1 h.nodes.2.2.2.2.1 h.nodes.2.2.2.2.2
  have hz : 2 ≤ d.deltaPolynomial.rootMultiplicity 0 :=
    (one_lt_rootMultiplicity_iff_isRoot hn).mpr (delta_zero_double d h.local_zero)
  have hca2 : 2 ≤ d.deltaPolynomial.rootMultiplicity (d.ca : ℂ) :=
    (one_lt_rootMultiplicity_iff_isRoot hn).mpr hDca
  have hw2 : 2 ≤ d.deltaPolynomial.rootMultiplicity d.w :=
    (one_lt_rootMultiplicity_iff_isRoot hn).mpr hDw
  have hone : 1 ≤ d.deltaPolynomial.rootMultiplicity 1 :=
    (rootMultiplicity_pos hn).mpr (delta_one_root d h.local_one)
  have hend (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂]) :
      1 ≤ d.deltaPolynomial.rootMultiplicity (a : ℂ) :=
    (rootMultiplicity_pos hn).mpr (delta_end_root h a ha)
  intro i
  fin_cases i
  · exact hend e.uL (by simp)
  · exact hend e.cb (by simp)
  · exact hz
  · exact hend e.s₁ (by simp)
  · exact hca2
  · exact hend e.s₂ (by simp)
  · exact hone
  · exact hend e.m₁ (by simp)
  · exact hend e.m₂ (by simp)
  · exact hw2
  · change 2 ≤ d.deltaPolynomial.rootMultiplicity (star d.w)
    rw [← delta_conjugate_multiplicity d d.w]
    exact hw2

set_option maxHeartbeats 800000 in
theorem delta_branch_multiplicity {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (i : Fin 11) :
    d.deltaPolynomial.rootMultiplicity (branchPoints d e i) = branchWeights i := by
  have hm := forced_multiplicity_bounds h
  have hl := hm i
  by_contra hne
  have hmore : branchWeights i+1 ≤ d.deltaPolynomial.rootMultiplicity (branchPoints d e i) := by omega
  let m : Fin 11 → ℕ := fun j => branchWeights j + if j=i then 1 else 0
  have hmb : ∀ j, m j ≤ d.deltaPolynomial.rootMultiplicity (branchPoints d e j) := by
    intro j
    by_cases hj : j=i
    · subst j
      simpa only [m, ite_true] using hmore
    · simpa only [m, if_neg hj, add_zero] using hm j
  have hb := sum_multiplicities_le_degree d.deltaPolynomial (branchPoints d e)
    (branchPoints_injective h) m hmb
  have hsum : ∑ j, m j = 16 := by
    simp only [m, Finset.sum_add_distrib]
    have hw : ∑ j, branchWeights j = 15 := by norm_num [branchWeights, Fin.sum_univ_succ]
    rw [hw]
    simp
  rw [hsum] at hb
  have hd := delta_degree_fifteen d h.local_infinity
  omega

theorem delta_complex_multiplicity {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) : d.deltaPolynomial.rootMultiplicity d.w = 2 :=
  delta_branch_multiplicity h 9

theorem delta_real_multiplicity {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) : d.deltaPolynomial.rootMultiplicity (d.ca : ℂ) = 2 :=
  delta_branch_multiplicity h 4

theorem second_derivative_nonzero_of_multiplicity_two (p : ℂ[X]) (z : ℂ)
    (hn : p ≠ 0) (hmult : p.rootMultiplicity z = 2) : p.derivative.derivative.eval z ≠ 0 := by
  intro h2
  have hp : 1 < p.rootMultiplicity z := by omega
  obtain ⟨h0,h1⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp hp
  have hh : 2 < p.rootMultiplicity z :=
    lt_rootMultiplicity_of_isRoot_iterate_derivative hn (by
      intro n hn
      interval_cases n
      · exact h0
      · exact h1
      · exact h2)
  omega

theorem delta_complex_second_nonzero {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) : d.deltaPolynomial.derivative.derivative.eval d.w ≠ 0 :=
  second_derivative_nonzero_of_multiplicity_two _ _ (delta_nonzero h) (delta_complex_multiplicity h)

theorem delta_real_second_nonzero {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) : d.deltaPolynomial.derivative.derivative.eval (d.ca : ℂ) ≠ 0 :=
  second_derivative_nonzero_of_multiplicity_two _ _ (delta_nonzero h) (delta_real_multiplicity h)

#print axioms delta_branch_multiplicity
#print axioms delta_real_second_nonzero
#print axioms forced_multiplicity_bounds
#print axioms delta_complex_multiplicity
#print axioms delta_complex_second_nonzero

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

