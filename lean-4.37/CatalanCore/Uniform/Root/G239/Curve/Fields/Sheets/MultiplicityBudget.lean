module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.DiscriminantNonzero

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open CatalanCore.Uniform.Decay.Machine.RH

open Polynomial CatalanMeasure.Parametric
open AlgebraicData

theorem sum_multiplicities_le_degree {ι : Type*} [Fintype ι]
    (p : ℂ[X]) (r : ι → ℂ) (hr : Function.Injective r) (m : ι → ℕ)
    (hm : ∀ i, m i ≤ p.rootMultiplicity (r i)) : ∑ i, m i ≤ p.natDegree := by
  classical
  let S := Finset.univ.image r
  calc
    ∑ i, m i ≤ ∑ i, p.rootMultiplicity (r i) := Finset.sum_le_sum (fun i _ => hm i)
    _ = ∑ z ∈ S, p.roots.count z := by
      rw [Finset.sum_image (fun i _ j _ hij => hr hij)]
      simp only [Polynomial.count_roots]
    _ ≤ ∑ z ∈ S ∪ p.roots.toFinset, p.roots.count z :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    _ = p.roots.card := Multiset.sum_count_eq_card (by
      intro a ha
      exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ p.natDegree := Polynomial.card_roots' p

theorem delta_nonzero {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) : d.deltaPolynomial ≠ 0 := by
  let z : ℂ := d.w + Complex.I
  have hz : 0 < z.im := by change 0 < d.w.im+1; linarith [h.w_im]
  have hw : z ≠ d.w := by
    intro he
    have hi := congrArg Complex.im he
    change d.w.im+1=d.w.im at hi
    linarith
  have hd := h.degree z (upper_ne_real hz 0) (upper_ne_real hz 1)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using upper_ne_real hz (-1))
  have hdeg : (quarticFamily (physicalCoefficients d) z).natDegree = 4 := by
    rw [physicalFamily_eq]; exact hd
  have hs : (quarticFamily (physicalCoefficients d) z).Separable := by
    rw [physicalFamily_eq]; exact upper_separable h hz hw
  have hn := familyDiscriminant_nonzero_of_separable (physicalCoefficients d) z hdeg hs
  intro he
  rw [physicalDiscriminant_factor, he, mul_zero, Polynomial.eval_zero] at hn
  exact hn rfl

#print axioms delta_nonzero
#print axioms sum_multiplicities_le_degree

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
