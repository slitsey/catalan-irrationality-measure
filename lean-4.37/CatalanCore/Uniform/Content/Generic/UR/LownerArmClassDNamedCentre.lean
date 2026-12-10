module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDRecords
public import CatalanCore.Measure.TiedNV

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.ClassD

open Filter CatalanCore CatalanCore.Measure
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

/-- The canonical centre is the unshifted diagonal series of the descriptor's
collected poles. The mode and head translations affect the pencil's rational
recentering and do not appear in this expression. -/
theorem armClassDCarrier_centre_series (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) :
    (armClassDCarrier D h L).centre =
      (D.collectedTerms.map fun t => (t.2.1 : ℝ) * (t.2.2 : ℝ) *
        ∑' k : ℕ, 1 / ((k : ℝ) + (t.1 : ℝ)) ^ (t.2.1 + 1)).sum := by
  change (∑ j, ∑' k : ℕ, ((armCarrierPole D h j).diagonalTerm k : ℝ)) = _
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  let P := armCarrierPole D h j
  change (∑' k : ℕ, (P.diagonalTerm k : ℝ)) =
    (P.order : ℝ) * (P.weight : ℝ) *
      ∑' k : ℕ, 1 / ((k : ℝ) + (P.offset : ℝ)) ^ (P.order + 1)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp [ClassDPole.diagonalTerm, div_eq_mul_inv]

/-- For order one the coefficient of each Hurwitz value is the collected
pole weight. This is the same trigamma series used in the public roots. -/
theorem armOrderOneCarrier_centre (D : TranslatedArmDesign) (data : ArmOrderOneCarrierData D)
    (hOrder : ∀ t ∈ D.collectedTerms, t.2.1 = 1) :
    (armOrderOneCarrier D data).centre =
      (D.collectedTerms.map fun t => (t.2.2 : ℝ) * hurwitzTail2 t.1).sum := by
  rw [armClassDCarrier_centre_series]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro t ht
  simp [hOrder t ht, hurwitzTail2]

/-- The strict radius-to-gap inequality leaves a smaller exponent at which
to apply the existing nonzero rational rescaling lemma. -/
theorem classD_measure_at_named_centre (D : TranslatedArmDesign) (data : ArmOrderOneCarrierData D)
    (hBulk : ArmBulkBound D) {v : ℚ} (he : armLambdaFormula D = some ⟨v, [], [], [], []⟩)
    {decay ρ μ x : ℝ} {c : ℚ}
    (hDecay : HasScaledDecayD (classDPositiveFamily (armOrderOneCarrier D data))
      (armOrderOneCarrier D data).nativeScale 2 decay ρ)
    (hc : c ≠ 0) (hCentre : (armOrderOneCarrier D data).centre = (c : ℝ) * x)
    (hGap : 0 < decay + (v : ℝ)) (hρ : 0 < ρ) (hμ : ρ / (decay + (v : ℝ)) < μ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-μ) < |x - (p : ℝ) / q| := by
  obtain ⟨μ', hμ', hμ''⟩ := exists_between hμ
  have h := classD_measure D (armOrderOneCarrier D data)
    (armClassDCarrier_binding D data.covers data.lattice) data.covers hBulk
    (armClassDCarrier_step D data.covers data.lattice data.degree_ge data.degree_le) he
    (v := (v : ℝ)) (by simp [ClosedExpr.eval, ClosedExpr.evalTerms]) hDecay hGap hρ hμ'
  rw [hCentre] at h
  exact plain_measure_smul hc hμ'' h

#print axioms armClassDCarrier_centre_series
#print axioms armOrderOneCarrier_centre
#print axioms classD_measure_at_named_centre

end CatalanCore.Uniform.ClassD
