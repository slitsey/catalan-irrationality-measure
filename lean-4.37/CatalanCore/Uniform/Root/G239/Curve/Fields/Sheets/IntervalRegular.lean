module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.RealNodeEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryMatch

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

set_option maxHeartbeats 800000 in
theorem interval_away_ends (e : Ends) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) :
    x ≠ e.uL ∧ x ≠ e.cb ∧ x ≠ e.s₁ ∧ x ≠ e.s₂ ∧ x ≠ e.m₁ ∧ x ≠ e.m₂ ∧ x ≠ 1 ∧ x ≠ -1 := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  fin_cases I <;> norm_num [Ends.interval] at hx
  all_goals repeat' constructor
  all_goals intro he; try rcases hx with ⟨hx1,hx2⟩
  all_goals linarith

theorem real_interval_separable {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I)
    (hx0 : x ≠ 0) (hxca : x ≠ d.ca) : (d.GPolynomial (x : ℂ)).Separable := by
  obtain ⟨hu,hc,hs1,hs2,hm1,hm2,h1,hn1⟩ := interval_away_ends e I hx
  rw [Polynomial.separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ) _ _).mpr
  intro y
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hg : d.G y x = 0
  · right
    intro hgy
    have hb := (h.branch_locus x (by exact_mod_cast hx0) (by exact_mod_cast h1)
      (by exact_mod_cast hn1)).mp ⟨y,hg,hgy⟩
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb|hb
    · exact hu (Complex.ofReal_injective hb)
    · exact hc (Complex.ofReal_injective hb)
    · exact hs1 (Complex.ofReal_injective hb)
    · exact hs2 (Complex.ofReal_injective hb)
    · exact hm1 (Complex.ofReal_injective hb)
    · exact hm2 (Complex.ofReal_injective hb)
    · exact hxca (Complex.ofReal_injective hb)
    · exact upper_ne_real h.w_im x hb.symm
    · have hi := congrArg Complex.im hb
      simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im] at hi
      linarith [h.w_im]
  · exact Or.inl hg

#print axioms interval_away_ends
#print axioms real_interval_separable

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
