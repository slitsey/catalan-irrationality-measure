module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Configuration
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Separation
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupedJetCoeff
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Jet
open ClassDPhysicalPaths
open scoped BigOperators

theorem arcRows_eq_jet (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) (n a : ℕ) (q : ArcLabel D) :
    arcRows D γ n a q = jetRowFinite (fun l : ArcLabel D => isResidue l = true) D.jetOrder
      (arcCenter D γ n) (configHelper D γ x n) (Sum.elim (fun _ _ => 0) (groupedResidueCoeff D)) a q := by
  classical
  rcases q with (t | t) | q
  · rfl
  · rfl
  · simpa [arcRows, jetRowFinite, isResidue, arcCenter] using groupedResidueRow_eq_jet D a q

theorem config_contour_gap (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hcone : ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * |(γ t).im|)
    {n : ℕ} (hn : 0 < n) (r : ℕ) (v : GroupedResidueLabel D) (w : ℝ ⊕ ℝ)
    (hw : arcActive D x n r (Sum.inl w)) :
    1 / (B + 1) ≤ ‖helperPoint D ((n : ℝ) * x) v - arcCenter D γ n (Sum.inl w)‖ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases w with t | t
  · exact helper_contour_gap D hB hnR v (hcone t (le_of_lt hw))
  · apply helper_contour_gap D hB hnR v
    simpa only [Complex.star_def, Complex.conj_re, Complex.conj_im, abs_neg] using hcone t (le_of_lt hw)

theorem configHelper_ne_node (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    (hpos : ∀ t > (0 : ℝ), 0 < (γ t).im) {n : ℕ} (hn : 0 < n) (r : ℕ)
    (q : ArcLabel D) (hq : arcActive D x n r q) (a : ℕ) :
    configHelper D γ x n q ≠ (a : ℂ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases q with (t | t) | v
  · intro he
    have hi := congrArg Complex.im he
    have hp := mul_pos hnR (hpos t hq)
    simp only [configHelper, Sum.elim_inl, Complex.mul_im, Complex.natCast_im,
      Complex.natCast_re, zero_mul, add_zero] at hi
    linarith
  · intro he
    have hi := congrArg Complex.im he
    have hp := mul_pos hnR (hpos t hq)
    simp only [configHelper, Sum.elim_inl, Sum.elim_inr, Complex.mul_im, Complex.natCast_im,
      Complex.natCast_re, zero_mul, add_zero, Complex.star_def, Complex.conj_im] at hi
    linarith
  · exact helperPoint_ne_nat D ((n : ℝ) * x) v a

theorem configHelper_rows_eq (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hcone : ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * |(γ t).im|)
    {n : ℕ} (hn : 0 < n) (r : ℕ) (q w : ArcLabel D)
    (hq : arcActive D x n r q) (hw : arcActive D x n r w)
    (he : configHelper D γ x n q = configHelper D γ x n w) (a : ℕ) :
    arcRows D γ n a q = arcRows D γ n a w := by
  rcases q with u | v
  · rcases w with w | v'
    · rcases u with u | u <;> rcases w with w | w <;>
        simpa only [configHelper, arcRows, Sum.elim_inl, Sum.elim_inr] using
          congrArg (fun z : ℂ => (z - (a : ℂ))⁻¹) he
    · have hg := config_contour_gap D γ x hB hcone hn r v' u hq
      have hc : arcCenter D γ n (Sum.inl u) = helperPoint D ((n : ℝ) * x) v' := he
      rw [hc, sub_self, norm_zero] at hg
      exact False.elim ((not_le_of_gt (by positivity : (0 : ℝ) < 1 / (B + 1))) hg)
  · rcases w with w | v'
    · have hg := config_contour_gap D γ x hB hcone hn r v w hw
      have hc : helperPoint D ((n : ℝ) * x) v = arcCenter D γ n (Sum.inl w) := he
      rw [hc, sub_self, norm_zero] at hg
      exact False.elim ((not_le_of_gt (by positivity : (0 : ℝ) < 1 / (B + 1))) hg)
    · have hRat : helperCoordinate D ((n : ℝ) * x) v = helperCoordinate D ((n : ℝ) * x) v' := by
        change (helperCoordinate D ((n : ℝ) * x) v : ℂ) = (helperCoordinate D ((n : ℝ) * x) v' : ℂ) at he
        exact_mod_cast he
      have hv := helperCoordinate_injective D ((n : ℝ) * x) hRat
      subst v'
      rfl

end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
