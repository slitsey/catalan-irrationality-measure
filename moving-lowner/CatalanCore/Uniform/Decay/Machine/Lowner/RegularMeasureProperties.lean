module
public import CatalanCore.Uniform.Decay.Machine.Lowner.RegularMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.AllowedMeasure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Uniform.Decay.Class
open scoped ENNReal BigOperators

theorem regularGasMeasure_sigmaFinite (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ x : ℝ) {n : ℕ} (hn : 0<n) (r : ℕ) :
    SigmaFinite (regularGasMeasure D pt γ ρ n r x) := by
  classical
  haveI : SigmaFinite (reflectedContour γ).measure := allowed_measure_sigmaFinite D pt _ hΓ
  rw [regularGasMeasure_eq_density D pt γ ρ x hn r]
  haveI : SigmaFinite (∑ a∈interiorHelperSites D r x n,Measure.dirac a) := by
    rw [← Finset.sum_coe_sort,← Measure.sum_fintype]
    infer_instance
  infer_instance

theorem weighted_contour_le_regularGasMeasure (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (ρ : ℝ) (n r : ℕ) (x : ℝ) :
    (reflectedContour γ).measure.withDensity (fun s => ENNReal.ofReal (continuumDensity D pt n s)) ≤
      regularGasMeasure D pt γ ρ n r x := by
  unfold regularGasMeasure
  exact le_add_of_nonneg_right (by exact bot_le)

#print axioms regularGasMeasure_sigmaFinite
end CatalanCore.Uniform.Decay.Machine.Lowner
