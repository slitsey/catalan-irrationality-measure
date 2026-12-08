module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Configuration
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupCorrections
public import CatalanCore.Uniform.Decay.Machine.Lowner.FiniteSource
public import CatalanCore.Uniform.Decay.Machine.Lowner.ArcTransforms
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open MeasureTheory Set CatalanCore.Uniform.Decay.Class
open ClassDPhysicalPaths
open scoped BigOperators

theorem orientedArc_moment_integrable {x σ : ℝ} (U : OrientedArc x σ)
    (D : ClassDRationalDesign) (a b : ℕ) (hx : x < 0) (hσ : |σ| = 1)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    IntegrableOn (fun t => D.periodicMoment a b (U.γ t) * deriv U.γ t) (Ioi 0) :=
  (moment_path_polyI D a b hx hσ U.T_pos hclear U.locallyLip U.start U.cone U.p_pos U.d_pos U.tail).1

theorem arc_integrable_moment_pair (D : ClassDRationalDesign) {x : ℝ} (U : OrientedArc x 1)
    (P : ClassDPhysicalPaths D) {n : ℕ} (hn : 0 < n) (hP : P.crossing = (n : ℝ) * x)
    (r a b : ℕ) :
    Integrable (fun q => arcWeight D U.γ n r q * arcRows D U.γ n a q * arcRows D U.γ n b q)
      (groupedSourceMeasure D P r) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (n : ℝ) * x < 0 := hP ▸ P.crossing_neg
  have hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ (n : ℝ) * x := hP ▸ P.crossing_clear
  have hu := orientedArc_moment_integrable (U.scale n hnR) D a b hx (by norm_num) hclear
  have hl := orientedArc_moment_integrable (U.reflect.scale n hnR) D a b hx (by norm_num) hclear
  unfold groupedSourceMeasure
  apply FiniteSource.integrable_branches
  · refine (hu.const_mul (-(2 * Real.pi * Complex.I)⁻¹)).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [OrientedArc.scale, arcWeight, arcRows, Sum.elim_inl,
      Complex.ofReal_natCast, ClassDRationalDesign.periodicMoment]
    ring
  · refine (hl.const_mul ((2 * Real.pi * Complex.I)⁻¹)).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [OrientedArc.scale, OrientedArc.reflect, arcWeight, arcRows, Sum.elim_inl, Sum.elim_inr,
      Complex.ofReal_natCast, ClassDRationalDesign.periodicMoment]
    ring

theorem arc_entry_eq_moment_integral (D : ClassDRationalDesign) {x : ℝ} (U : OrientedArc x 1)
    (P : ClassDPhysicalPaths D) {n : ℕ} (hn : 0 < n) (hP : P.crossing = (n : ℝ) * x)
    (r a b : ℕ) :
    (D.entry r a b : ℂ) =
      ∫ q, arcWeight D U.γ n r q * arcRows D U.γ n a q * arcRows D U.γ n b q ∂groupedSourceMeasure D P r := by
  let F := fun q => arcWeight D U.γ n r q * arcRows D U.γ n a q * arcRows D U.γ n b q
  have hi := arc_integrable_moment_pair D U P hn hP r a b
  unfold groupedSourceMeasure at hi ⊢
  have hu : (fun t : ℝ => F (Sum.inl (Sum.inl t))) = fun t =>
      -(2 * Real.pi * Complex.I)⁻¹ * (D.periodicMoment a b ((n : ℂ) * U.γ t) *
        deriv (fun s => (n : ℂ) * U.γ s) t) := by
    funext t
    dsimp only [F, arcWeight, arcRows, ClassDRationalDesign.periodicMoment, Sum.elim_inl]
    ring
  have hl : (fun t : ℝ => F (Sum.inl (Sum.inr t))) = fun t =>
      (2 * Real.pi * Complex.I)⁻¹ * (D.periodicMoment a b ((n : ℂ) * star (U.γ t)) *
        deriv (fun s => (n : ℂ) * star (U.γ s)) t) := by
    funext t
    dsimp only [F, arcWeight, arcRows, ClassDRationalDesign.periodicMoment, Sum.elim_inl, Sum.elim_inr]
    ring
  rw [FiniteSource.integral_branches (groupedResidueLabels D r P.crossing) F hi, hu, hl, integral_const_mul, integral_const_mul]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (n : ℝ) * x < 0 := hP ▸ P.crossing_neg
  have hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ (n : ℝ) * x := hP ▸ P.crossing_clear
  have he := entry_eq_arcs D r a b hx hclear (U.scale n hnR) (U.reflect.scale n hnR)
  simp only [OrientedArc.scale, OrientedArc.reflect, Complex.ofReal_natCast] at he
  rw [he, hP]
  change _ = _ + _ + ∑ q ∈ groupedResidueLabels D r ((n : ℝ) * x),
    groupedResidueWeight D r q * groupedResidueRow D a q * groupedResidueRow D b q
  rw [grouped_residue_sum_eq_original]
  ring

theorem norm_entry_det_le_arc_andreief (D : ClassDRationalDesign) {x : ℝ} (U : OrientedArc x 1)
    (P : ClassDPhysicalPaths D) {n : ℕ} (hn : 0 < n) (hP : P.crossing = (n : ℝ) * x)
    (r : ℕ) {k : ℕ} (s t : Fin k → ℕ) :
    ‖(Matrix.of fun i j => (D.entry r (s i) (t j) : ℂ)).det‖ ≤
      (1 / (k.factorial : ℝ)) * ∫ q : Fin k → ArcLabel D, arcTerm D U.γ n r s t q
        ∂(Measure.pi fun _ => groupedSourceMeasure D P r) := by
  simpa only [arcTerm, arc_entry_eq_moment_integral D U P hn hP, Function.comp_apply] using
    CatalanLambda.Decay.norm_det_le_andreief (groupedSourceMeasure D P r) (arcWeight D U.γ n r)
      (arcRows D U.γ n ∘ s) (arcRows D U.γ n ∘ t)
        (fun i j => arc_integrable_moment_pair D U P hn hP r (s i) (t j))

theorem arcTerm_integrable (D : ClassDRationalDesign) {x : ℝ} (U : OrientedArc x 1)
    (P : ClassDPhysicalPaths D) {n : ℕ} (hn : 0 < n) (hP : P.crossing = (n : ℝ) * x)
    (r : ℕ) {k : ℕ} (s t : Fin k → ℕ) :
    Integrable (arcTerm D U.γ n r s t) (Measure.pi fun _ => groupedSourceMeasure D P r) := by
  change Integrable (fun q => arcTerm D U.γ n r s t q) _
  simpa only [arcTerm, Function.comp_apply] using
    integrable_andreief_term (groupedSourceMeasure D P r) (arcWeight D U.γ n r)
      (arcRows D U.γ n ∘ s) (arcRows D U.γ n ∘ t)
        (fun i j => arc_integrable_moment_pair D U P hn hP r (s i) (t j))
#print axioms norm_entry_det_le_arc_andreief
end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped


