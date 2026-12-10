module
public import CatalanCore.Uniform.Decay.Machine.Lowner.SourceMoment
public import CatalanCore.Uniform.Decay.Class.ClassDDisplacement
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set Filter CatalanCore.Uniform.Decay.Class
open scoped BigOperators

noncomputable def minorRows (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    Fin (T.card + (D.geometry i.1).k) → ℕ := Classical.choose (D.exists_centralMinor_nodes i T)

noncomputable def minorCols (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    Fin (T.card + (D.geometry i.1).k) → ℕ :=
  Classical.choose (Classical.choose_spec (D.exists_centralMinor_nodes i T))

theorem minorNodes_spec (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    Function.Injective (minorRows D i T) ∧ Function.Injective (minorCols D i T) ∧
    Finset.univ.image (minorRows D i T) = D.toClassDDesign.rows i \ D.toClassDDesign.probeNodes i T ∧
    Finset.univ.image (minorCols D i T) = D.toClassDDesign.cols i \ D.toClassDDesign.probeNodes i T ∧
    D.toClassDDesign.centralMinor i T =
      (Matrix.of fun a b => (D.entry i.1 (minorRows D i T a) (minorCols D i T b) : ℂ)).det :=
  Classical.choose_spec (Classical.choose_spec (D.exists_centralMinor_nodes i T))

noncomputable def minorArcIntegral (D : ClassDRationalDesign) (γ : ℝ → ℂ) (n : ℕ)
    (P : ClassDPhysicalPaths D) (i : D.familyOf.ι) (T : Finset i.2) : ℝ :=
  (1 / ((T.card + (D.geometry i.1).k).factorial : ℝ)) *
    ∫ q : Fin (T.card + (D.geometry i.1).k) → ArcLabel D,
      arcTerm D γ n i.1 (minorRows D i T) (minorCols D i T) q ∂(Measure.pi fun _ => groupedSourceMeasure D P i.1)

theorem centralMinor_le_arcIntegral (D : ClassDRationalDesign) {x : ℝ} (U : OrientedArc x 1)
    (P : ClassDPhysicalPaths D) {n : ℕ} (hn : 0 < n) (hP : P.crossing = (n : ℝ) * x)
    (i : D.familyOf.ι) (T : Finset i.2) :
    ‖D.toClassDDesign.centralMinor i T‖ ≤ minorArcIntegral D U.γ n P i T := by
  rw [(minorNodes_spec D i T).2.2.2.2]
  exact norm_entry_det_le_arc_andreief D U P hn hP i.1 (minorRows D i T) (minorCols D i T)

/-- The exact displacement is opened over every paired probe choice, retaining
its actual particle count and its factorial. -/
theorem displaced_opened_bound (D : ClassDRationalDesign) {x : ℝ} (U : OrientedArc x 1)
    (P : ClassDPhysicalPaths D) {n : ℕ} (hn : 0 < n) (hP : P.crossing = (n : ℝ) * x)
    (i : D.familyOf.ι) (h : ℂ) :
    ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
      ∑ T ∈ (Finset.univ : Finset i.2).powerset,
        ‖h‖ ^ (D.toClassDDesign.probeNodes i T).card * minorArcIntegral D U.γ n P i T := by
  classical
  rw [eval_add_eq_sum_probes D.toClassDDesign i h]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro T _
  rw [norm_mul, norm_pow, ← D.toClassDDesign.probeNodes_card i T]
  exact mul_le_mul_of_nonneg_left (centralMinor_le_arcIntegral D U P hn hP i T) (by positivity)

theorem minor_particle_count (D : ClassDRationalDesign) :
    ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι, D.familyOf.Adm i →
      D.toClassDDesign.nativeScale i = n → ∀ T : Finset i.2,
      T.card + (D.geometry i.1).k + (D.toClassDDesign.probeNodes i T).card = count D (mode D i) n := by
  filter_upwards [count_eq D] with n hn i hi hs T
  rw [hn i hi hs, D.toClassDDesign.probeNodes_card]
  have hT : T.card ≤ i.2.card := by simpa using T.card_le_univ
  omega

#print axioms displaced_opened_bound
end CatalanCore.Uniform.Decay.Machine.Lowner
