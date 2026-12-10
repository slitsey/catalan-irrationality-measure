module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenUpperConnection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerRawAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.BandIdentity
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.upper_connection_disc {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, ∀ t : ℂ, ‖t‖ = 1 → ∀ χ : ℂ, ∀ o : Offset P,
      ∀ z ∈ ball (endpointCentre C k : ℂ) r,
        finiteCorrectedUpper E j t χ o z*frozenUpperLens P k j t χ o z = finiteOpenedUpper E j t o z := by
  obtain ⟨q,hq,hroot⟩ := row_root_common_disc C k
  obtain ⟨s,hs,hcorr⟩ := firstCorrection_common_disc C k
  let r := min B.radius (min q s)
  have hr : 0 < r := lt_min B.radius_pos (lt_min hq hs)
  have hrB : r ≤ B.radius := min_le_left _ _
  have hrq : r ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hrs : r ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,hrB,?_⟩
  intro j t ht χ o
  have ht0 : t ≠ 0 := by intro he; simp [he] at ht
  apply analytic_eq_of_upper_ball hr
  · intro z hz
    have hzB := ball_subset_ball hrB hz
    have hp := B.phases z hzB
    have hC := hcorr j χ o z (ball_subset_ball hrs hz)
    have hH : AnalyticAt ℂ (finiteCorrectedUpper E j t χ o) z := by
      exact (B.finiteUpper_analytic j ht o hzB).mul hC
    have hband : AnalyticAt ℂ (frozenLowerBand P k j t o) z := by
      apply frozenLowerBand_analytic
      intro _
      exact rawOpeningWeight_analytic_ne P k j o ht0 hp.singular_ne.2.1 hp.singular_ne.2.2
        (hroot z (ball_subset_ball hrq hz))
    have hu : IsUnit (frozenLowerBand P k j t o z) := by
      apply unit_elementary
      fin_cases k <;> norm_num [activeFirst,activeSecond]
    exact hH.mul ((analyticAt_matrix_inv hC (firstCorrection_unit P k j χ o z)).mul
      (analyticAt_matrix_inv hband hu))
  · exact fun z hz => B.finiteOpenedUpper_analytic j ht0 o (ball_subset_ball hrB hz)
  · exact fun z hz him => B.frozenUpper_connection hP j ht0 χ o (ball_subset_ball hrB hz) him

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
