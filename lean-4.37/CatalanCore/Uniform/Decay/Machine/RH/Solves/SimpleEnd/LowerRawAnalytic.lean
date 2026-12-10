module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenLowerLens
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.expectedLowerRaw_analytic_disc {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, ∀ t : ℂ, t ≠ 0 → ∀ χ : ℂ, ∀ o : Offset P,
      AnalyticOnNhd ℂ (expectedLowerRaw E j t χ o) (ball (endpointCentre C k : ℂ) r) := by
  obtain ⟨q,hq,hroot⟩ := row_root_common_disc C k
  let r := min B.radius q
  have hr : 0 < r := lt_min B.radius_pos hq
  have hrB : r ≤ B.radius := min_le_left _ _
  have hrq : r ≤ q := min_le_right _ _
  refine ⟨r,hr,hrB,?_⟩
  intro j t ht χ o z hz
  have hzB := ball_subset_ball hrB hz
  have hp := B.phases z hzB
  have hfirst : AnalyticAt ℂ (frozenLowerFirst P k j χ o) z := by
    apply frozenLowerFirst_analytic
    intro hc
    have hk : k = 0 ∨ k = 4 ∨ k = 5 := by
      by_contra hh
      have hn : k ≠ 0 ∧ k ≠ 4 ∧ k ≠ 5 := by tauto
      simp [firstCoupling,hn.1,hn.2.1,hn.2.2] at hc
    have hzs := (B.shrink r hr hrB).phaseDisc.star_mem hz
    have hs := (hroot (star z) (ball_subset_ball hrq hzs) hk).1
    change AnalyticAt ℂ (fun w : ℂ => w+Beta.sq w) (star z)
    exact analyticAt_id.add hs
  have hband : AnalyticAt ℂ (frozenLowerBand P k j t o) z := by
    apply frozenLowerBand_analytic
    intro _
    exact rawOpeningWeight_analytic_ne P k j o ht hp.singular_ne.2.1 hp.singular_ne.2.2
      (hroot z (ball_subset_ball hrq hz))
  have hL : AnalyticAt ℂ (frozenLowerLens P k j t χ o) z := hfirst.mul hband
  exact (B.finiteOpenedLower_analytic j ht o hzB).mul
    (analyticAt_matrix_inv hL (frozenLowerLens_unit P k j t χ o z))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
