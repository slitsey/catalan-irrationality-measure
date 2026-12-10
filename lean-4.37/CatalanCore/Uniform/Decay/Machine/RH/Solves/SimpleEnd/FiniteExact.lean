module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteFrame

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def finiteUpper {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k)
    (j : ℕ) (t : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  let N : ℂ := (P.n0*j : ℝ)
  let κ := gapPhase C j
  let parity : Fin 2 := ⟨j%2,Nat.mod_lt j (by norm_num)⟩
  place (sheetPlacement k)
    (finiteActive k j N κ E.f E.G E.A (fun w => physicalBandWeight P o parity t w k)
      (endpointD k P o 0) (endpointD k P o 1) z)
    (finiteSpectators k N κ E.H z)

theorem EndDisc.finiteUpper_analytic {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (D : EndDisc E) (j : ℕ) {t : ℂ} (ht : ‖t‖ = 1)
    (o : Offset P) {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) :
    AnalyticAt ℂ (finiteUpper E j t o) z := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hp := D.phases z hz
  have hs := D.scalars z hz
  exact place_analytic (sheetPlacement k)
    (finiteActive_analytic k j _ _ hp.f_analytic hp.G_analytic hp.A_analytic
      (hs.actual_weight o _ ht0).1 (hs.offset_weight o 0).1 (hs.offset_weight o 1).1)
    (finiteSpectators_analytic k _ _ hp.H_analytic)

theorem EndDisc.finiteUpper_unit {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (D : EndDisc E) {j : ℕ} (hj : 0 < j) {t : ℂ} (ht : ‖t‖ = 1)
    (o : Offset P) {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) :
    IsUnit (finiteUpper E j t o z) := by
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have hs := D.scalars z hz
  exact place_unit _
    (finiteActive_unit k _ hj hκ (hs.actual_weight o _ ht0).2
      (hs.offset_weight o 0).2 (hs.offset_weight o 1).2)
    (finiteSpectators_unit k _ _ z hκ)

theorem EndDisc.finite_exact_disc {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (D : EndDisc E) :
    ∃ r > (0 : ℝ), r ≤ D.radius ∧ ∀ j : ℕ, 0 < j → ∀ t : ℂ, ‖t‖ = 1 →
      ∀ χ : ℂ, ∀ o : Offset P, ExactFrame (ball (endpointCentre C k : ℂ) r) (Beta.tuple P j o) t χ
        (rawFrame (finiteUpper E j t o) (Beta.jump (Beta.tuple P j o) t χ (endpointCentre C k))) := by
  obtain ⟨hm,h0,h1⟩ := endpointCentre_regular C k
  obtain ⟨r,hr,hreg,hraw⟩ := common_raw_jump_disc hm h0 h1
  refine ⟨min D.radius r,lt_min D.radius_pos hr,min_le_left _ _,?_⟩
  intro j hj t ht χ o
  apply rawFrame_exact isOpen_ball
  · exact ⟨fun h => hreg.1 (ball_subset_ball (min_le_right _ _) h),
      fun h => hreg.2.1 (ball_subset_ball (min_le_right _ _) h),
      fun h => hreg.2.2 (ball_subset_ball (min_le_right _ _) h)⟩
  · exact fun z hz => D.finiteUpper_analytic j ht o (ball_subset_ball (min_le_left _ _) hz)
  · exact fun z hz => (hraw (Beta.tuple P j o) t χ).1 z (ball_subset_ball (min_le_right _ _) hz)
  · exact fun z hz => D.finiteUpper_unit hj ht o (ball_subset_ball (min_le_left _ _) hz)
  · exact fun z _ => raw_jump_unit _ _ _ _ z
  · intro x hx
    exact Eventually.of_forall (fun w =>
      ((hraw (Beta.tuple P j o) t χ).2 x (ball_subset_ball (min_le_right _ _) hx) w).symm)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

