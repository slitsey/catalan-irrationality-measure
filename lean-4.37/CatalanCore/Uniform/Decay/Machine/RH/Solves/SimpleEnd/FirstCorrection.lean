module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteExact
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OffRealFactors

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def firstCoupling (k : Fin 6) (χ : ℂ) : ℂ := if k = 0 then 1 else if k = 4 ∨ k = 5 then χ else 0

def firstCorrection (P : Parameters) (k : Fin 6) (j : ℕ) (χ : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  (1+Matrix.single 1 0 (Beta.z₂ z^(2*(Beta.tuple P j o).g)*firstCoupling k χ))⁻¹

theorem firstCorrection_unit (P : Parameters) (k : Fin 6) (j : ℕ) (χ : ℂ) (o : Offset P) (z : ℂ) :
    IsUnit (firstCorrection P k j χ o z) :=
  matrix_inverse_unit (unit_elementary 1 0 (by norm_num) _)

theorem firstCorrection_analytic {P : Parameters} (k : Fin 6) (j : ℕ) (χ : ℂ) (o : Offset P)
    {z : ℂ} (hz : firstCoupling k χ ≠ 0 → AnalyticAt ℂ Beta.z₂ z) :
    AnalyticAt ℂ (firstCorrection P k j χ o) z := by
  by_cases hc : firstCoupling k χ = 0
  · have he : firstCorrection P k j χ o = fun _ => (1 : Mat) := by
      funext w
      simp [firstCorrection,hc]
    rw [he]
    exact analyticAt_const
  · have hcoef : AnalyticAt ℂ (fun w => Beta.z₂ w^(2*(Beta.tuple P j o).g)*firstCoupling k χ) z :=
      ((hz hc).zpow (Beta.z₂_ne_zero z)).mul analyticAt_const
    exact analyticAt_matrix_inv (ContourProof.elementary_analyticAt 1 0 hcoef)
      (unit_elementary 1 0 (by norm_num) _)

theorem firstCorrection_common_disc {P : Parameters} (C : Curve P) (k : Fin 6) :
    ∃ r > (0 : ℝ), ∀ j χ o, AnalyticOnNhd ℂ (firstCorrection P k j χ o)
      (ball (endpointCentre C k : ℂ) r) := by
  by_cases hk : k = 0 ∨ k = 4 ∨ k = 5
  · have hext : endpointCentre C k < -1 ∨ 1 < endpointCentre C k := by
      rcases hk with rfl|rfl|rfl
      · exact Or.inl C.order.1
      · exact Or.inr C.order.2.2.2.2.2.2.1
      · exact Or.inr (C.order.2.2.2.2.2.2.1.trans C.order.2.2.2.2.2.2.2)
    have hz : AnalyticAt ℂ Beta.z₂ (endpointCentre C k : ℂ) := by
      change AnalyticAt ℂ (fun z : ℂ => z+Beta.sq z) (endpointCentre C k : ℂ)
      simpa only [Pi.add_def,id_eq] using analyticAt_id.add (Weights.sq_analyticAt_real _ hext)
    obtain ⟨r,hr,hball⟩ := hz.exists_ball_analyticOnNhd
    exact ⟨r,hr,fun j χ o z hz => firstCorrection_analytic k j χ o (fun _ => hball z hz)⟩
  · refine ⟨1,by norm_num,?_⟩
    intro j χ o z _
    apply firstCorrection_analytic
    intro hc
    have hzero : firstCoupling k χ = 0 := by simp [firstCoupling,not_or.mp hk |>.1,not_or.mp hk |>.2]
    exact False.elim (hc hzero)

def finiteCorrectedUpper {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k)
    (j : ℕ) (t χ : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  finiteUpper E j t o z*firstCorrection P k j χ o z

theorem EndDisc.corrected_finite_exact_disc {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) :
    ∃ r > (0 : ℝ), r ≤ B.radius ∧ ∀ j : ℕ, 0 < j → ∀ t : ℂ, ‖t‖ = 1 →
      ∀ χ : ℂ, ∀ o : Offset P, ExactFrame (ball (endpointCentre C k : ℂ) r) (Beta.tuple P j o) t χ
        (rawFrame (finiteCorrectedUpper E j t χ o) (Beta.jump (Beta.tuple P j o) t χ (endpointCentre C k))) := by
  obtain ⟨hm,h0,h1⟩ := endpointCentre_regular C k
  obtain ⟨s,hs,hreg,hraw⟩ := common_raw_jump_disc hm h0 h1
  obtain ⟨q,hq,hcorr⟩ := firstCorrection_common_disc C k
  let r := min B.radius (min s q)
  have hr : 0 < r := lt_min B.radius_pos (lt_min hs hq)
  have hrB : r ≤ B.radius := min_le_left _ _
  have hrs : r ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hrq : r ≤ q := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,hrB,?_⟩
  intro j hj t ht χ o
  apply rawFrame_exact isOpen_ball
  · exact ⟨fun h => hreg.1 (ball_subset_ball hrs h),fun h => hreg.2.1 (ball_subset_ball hrs h),
      fun h => hreg.2.2 (ball_subset_ball hrs h)⟩
  · exact fun z hz => (B.finiteUpper_analytic j ht o (ball_subset_ball hrB hz)).mul
      (hcorr j χ o z (ball_subset_ball hrq hz))
  · exact fun z hz => (hraw (Beta.tuple P j o) t χ).1 z (ball_subset_ball hrs hz)
  · exact fun z hz => (B.finiteUpper_unit hj ht o (ball_subset_ball hrB hz)).mul
      (firstCorrection_unit P k j χ o z)
  · exact fun z _ => raw_jump_unit _ _ _ _ z
  · intro x hx
    exact Eventually.of_forall (fun w => ((hraw (Beta.tuple P j o) t χ).2 x (ball_subset_ball hrs hx) w).symm)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
