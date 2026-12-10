module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.GaugeAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CommonDisc

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

def weightFactor (k : Fin 6) (t : ℂ) : ℂ := if k = 4 ∨ k = 5 then t else 1

theorem physicalBandWeight_factor (P : Parameters) (o : Offset P) (parity : Fin 2) (t z : ℂ) (k : Fin 6) :
    physicalBandWeight P o parity t z k = weightFactor k t * physicalBandWeight P o parity 1 z k := by
  fin_cases k <;> simp [physicalBandWeight, weightFactor, rightWeight, div_eq_mul_inv] <;> ring

theorem weightFactor_ne (k : Fin 6) {t : ℂ} (ht : t ≠ 0) : weightFactor k t ≠ 0 := by
  unfold weightFactor
  split_ifs
  · exact ht
  · exact one_ne_zero

theorem weightFactor_norm (k : Fin 6) {t : ℂ} (ht : ‖t‖ = 1) : ‖weightFactor k t‖ = 1 := by
  unfold weightFactor
  split_ifs <;> simp [ht]

structure ScalarPoint (P : Parameters) (k : Fin 6) (z : ℂ) : Prop where
  base_weight : ∀ (o : Offset P) (parity : Fin 2),
    AnalyticAt ℂ (fun w => physicalBandWeight P o parity 1 w k) z ∧ physicalBandWeight P o parity 1 z k ≠ 0
  offset_weight : ∀ (o : Offset P) (a : Fin 2),
    AnalyticAt ℂ (endpointD k P o a) z ∧ endpointD k P o a z ≠ 0

structure ScalarDisc {P : Parameters} (C : Curve P) (k : Fin 6) where
  radius : ℝ
  radius_pos : 0 < radius
  point : ∀ z ∈ ball (endpointCentre C k : ℂ) radius, ScalarPoint P k z

theorem scalar_disc_exists {P : Parameters} (C : Curve P) (k : Fin 6) : Nonempty (ScalarDisc C k) := by
  have hw (p : Offset P × Fin 2) := physicalBandWeight_germ C p.1 p.2 (t := 1) one_ne_zero k
  have hd (p : Offset P × Fin 2) := endpointD_germ C p.1 p.2 k
  obtain ⟨r,hr,hra,hrn⟩ := finite_analytic_nonzero_ball (fun p => (hw p).1) (fun p => (hw p).2)
  obtain ⟨s,hs,hsa,hsn⟩ := finite_analytic_nonzero_ball (fun p => (hd p).1) (fun p => (hd p).2)
  refine ⟨⟨min r s,lt_min hr hs,?_⟩⟩
  intro z hz
  have hzr := ball_subset_ball (min_le_left r s) hz
  have hzs := ball_subset_ball (min_le_right r s) hz
  exact ⟨fun o parity => ⟨hra (o,parity) z hzr,hrn (o,parity) z hzr⟩,
    fun o a => ⟨hsa (o,a) z hzs,hsn (o,a) z hzs⟩⟩

theorem ScalarPoint.actual_weight {P : Parameters} {k : Fin 6} {z : ℂ} (S : ScalarPoint P k z)
    (o : Offset P) (parity : Fin 2) {t : ℂ} (ht : t ≠ 0) :
    AnalyticAt ℂ (fun w => physicalBandWeight P o parity t w k) z ∧ physicalBandWeight P o parity t z k ≠ 0 := by
  have hbase := S.base_weight o parity
  have he : (fun w => physicalBandWeight P o parity t w k) =
      fun w => weightFactor k t * physicalBandWeight P o parity 1 w k := by
    funext w
    exact physicalBandWeight_factor P o parity t w k
  constructor
  · rw [he]
    exact analyticAt_const.mul hbase.1
  · rw [physicalBandWeight_factor]
    exact mul_ne_zero (weightFactor_ne k ht) hbase.2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
