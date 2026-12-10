module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelHolomorphic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ScalarBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.SqrtOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

noncomputable def rootNorm (H : ℂ → ℂ) (z : ℂ) : ℝ := ‖z + 1‖ ^ (1 / 2 : ℝ) * ‖H z‖ / 4

theorem norm_phaseRoot (H : ℂ → ℂ) (z : ℂ) : ‖phaseRoot H z‖ = rootNorm H z := by
  simp only [phaseRoot, rootNorm, norm_div, norm_mul, norm_ofNat]
  rw [show ‖(z + 1) ^ (1 / 2 : ℂ)‖ = ‖z + 1‖ ^ (1 / 2 : ℝ) by
    simpa using Complex.norm_cpow_real (z + 1) (1 / 2 : ℝ)]

/-- All scalar factors in the model and its inverse are bounded on a compact set away from the endpoint. -/
theorem CurveData.compact_scalar_bounds {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (p : Beta.Tuple) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ X.U) (hKm : ∀ z ∈ K, z ≠ -1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ K,
      ‖Beta.z₂ z ^ p.g‖ ≤ B ∧ ‖Beta.z₂ z ^ (-p.g)‖ ≤ B ∧
      ‖phaseRoot X.H z‖ ≤ B ∧ ‖phaseRoot X.H z‖⁻¹ ≤ B ∧
      ‖rowCoefficient p X.H rootCoefficient z‖ ≤ B ∧
      ‖rowCoefficient p X.H rootCoefficient z‖⁻¹ ≤ B ∧
      ‖Beta.sq z‖ ≤ B ∧ ‖Beta.sq z‖⁻¹ ≤ B := by
  let d := rowCoefficient p X.H rootCoefficient
  let w := rootNorm X.H
  let s : ℂ → ℝ := fun z => ‖z - 1‖ ^ (1 / 2 : ℝ) * ‖z + 1‖ ^ (1 / 2 : ℝ)
  let q : ℂ → ℝ := fun z => (2 * ‖z‖ + 1) ^ p.g.natAbs
  have hreg (z : ℂ) (hz : z ∈ K) : z ≠ 0 ∧ z ≠ 1 := by
    constructor
    · intro he; have hh := X.negative_re z (hKU hz); simpa [he] using hh
    · intro he; have hh := X.negative_re z (hKU hz); norm_num [he] at hh
  have hd (z : ℂ) (hz : z ∈ K) : AnalyticAt ℂ d z ∧ d z ≠ 0 :=
    rowCoefficient_germ p (X.analytic z (hKU hz)).2.1
      (rootCoefficient_analyticAt_left (X.negative_re z (hKU hz)))
      (hreg z hz).1 (hreg z hz).2 (X.coefficient_ne z (hKU hz))
      (rootCoefficient_ne_of_ne_one (hreg z hz).2)
  have hdc : ContinuousOn d K := fun z hz => (hd z hz).1.continuousAt.continuousWithinAt
  have hdic : ContinuousOn (fun z => (d z)⁻¹) K :=
    hdc.inv₀ (fun z hz => (hd z hz).2)
  have hHc : ContinuousOn X.H K := fun z hz => (X.analytic z (hKU hz)).2.1.continuousAt.continuousWithinAt
  have hw : ContinuousOn w K := by
    change ContinuousOn (fun z : ℂ => ‖z + 1‖ ^ (1 / 2 : ℝ) * ‖X.H z‖ / 4) K
    have hp : Continuous (fun z : ℂ => ‖z + 1‖ ^ (1 / 2 : ℝ)) := by fun_prop (disch := norm_num)
    exact (hp.continuousOn.mul hHc.norm).div_const 4
  have hw0 (z : ℂ) (hz : z ∈ K) : w z ≠ 0 := by
    dsimp [w, rootNorm]
    apply div_ne_zero
    · apply mul_ne_zero
      · exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr (by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (hKm z hz))) _)
      · exact norm_ne_zero_iff.mpr (X.coefficient_ne z (hKU hz))
    · norm_num
  have hwi : ContinuousOn (fun z => (w z)⁻¹) K := hw.inv₀ hw0
  have hs : Continuous s := by dsimp [s]; fun_prop (disch := norm_num)
  have hs0 (z : ℂ) (hz : z ∈ K) : s z ≠ 0 := by
    apply mul_ne_zero
    · exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hreg z hz).2)) _)
    · exact ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr (by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (hKm z hz))) _)
  have hsi : ContinuousOn (fun z => (s z)⁻¹) K := hs.continuousOn.inv₀ hs0
  have hq : Continuous q := by dsimp [q]; fun_prop
  let N : ℂ → ℝ := fun z => 1 + w z + (w z)⁻¹ + ‖d z‖ + ‖(d z)⁻¹‖ + s z + (s z)⁻¹ + q z
  have hN : ContinuousOn N K :=
    ((((((continuousOn_const.add hw).add hwi).add hdc.norm).add hdic.norm).add hs.continuousOn).add hsi).add hq.continuousOn
  obtain ⟨B, hbound⟩ := hK.exists_bound_of_continuousOn hN
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro z hz
  have hwz : 0 ≤ w z := by dsimp [w, rootNorm]; positivity
  have hsz : 0 ≤ s z := by dsimp [s]; positivity
  have hqz : 0 ≤ q z := by dsimp [q]; positivity
  have hn : N z ≤ max B 1 := (le_abs_self _).trans ((hbound z hz).trans (le_max_left _ _))
  have hparts : w z ≤ max B 1 ∧ (w z)⁻¹ ≤ max B 1 ∧ ‖d z‖ ≤ max B 1 ∧
      ‖(d z)⁻¹‖ ≤ max B 1 ∧ s z ≤ max B 1 ∧ (s z)⁻¹ ≤ max B 1 ∧ q z ≤ max B 1 := by
    dsimp [N] at hn
    repeat' constructor
    all_goals linarith [inv_nonneg.mpr hwz, inv_nonneg.mpr hsz, norm_nonneg (d z), norm_nonneg ((d z)⁻¹)]
  refine ⟨(norm_z₂_zpow_bound z p.g).trans hparts.2.2.2.2.2.2, ?_, ?_, ?_, hparts.2.2.1, ?_, ?_, ?_⟩
  · have hh : ‖Beta.z₂ z ^ (-p.g)‖ ≤ q z := by
      simpa only [Int.natAbs_neg, q] using norm_z₂_zpow_bound z (-p.g)
    exact hh.trans hparts.2.2.2.2.2.2
  · simpa only [norm_phaseRoot] using hparts.1
  · simpa only [norm_phaseRoot] using hparts.2.1
  · simpa only [norm_inv] using hparts.2.2.2.1
  · simpa only [norm_sq_factor, s] using hparts.2.2.2.2.1
  · simpa only [norm_sq_factor, s] using hparts.2.2.2.2.2.1

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
