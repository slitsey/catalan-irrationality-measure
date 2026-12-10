module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Majorant
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Derivative

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

noncomputable def chartDensity {P : Parameters} (C : Curve P) (j : ℕ) (o : Offset P)
    (a : Fin 2) : ℂ → ℂ := inverseDensity C j (Beta.tuple P j o) (a.castLE (by decide))
  (rowExponent (Beta.tuple P j o) a) (rowDegree (Beta.tuple P j o) a)

structure DensityData {P : Parameters} (C : Curve P) where
  S : ℝ
  S_pos : 0 < S
  S_lt_one : S < 1
  M : ℝ
  M_one : 1 ≤ M
  K : ℝ
  K_one : 1 ≤ K
  start : ℕ
  orders : ∀ j ≥ start, ∀ o : Offset P, ∀ a : Fin 2,
    1 ≤ densityOrder (Beta.tuple P j o) a ∧ 1 ≤ (Beta.tuple P j o).h ∧ 0 ≤ (Beta.tuple P j o).g
  gauge : ∀ j a w, ‖w‖ ≤ S → AnalyticAt ℂ (inverseGauge C j a) w ∧
    ‖inverseGauge C j a w‖ ≤ M ^ j ∧ ‖(inverseGauge C j a w)⁻¹‖ ≤ M ^ j
  root : ∀ w, ‖w‖ ≤ S → AnalyticAt ℂ inverseRoot w ∧ inverseRoot w ≠ 0 ∧ 1 + inverseRoot w ≠ 0 ∧
    ‖(inverseRoot w)⁻¹‖ ≤ K ∧ ‖1 + inverseRoot w‖ ≤ K ∧ ‖(1 + inverseRoot w)⁻¹‖ ≤ K ∧
    (w ≠ 0 → Beta.sq w⁻¹ = w⁻¹ * inverseRoot w)
  rate : ∀ a : Fin 2, (densitySlope P a : ℝ) * Real.log S + (P.h0 : ℝ) * Real.log (1 + S) +
    (2 * Real.log M + (P.g0 : ℝ) * Real.log K) < 0

theorem densityData_exists {P : Parameters} (hP : Admissible P) (C : Curve P) :
    Nonempty (DensityData C) := by
  obtain ⟨rM, hrM, M, hM, hGauge⟩ := exists_inverseGauge_bound C
  obtain ⟨rK, hrK, K, hK, hRoot⟩ := exists_inverseRoot_bound
  obtain ⟨S, hS, hSmall, _, hRate⟩ := exists_density_decay_radius hP
    (2 * Real.log M + (P.g0 : ℝ) * Real.log K) (min rM (min rK 1))
    (lt_min hrM (lt_min hrK zero_lt_one))
  have hSM : S < rM := hSmall.trans_le (min_le_left _ _)
  have hSK : S < rK := hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hS1 : S < 1 := hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (eventually_density_orders hP)
  exact ⟨{
    S := S, S_pos := hS, S_lt_one := hS1, M := M, M_one := hM, K := K, K_one := hK,
    start := start, orders := hstart,
    gauge := fun j a w hw => hGauge j a w (hw.trans hSM.le),
    root := fun w hw => hRoot w (hw.trans hSK.le), rate := hRate
  }⟩

theorem DensityData.density_analytic {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (o : Offset P) (a : Fin 2) :
    AnalyticOnNhd ℂ (chartDensity C j o a) (ball (0 : ℂ) A.S) := by
  intro w hw
  have hwS : ‖w‖ < A.S := by simpa only [mem_ball, dist_zero_right] using hw
  have hq := A.root w hwS.le
  have hE := A.gauge j (a.castLE (by decide)) w hwS.le
  have h1 : 1 - w ≠ 0 := by
    intro he
    have hw1 : w = 1 := (sub_eq_zero.mp he).symm
    simp only [hw1, norm_one] at hwS
    linarith [A.S_lt_one]
  exact inverseDensity_analytic C j _ _ _ _ (by
    have hm := (A.orders j hj o a).1
    dsimp only [densityOrder] at hm
    omega)
    hE.1 hq.1 hq.2.1 hq.2.2.1 h1

theorem DensityData.density_zero {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (o : Offset P) (a : Fin 2) : chartDensity C j o a 0 = 0 := by
  exact inverseDensity_zero C j _ _ _ _ (by
    have hm := (A.orders j hj o a).1
    dsimp only [densityOrder] at hm
    omega)

theorem DensityData.density_bound {P : Parameters} {C : Curve P} (A : DensityData C)
    {j : ℕ} (hj : A.start ≤ j) (o : Offset P) (a : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ A.S) :
    ‖chartDensity C j o a w‖ ≤ densityMajorant P A.M A.K A.S j o a := by
  have hq := A.root w hw
  have ho := A.orders j hj o a
  exact inverseDensity_bound C j o a (by omega) (by omega) ho.2.2
    (zero_le_one.trans A.M_one) (A.gauge j _ w hw).2.1 hw hq.2.2.2.2.1
    hq.2.2.2.2.2.1 hq.2.2.2.1

theorem DensityData.majorant_decay {P : Parameters} {C : Curve P} (A : DensityData C)
    (hP : Admissible P) (o : Offset P) (a : Fin 2) :
    Tendsto (fun j : ℕ => densityMajorant P A.M A.K A.S j o a * A.M ^ j) atTop (𝓝 0) :=
  densityMajorant_decay hP o a (zero_lt_one.trans_le A.M_one)
    (zero_lt_one.trans_le A.K_one) A.S_pos (A.rate a)

#print axioms densityData_exists
#print axioms DensityData.density_analytic

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
