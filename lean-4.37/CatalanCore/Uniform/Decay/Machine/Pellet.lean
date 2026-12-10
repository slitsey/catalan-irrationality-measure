module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!# Pellet's theorem for complex polynomials (DF05 T62)

Argument principle by the logarithmic derivative. On a circle `|z - c| = r` where the `k`-th Taylor term
dominates the rest, `W'/W - k/(z-c) = (log g)'` for `g = W / (w_k (z-c)^k)`, which takes values in the
right half plane, so `∮ W'/W = 2πi k`. By the factorisation of `W`, `∮ W'/W = 2πi (number of roots inside)`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Pellet

open Polynomial Complex Metric Set MeasureTheory
open scoped Real

/-! ## Roots outside, inside -/

theorem inv_sub_outside {c ζ : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r < ‖ζ - c‖) :
    circleIntegral (fun z => (z - ζ)⁻¹) c r = 0 := by
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr Set.countable_empty ?_ ?_
  · refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
    have hz' : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hzζ : z = ζ := by simpa [sub_eq_zero] using h0
    rw [hzζ] at hz'
    linarith
  · intro z hz
    have hz' : ‖z - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hz.1
    have hne : z - ζ ≠ 0 := fun h0 => by
      have hzζ : z = ζ := sub_eq_zero.mp h0
      rw [hzζ] at hz'
      linarith
    exact (differentiableAt_id.sub_const ζ).inv hne

theorem multiset_inv_sum (c : ℂ) (r : ℝ) (hr : 0 < r) (s : Multiset ℂ)
    (hs : ∀ ζ ∈ s, ‖ζ - c‖ ≠ r) :
    CircleIntegrable (fun z => (s.map fun ζ => (z - ζ)⁻¹).sum) c r ∧
    circleIntegral (fun z => (s.map fun ζ => (z - ζ)⁻¹).sum) c r =
      2 * π * I * ((s.filter fun ζ => ‖ζ - c‖ < r).card : ℂ) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.filter_zero, Multiset.card_zero,
      Nat.cast_zero, mul_zero]
    exact ⟨circleIntegrable_const 0 c r, by simp [circleIntegral]⟩
  | cons ζ s ih =>
    obtain ⟨hint, hval⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have hζ : ‖ζ - c‖ ≠ r := hs ζ (Multiset.mem_cons_self ζ s)
    have hcont : ContinuousOn (fun z : ℂ => (z - ζ)⁻¹) (sphere c r) := by
      refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
      have hzζ : z = ζ := by simpa [sub_eq_zero] using h0
      rw [hzζ, mem_sphere_iff_norm] at hz
      exact hζ hz
    have hf : CircleIntegrable (fun z : ℂ => (z - ζ)⁻¹) c r :=
      ContinuousOn.circleIntegrable hr.le hcont
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hf.add hint, ?_⟩
    rw [circleIntegral.integral_add hf hint, hval]
    rcases lt_or_gt_of_ne hζ with hlt | hgt
    · rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball, dist_eq_norm] using hlt)]
      simp [Multiset.filter_cons, hlt] <;> ring
    · have hnot : ¬ ‖ζ - c‖ < r := not_lt.mpr hgt.le
      rw [inv_sub_outside hr.le hgt]
      simp [Multiset.filter_cons, hnot]

/-! ## The circle integral of the logarithmic derivative -/

theorem circle_facts (W Rm : ℂ[X]) (c : ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ) (a : ℂ)
    (hW : ∀ z, W.eval z = a * (z - c) ^ k + Rm.eval z)
    (hb : ∀ z, ‖z - c‖ = r → ‖Rm.eval z‖ < ‖a * (z - c) ^ k‖) :
    ∀ z, ‖z - c‖ = r →
      a * (z - c) ^ k ≠ 0 ∧ W.eval z ≠ 0 ∧ W.eval z / (a * (z - c) ^ k) ∈ slitPlane := by
    intro z hz
    have hD : a * (z - c) ^ k ≠ 0 := by
      intro h0
      have h1 := hb z hz
      rw [h0, norm_zero] at h1
      exact absurd h1 (not_lt.mpr (norm_nonneg _))
    have hg : W.eval z / (a * (z - c) ^ k) = 1 + Rm.eval z / (a * (z - c) ^ k) := by
      rw [hW z, add_div, div_self hD]
    have hlt : ‖Rm.eval z / (a * (z - c) ^ k)‖ < 1 := by
      rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hD)).mpr (hb z hz)
    have hsl : W.eval z / (a * (z - c) ^ k) ∈ slitPlane := by
      rw [hg]; exact mem_slitPlane_of_norm_lt_one hlt
    refine ⟨hD, ?_, hsl⟩
    intro h0
    rw [h0, zero_div] at hsl
    exact slitPlane_ne_zero hsl rfl

theorem circle_logDeriv_eq (W Rm : ℂ[X]) (c : ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ) (a : ℂ)
    (hW : ∀ z, W.eval z = a * (z - c) ^ k + Rm.eval z)
    (hb : ∀ z, ‖z - c‖ = r → ‖Rm.eval z‖ < ‖a * (z - c) ^ k‖) :
    circleIntegral (fun z => W.derivative.eval z / W.eval z) c r = 2 * π * I * k := by
  have hsph := circle_facts W Rm c r hr k a hW hb
  have hmem : ∀ θ : ℝ, ‖circleMap c r θ - c‖ = r := fun θ => by
    have h1 := circleMap_mem_sphere c hr.le θ
    rwa [mem_sphere_iff_norm] at h1
  have hne : ∀ θ : ℝ, circleMap c r θ - c ≠ 0 := fun θ h0 => by
    have h1 := hmem θ
    rw [h0, norm_zero] at h1
    exact hr.ne h1
  -- the integrand of the part without the pole at the centre
  have hderiv : ∀ θ : ℝ, HasDerivAt
      (fun θ => Complex.log (W.eval (circleMap c r θ) / (a * (circleMap c r θ - c) ^ k)))
      (circleMap 0 r θ * I *
        (W.derivative.eval (circleMap c r θ) / W.eval (circleMap c r θ) -
          (k : ℂ) / (circleMap c r θ - c))) θ := by
    intro θ
    obtain ⟨hD, hV, hsl⟩ := hsph _ (hmem θ)
    have ha : a ≠ 0 := left_ne_zero_of_mul hD
    have hzc := hne θ
    have h1 : HasDerivAt (fun z : ℂ => z - c) 1 (circleMap c r θ) := (hasDerivAt_id _).sub_const c
    have hDd : HasDerivAt (fun z : ℂ => a * (z - c) ^ k)
        (a * (k * (circleMap c r θ - c) ^ (k - 1))) (circleMap c r θ) := by
      have h2 := (h1.pow k).const_mul a
      simpa using h2
    have hg : HasDerivAt (fun z : ℂ => W.eval z / (a * (z - c) ^ k))
        ((W.derivative.eval (circleMap c r θ) * (a * (circleMap c r θ - c) ^ k) -
          W.eval (circleMap c r θ) * (a * (k * (circleMap c r θ - c) ^ (k - 1)))) /
          (a * (circleMap c r θ - c) ^ k) ^ 2) (circleMap c r θ) :=
      (Polynomial.hasDerivAt W _).div hDd hD
    have h3 := (hg.scomp θ (hasDerivAt_circleMap c r θ)).clog_real hsl
    refine h3.congr_deriv ?_
    have hfac : a * (k * (circleMap c r θ - c) ^ (k - 1)) =
        a * (circleMap c r θ - c) ^ k * ((k : ℂ) / (circleMap c r θ - c)) := by
      rcases k with _ | n
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        field_simp
        ring
    simp only [Function.comp_apply, smul_eq_mul]
    rw [hfac]
    field_simp
  have hFc0 : Continuous fun θ : ℝ =>
      W.derivative.eval (circleMap c r θ) / W.eval (circleMap c r θ) -
        (k : ℂ) / (circleMap c r θ - c) := by
    refine Continuous.sub ?_ ?_
    · exact ((Polynomial.continuous W.derivative).comp (continuous_circleMap c r)).div
        ((Polynomial.continuous W).comp (continuous_circleMap c r)) fun θ => (hsph _ (hmem θ)).2.1
    · exact continuous_const.div ((continuous_circleMap c r).sub continuous_const) hne
  have hFc : Continuous fun θ : ℝ => circleMap 0 r θ * I *
      (W.derivative.eval (circleMap c r θ) / W.eval (circleMap c r θ) -
        (k : ℂ) / (circleMap c r θ - c)) :=
    ((continuous_circleMap 0 r).mul continuous_const).mul hFc0
  have hFTC : ∫ θ in (0:ℝ)..2 * π, circleMap 0 r θ * I *
      (W.derivative.eval (circleMap c r θ) / W.eval (circleMap c r θ) -
        (k : ℂ) / (circleMap c r θ - c)) = 0 := by
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
      (fun θ _ => hderiv θ) (hFc.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π))
    rw [key]
    have hp : circleMap c r (2 * π) = circleMap c r 0 := by simpa using periodic_circleMap c r 0
    simp only [hp, sub_self]
  have hFi : CircleIntegrable
      (fun z => W.derivative.eval z / W.eval z - (k : ℂ) / (z - c)) c r := by
    rw [circleIntegrable_def]
    exact hFc0.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π)
  have hFint : circleIntegral
      (fun z => W.derivative.eval z / W.eval z - (k : ℂ) / (z - c)) c r = 0 := by
    unfold circleIntegral
    simp only [deriv_circleMap, smul_eq_mul]
    exact hFTC
  have hkInt : CircleIntegrable (fun z : ℂ => (k : ℂ) * (z - c)⁻¹) c r := by
    refine ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul ?_)
    refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
    have hzc : z = c := by simpa [sub_eq_zero] using h0
    rw [mem_sphere_iff_norm, hzc, sub_self, norm_zero] at hz
    exact hr.ne hz
  calc circleIntegral (fun z => W.derivative.eval z / W.eval z) c r
      = circleIntegral (fun z => (W.derivative.eval z / W.eval z - (k : ℂ) / (z - c)) +
          (k : ℂ) * (z - c)⁻¹) c r := by
        refine circleIntegral.integral_congr hr.le fun z _ => ?_
        simp only [div_eq_mul_inv]; ring
    _ = 0 + (k : ℂ) * (2 * π * I) := by
        rw [circleIntegral.integral_add hFi hkInt, hFint,
          circleIntegral.integral_const_mul (k : ℂ) (fun z => (z - c)⁻¹) c r,
          circleIntegral.integral_sub_center_inv c hr.ne']
    _ = 2 * π * I * k := by ring

/-! ## Pellet -/

theorem pellet_both (W : ℂ[X]) (c : ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ)
    (h : ∑ j ∈ (Finset.range (W.natDegree + 1)).erase k,
        ‖(W.comp (X + C c)).coeff j‖ * r ^ j <
      ‖(W.comp (X + C c)).coeff k‖ * r ^ k) :
    (∀ z, ‖z - c‖ = r → W.eval z ≠ 0) ∧ (W.roots.filter fun z => ‖z - c‖ < r).card = k := by
  have hTdeg : (W.comp (X + C c)).natDegree = W.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hexp : ∀ z, W.eval z = ∑ j ∈ Finset.range (W.natDegree + 1),
      (W.comp (X + C c)).coeff j * (z - c) ^ j := by
    intro z
    have h1 := Polynomial.eval_eq_sum_range (p := W.comp (X + C c)) (z - c)
    rw [hTdeg] at h1
    rw [← h1, eval_comp]
    simp
  have hpos : 0 < ‖(W.comp (X + C c)).coeff k‖ * r ^ k :=
    lt_of_le_of_lt (Finset.sum_nonneg fun j _ => by positivity) h
  have ha : (W.comp (X + C c)).coeff k ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hk : k ∈ Finset.range (W.natDegree + 1) := by
    by_contra hk
    apply ha
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [hTdeg]
    simp only [Finset.mem_range, not_lt] at hk
    omega
  obtain ⟨a, ha_def⟩ : ∃ a, a = (W.comp (X + C c)).coeff k := ⟨_, rfl⟩
  obtain ⟨Rm, hRm⟩ : ∃ Rm : ℂ[X], Rm = W - C a * (X - C c) ^ k := ⟨_, rfl⟩
  rw [← ha_def] at h
  have hW : ∀ z, W.eval z = a * (z - c) ^ k + Rm.eval z := by
    intro z; simp [hRm]
  have hRmeval : ∀ z, Rm.eval z = ∑ j ∈ (Finset.range (W.natDegree + 1)).erase k,
      (W.comp (X + C c)).coeff j * (z - c) ^ j := by
    intro z
    have h1 := Finset.add_sum_erase (Finset.range (W.natDegree + 1))
      (fun j => (W.comp (X + C c)).coeff j * (z - c) ^ j) hk
    have h2 := hW z
    rw [hexp z, ← h1, ← ha_def] at h2
    exact (add_left_cancel h2).symm
  have hb : ∀ z, ‖z - c‖ = r → ‖Rm.eval z‖ < ‖a * (z - c) ^ k‖ := by
    intro z hz
    rw [hRmeval z, norm_mul, norm_pow, hz]
    calc ‖∑ j ∈ (Finset.range (W.natDegree + 1)).erase k,
          (W.comp (X + C c)).coeff j * (z - c) ^ j‖
        ≤ ∑ j ∈ (Finset.range (W.natDegree + 1)).erase k,
          ‖(W.comp (X + C c)).coeff j * (z - c) ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ (Finset.range (W.natDegree + 1)).erase k,
          ‖(W.comp (X + C c)).coeff j‖ * r ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_pow, hz]
      _ < ‖a‖ * r ^ k := h
  have hint := circle_logDeriv_eq W Rm c r hr k a hW hb
  have hfacts := circle_facts W Rm c r hr k a hW hb
  have hroots : ∀ ζ ∈ W.roots, ‖ζ - c‖ ≠ r := by
    intro ζ hζ hζr
    have hWne : W ≠ 0 := by
      intro h0
      have := (hfacts ζ hζr).2.1
      rw [h0] at this
      simp at this
    exact (hfacts ζ hζr).2.1 ((mem_roots hWne).mp hζ)
  have hsplit := IsAlgClosed.splits W
  have heq : Set.EqOn (fun z => W.derivative.eval z / W.eval z)
      (fun z => (W.roots.map fun ζ => (z - ζ)⁻¹).sum) (sphere c r) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    simp only
    rw [hsplit.eval_derivative_div_eval_of_ne_zero (hfacts z hz).2.1]
    simp [one_div]
  rw [circleIntegral.integral_congr hr.le heq,
    (multiset_inv_sum c r hr W.roots hroots).2] at hint
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have := mul_left_cancel₀ h2pi hint
  exact ⟨fun z hz => (hfacts z hz).2.1, by exact_mod_cast this⟩

theorem pellet (W : ℂ[X]) (c : ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ)
    (h : ∑ j ∈ (Finset.range (W.natDegree + 1)).erase k,
        ‖(W.comp (X + C c)).coeff j‖ * r ^ j <
      ‖(W.comp (X + C c)).coeff k‖ * r ^ k) :
    (W.roots.filter fun z => ‖z - c‖ < r).card = k :=
  (pellet_both W c r hr k h).2

/-- The same count in the closed disc: there is no root on the circle. -/
theorem pellet_closed (W : ℂ[X]) (c : ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ)
    (h : ∑ j ∈ (Finset.range (W.natDegree + 1)).erase k,
        ‖(W.comp (X + C c)).coeff j‖ * r ^ j <
      ‖(W.comp (X + C c)).coeff k‖ * r ^ k) :
    (W.roots.filter fun z => ‖z - c‖ ≤ r).card = k := by
  obtain ⟨hno, hcount⟩ := pellet_both W c r hr k h
  rw [← hcount]
  congr 1
  refine Multiset.filter_congr fun z hz => ?_
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  constructor
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd ((mem_roots hWne).mp hz) (hno z heq)
  · exact fun hlt => hlt.le

end CatalanCore.Uniform.Decay.Machine.Pellet
