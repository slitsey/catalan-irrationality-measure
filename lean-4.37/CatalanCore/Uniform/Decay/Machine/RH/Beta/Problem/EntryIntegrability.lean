module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.KernelBound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

noncomputable def innerBeta (B q : ℕ) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, betaKernel B q u s

theorem stronglyMeasurable_innerBeta (B q : ℕ) : StronglyMeasurable (innerBeta B q) := by
  have hm : Measurable (fun p : ℝ × ℝ => betaKernel B q p.1 p.2) := by
    unfold betaKernel
    fun_prop
  have heq : innerBeta B q = fun u => ∫ s in Icc (0 : ℝ) 1, betaKernel B q u s := by
    funext u
    unfold innerBeta
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact hm.stronglyMeasurable.integral_prod_right'

theorem integrand_eq_rowDensity_inner_of_exponents {p : Tuple}
    (hb : 0 ≤ p.b) (hq : 1 ≤ p.q) (hh : 0 ≤ p.h) (hC : 2 ≤ p.C)
    (r c : ℕ) (z : ℝ) :
    integrand p r c z = rowDensity ((r : ℤ) - p.g) (p.C.toNat + 1) p.h.toNat z *
      innerBeta (p.b + (c : ℤ)).toNat (p.q.toNat - 1) (tt z) := by
  have hC0 : 0 ≤ p.C := by omega
  have hCN : (p.C.toNat : ℤ) = p.C := Int.toNat_of_nonneg hC0
  have hQN : (p.q.toNat : ℤ) = p.q := Int.toNat_of_nonneg (by omega)
  have hpH (x : ℝ) : x ^ p.h = x ^ p.h.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hpC (x : ℝ) : x ^ (p.C - 1) = x ^ (p.C.toNat + 1 - 2) := by
    rw [← zpow_natCast]
    congr 1
    omega
  have hpB (x : ℝ) : x ^ (p.b + (c : ℤ)) = x ^ (p.b + (c : ℤ)).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hpQ (x : ℝ) : x ^ p.q = x ^ (p.q.toNat - 1 + 1) := by
    rw [← zpow_natCast]
    congr 1
    omega
  unfold integrand rowDensity innerBeta betaKernel
  simp_rw [hpH, hpC, hpB, hpQ]
  ring

theorem integrand_eq_rowDensity_inner {p : Tuple} (hp : p.Adm) (r c : ℕ) (z : ℝ) :
    integrand p r c z = rowDensity ((r : ℤ) - p.g) (p.C.toNat + 1) p.h.toNat z *
      innerBeta (p.b + (c : ℤ)).toNat (p.q.toNat - 1) (tt z) := by
  rcases hp with ⟨hn, hg, h2g, hb, hq, hh, hC⟩
  exact integrand_eq_rowDensity_inner_of_exponents (by omega) hq (by omega) (by omega) r c z

theorem integrable_integrand_of_exponents {p : Tuple}
    (hb : 0 ≤ p.b) (hq : 1 ≤ p.q) (hh : 0 ≤ p.h) (hC : 2 ≤ p.C)
    (r c : ℕ) (he : 0 ≤ (r : ℤ) - p.g + p.C - 1) (he' : (r : ℤ) - p.g ≤ p.C) :
    Integrable (integrand p r c) := by
  have hC0 : 0 ≤ p.C := by omega
  have hCN : (p.C.toNat : ℤ) = p.C := Int.toNat_of_nonneg hC0
  have hf : Integrable (rowDensity ((r : ℤ) - p.g) (p.C.toNat + 1) p.h.toNat) :=
    integrable_rowDensity (by omega) (by omega) (by omega)
  have hInner : StronglyMeasurable (fun z => innerBeta (p.b + (c : ℤ)).toNat
      (p.q.toNat - 1) (tt z)) :=
    (stronglyMeasurable_innerBeta _ _).comp_measurable (by unfold tt; fun_prop)
  have hi : Integrable (fun z => rowDensity ((r : ℤ) - p.g) (p.C.toNat + 1) p.h.toNat z *
      innerBeta (p.b + (c : ℤ)).toNat (p.q.toNat - 1) (tt z)) := by
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul hInner.aestronglyMeasurable)
    apply ae_of_all
    intro z
    change ‖rowDensity ((r : ℤ) - p.g) (p.C.toNat + 1) p.h.toNat z *
      innerBeta (p.b + (c : ℤ)).toNat (p.q.toNat - 1) (tt z)‖ ≤
      ‖rowDensity ((r : ℤ) - p.g) (p.C.toNat + 1) p.h.toNat z‖
    rw [norm_mul]
    have hbnd := norm_integral_betaKernel_le_one (p.b + (c : ℤ)).toNat (p.q.toNat - 1)
      ((le_abs_self _).trans (abs_tt_le_one z))
    simpa only [innerBeta, mul_one] using mul_le_mul_of_nonneg_left hbnd
      (norm_nonneg (rowDensity ((r : ℤ) - p.g) (p.C.toNat + 1) p.h.toNat z))
  have heq : integrand p r c = fun z => rowDensity ((r : ℤ) - p.g) (p.C.toNat + 1) p.h.toNat z *
      innerBeta (p.b + (c : ℤ)).toNat (p.q.toNat - 1) (tt z) :=
    funext (integrand_eq_rowDensity_inner_of_exponents hb hq hh hC r c)
  rw [heq]
  exact hi

theorem integrable_integrand {p : Tuple} (hp : p.Adm) (r c : ℕ) (hr : r ≤ p.n) :
    Integrable (integrand p r c) := by
  rcases hp with ⟨hn, hg, h2g, hb, hq, hh, hC⟩
  exact integrable_integrand_of_exponents (by omega) hq (by omega) (by omega) r c (by omega) (by omega)

#print axioms integrable_integrand

theorem integrable_weight_mul {f : ℝ → ℂ} (hf : Integrable f) (t k : ℂ) :
    Integrable (fun z => weight t k z * f z) := by
  let C : ℝ := 1 + ‖-(t * k) / 4‖ + ‖-t / 4‖
  have hw : ∀ z : ℝ, ‖weight t k z‖ ≤ C := by
    intro z
    unfold weight
    split_ifs
    · have hh : ‖(1 / 2 : ℂ)‖ ≤ (1 : ℝ) := by norm_num
      exact hh.trans (by dsimp [C]; linarith [norm_nonneg (-(t * k) / 4), norm_nonneg (-t / 4)])
    · dsimp [C]
      linarith [norm_nonneg (-(t * k) / 4), norm_nonneg (-t / 4)]
    · dsimp [C]
      linarith [norm_nonneg (-(t * k) / 4), norm_nonneg (-t / 4)]
  have hm : Measurable (weight t k) := by
    unfold weight
    exact Measurable.piecewise measurableSet_Iio measurable_const
      (Measurable.piecewise measurableSet_Iio measurable_const measurable_const)
  apply (hf.norm.const_mul C).mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  apply ae_of_all
  intro z
  change ‖weight t k z * f z‖ ≤ C * ‖f z‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hw z) (norm_nonneg _)

theorem integrable_entry_integrand {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (r c : ℕ) (hr : r ≤ p.n) :
    Integrable (fun z : ℝ => weight t k z * (integrand p r c z : ℂ)) :=
  integrable_weight_mul (integrable_integrand hp r c hr).ofReal t k

#print axioms integrable_entry_integrand

end CatalanCore.Uniform.Decay.Machine.RH.Beta
