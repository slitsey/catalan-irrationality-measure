module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Infinity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Bornology

theorem integrable_mul_pow_bounded_source {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ) {R : ℝ}
    (hR : ∀ᵐ a ∂μ, ‖ψ a‖ ≤ R) (n : ℕ) :
    Integrable (fun a => f a * ψ a ^ n) μ := by
  induction n with
  | zero => simpa only [pow_zero, mul_one] using hf
  | succ n ih =>
    simpa only [pow_succ, mul_assoc] using integrable_mul_bounded_source hψ ih hR

/-- Vanishing moments are exactly the additional decay orders of a compact-source
Cauchy integral. -/
theorem tendsto_pow_mul_cauchyAlong {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ f : α → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ) {R : ℝ}
    (hR : ∀ᵐ a ∂μ, ‖ψ a‖ ≤ R) (n : ℕ)
    (hzero : ∀ c < n, (∫ a, f a * ψ a ^ c ∂μ) = 0) :
    Tendsto (fun z => z ^ (n + 1) * cauchyAlong μ ψ f z) (cobounded ℂ)
      (𝓝 (-∫ a, f a * ψ a ^ n ∂μ)) := by
  induction n generalizing f with
  | zero => simpa only [Nat.zero_add, pow_one, pow_zero, mul_one] using tendsto_mul_cauchyAlong hψ hf hR
  | succ n ih =>
    have hfψ := integrable_mul_bounded_source hψ hf hR
    have hs : ∀ c < n, (∫ a, (f a * ψ a) * ψ a ^ c ∂μ) = 0 := by
      intro c hc
      have hh := hzero (c + 1) (by omega)
      convert hh using 1
      congr 1
      funext a
      rw [pow_succ]
      ring
    have hh := ih hfψ hs
    have heq : (fun a => (f a * ψ a) * ψ a ^ n) = fun a => f a * ψ a ^ (n + 1) := by
      funext a
      rw [pow_succ]
      ring
    rw [heq] at hh
    apply hh.congr'
    have he : ∀ᶠ z : ℂ in cobounded ℂ, max (2 * R) 1 ≤ ‖z‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [he] with z hz
    have hz0 : (∫ a, f a ∂μ) = 0 := by simpa only [pow_zero, mul_one] using hzero 0 (by omega)
    have hid := cauchyAlong_first_identity hψ hf hR ((le_max_left _ _).trans hz)
      (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz))
    rw [hz0, sub_zero] at hid
    change z ^ (n + 1) * cauchyAlong μ ψ (fun a => f a * ψ a) z =
      z ^ (n + 1 + 1) * cauchyAlong μ ψ f z
    calc
      _ = z ^ (n + 1) * (z * cauchyAlong μ ψ f z) := by rw [hid]
      _ = _ := by simp only [pow_succ]; ring

#print axioms tendsto_pow_mul_cauchyAlong

end CatalanCore.Uniform.Decay.Machine.RH.Beta
