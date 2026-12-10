module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

open Filter Topology Set CatalanMeasure.Parametric

/-- The relative phases of the two physical weight systems. -/
noncomputable def relativePhases (κ κ' t t' : ℂ) : Fin 9 → Fin 4 → ℂ :=
  let q := (κ'⁻¹ ^ 2) / (κ⁻¹ ^ 2)
  let p := κ' ^ 2 / κ ^ 2
  let r := κ' / κ
  let s := t' / t
  ![![1, 1, 1, 1], ![1, 1, 1, 1], ![q, 1, p, 1], ![q, 1, p, 1],
    ![q, 1, r, r], ![q, 1, p, 1], ![q, 1, p, 1], ![s⁻¹, 1, s, 1], ![1, 1, 1, 1]]

theorem ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h
  rw [h, norm_zero] at hz
  exact zero_ne_one hz

/-- All relative multipliers are unit phases. -/
theorem relativePhases_norm (κ κ' t t' : ℂ)
    (hκ : ‖κ‖ = 1) (hκ' : ‖κ'‖ = 1) (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1) :
    ∀ I a, ‖relativePhases κ κ' t t' I a‖ = 1 := by
  intro I a
  fin_cases I <;> fin_cases a <;>
    simp [relativePhases, norm_div, norm_inv, norm_pow, hκ, hκ', ht, ht']

/-- The positive row weight is linear in its phase. -/
theorem rightWeight_relative (t t' z : ℂ) (ht : t ≠ 0) :
    rightWeight t' z = (t' / t) * rightWeight t z := by
  unfold rightWeight
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (t' / t * t) * (-(Real.pi * Complex.I) * (2 * Beta.sq z)⁻¹) := by rw [div_mul_cancel₀ _ ht]; ring
    _ = _ := by ring

/-- The physical weight functions differ by the displayed relative phases, at every point. -/
theorem weights_relative_eq (P : Parameters) (o : Offset P) (parity : Fin 2) (κ κ' t t' : ℂ)
    (hκ : κ ≠ 0) (hκ' : κ' ≠ 0) (ht : t ≠ 0) :
    ∀ I a z, weights P o parity κ' t' I a z =
      relativePhases κ κ' t t' I a * weights P o parity κ t I a z := by
  intro I a z
  have hq : (κ'⁻¹ ^ 2 / κ⁻¹ ^ 2) * κ⁻¹ ^ 2 = κ'⁻¹ ^ 2 :=
    div_mul_cancel₀ _ (pow_ne_zero 2 (inv_ne_zero hκ))
  have hp : (κ' ^ 2 / κ ^ 2) * κ ^ 2 = κ' ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hκ)
  have hr : (κ' / κ) * κ = κ' := div_mul_cancel₀ _ hκ
  have hs : offsetRow P o 0 z * rightWeight t' z =
      (t' / t) * (offsetRow P o 0 z * rightWeight t z) := by
    rw [rightWeight_relative t t' z ht]
    ring
  have hkk : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ
  have hkk2 : κ ^ 2 * κ⁻¹ ^ 2 = 1 := by rw [← mul_pow, hkk, one_pow]
  fin_cases I <;> fin_cases a <;> simp [weights, relativePhases, rightWeight_relative t t' z ht]
  all_goals ring_nf
  all_goals simp [mul_assoc, hkk, hkk2, hκ]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights



