module

public import CatalanCore.Uniform.Content.Generic.UR.RowCTPhase
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

@[expose] public section

/-! Integrating the tent on successive reciprocal periods. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Set Finset MeasureTheory
open scoped Interval

theorem rowCtTent_continuous : Continuous rowCtTent := by
  have h : Continuous (fun x : ℝ => min x (1-x)) := continuous_id.min (continuous_const.sub continuous_id)
  exact h.continuousOn.comp_fract'' (by norm_num)

private theorem rowCt_fract_between (k : ℕ) {x : ℝ} (h₀ : (k : ℝ)≤x) (h₁ : x<(k : ℝ)+1) :
    Int.fract x=x-k := by
  calc
    Int.fract x = Int.fract ((x-k)+(k : ℝ)) := congrArg Int.fract (by ring)
    _ = Int.fract (x-k) := Int.fract_add_natCast _ _
    _ = _ := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private theorem rowCtTent_left (k : ℕ) {x : ℝ} (h₀ : (k : ℝ)≤x) (h₁ : x≤(k : ℝ)+1/2) :
    rowCtTent x=x-k := by
  have hfrac := rowCt_fract_between k h₀ (by linarith)
  rw [rowCtTent, hfrac, min_eq_left (by linarith)]

private theorem rowCtTent_right (k : ℕ) {x : ℝ} (h₀ : (k : ℝ)+1/2≤x) (h₁ : x≤(k : ℝ)+1) :
    rowCtTent x=(k : ℝ)+1-x := by
  by_cases h : x=(k : ℝ)+1
  · rw [h, rowCtTent, Int.fract_add_one, Int.fract_natCast]
    simp
  · have hfrac := rowCt_fract_between k (by linarith) (lt_of_le_of_ne h₁ h)
    rw [rowCtTent, hfrac, min_eq_right (by linarith)]
    ring

private theorem rowCt_uIcc_pos {a b : ℝ} (ha : 0<a) (hab : a≤b) : (0 : ℝ)∉[[a,b]] := by
  rw [uIcc_of_le hab]
  exact fun h => (not_le_of_gt ha) h.1

theorem rowCtTent_integrable_interval {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun x => rowCtTent x * x^(-3 : ℤ)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact rowCtTent_continuous.continuousOn.mul
    (continuousOn_id.zpow₀ (-3) (fun x hx => Or.inl fun hz => rowCt_uIcc_pos ha hab (hz ▸ hx)))

private theorem rowCt_integral_affine {a b : ℝ} (ha : 0<a) (hab : a≤b) (α β : ℝ) :
    (∫ x in a..b, (α*x+β)*x^(-3 : ℤ)) = α*(a⁻¹-b⁻¹)+β/2*((a⁻¹)^2-(b⁻¹)^2) := by
  have hz := rowCt_uIcc_pos ha hab
  have hg : (∫ x in a..b, (α*x+β)*x^(-3 : ℤ)) =
      ∫ x in a..b, α*x^(-2 : ℤ)+β*x^(-3 : ℤ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : x≠0 := fun he => hz (he ▸ hx)
    simp only [zpow_neg, zpow_natCast]
    field_simp <;> ring
  rw [hg, intervalIntegral.integral_add
      ((intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hz)).const_mul _)
      ((intervalIntegral.intervalIntegrable_zpow (n := -3) (Or.inr hz)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_zpow (n := -2) (Or.inr ⟨by norm_num, hz⟩),
    integral_zpow (n := -3) (Or.inr ⟨by norm_num, hz⟩)]
  norm_num [zpow_neg, zpow_natCast] <;> ring

theorem rowCtTent_initialIntegral :
    (∫ x in (1/2 : ℝ)..1, rowCtTent x*x^(-3 : ℤ))=1/2 := by
  have heq : (∫ x in (1/2 : ℝ)..1, rowCtTent x*x^(-3 : ℤ)) =
      ∫ x in (1/2 : ℝ)..1, ((-1 : ℝ)*x+1)*x^(-3 : ℤ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1/2 : ℝ)≤1)] at hx
    have h := rowCtTent_right 0 (by simpa using hx.1) (by simpa using hx.2)
    dsimp only
    rw [h]
    push_cast
    ring
  rw [heq, rowCt_integral_affine (by norm_num) (by norm_num)]
  norm_num

theorem rowCtTent_periodIntegral {k : ℕ} (hk : 0<k) :
    (∫ x in (k : ℝ)..((k : ℝ)+1), rowCtTent x*x^(-3 : ℤ)) =
      1/(2*(k : ℝ))+1/(2*(k : ℝ)+2)-2/(2*(k : ℝ)+1) := by
  have h₀ : (0 : ℝ)<k := by exact_mod_cast hk
  have hab : (k : ℝ)≤(k : ℝ)+1/2 := by linarith
  have hbc : (k : ℝ)+1/2≤(k : ℝ)+1 := by linarith
  have hleft : (∫ x in (k : ℝ)..((k : ℝ)+1/2), rowCtTent x*x^(-3 : ℤ)) =
      ∫ x in (k : ℝ)..((k : ℝ)+1/2), ((1 : ℝ)*x+-(k : ℝ))*x^(-3 : ℤ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    dsimp only
    rw [rowCtTent_left k hx.1 hx.2]
    ring
  have hright : (∫ x in ((k : ℝ)+1/2)..((k : ℝ)+1), rowCtTent x*x^(-3 : ℤ)) =
      ∫ x in ((k : ℝ)+1/2)..((k : ℝ)+1), ((-1 : ℝ)*x+((k : ℝ)+1))*x^(-3 : ℤ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hbc] at hx
    dsimp only
    rw [rowCtTent_right k hx.1 hx.2]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (rowCtTent_integrable_interval h₀ hab)
      (rowCtTent_integrable_interval (by linarith) hbc), hleft, hright,
    rowCt_integral_affine h₀ hab, rowCt_integral_affine (by linarith) hbc]
  field_simp
  ring

/-- Grouping the alternating derivatives in pairs gives this finite harmonic identity. -/
theorem rowCtTent_partialIntegral {n : ℕ} (hn : 0<n) :
    (∫ x in (1/2 : ℝ)..(n : ℝ), rowCtTent x*x^(-3 : ℤ)) =
      2+2*(harmonic n : ℝ)-2*(harmonic (2*n) : ℝ)-1/(2*(n : ℝ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction j with
  | zero =>
    simp only [Nat.succ_eq_add_one, zero_add, Nat.cast_one, rowCtTent_initialIntegral]
    norm_num [harmonic_succ]
  | succ k ih =>
    let n := k+1
    have h₀ : 0<n := Nat.succ_pos _
    have hR : (1 : ℝ)≤n := by exact_mod_cast h₀
    change (∫ x in (1/2 : ℝ)..((n+1 : ℕ) : ℝ), rowCtTent x*x^(-3 : ℤ)) =
      2+2*(harmonic (n+1) : ℝ)-2*(harmonic (2*(n+1)) : ℝ)-1/(2*((n+1 : ℕ) : ℝ))
    rw [Nat.cast_add, Nat.cast_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (rowCtTent_integrable_interval (a := 1/2) (b := (n : ℝ)) (by norm_num) (by linarith))
        (rowCtTent_integrable_interval (a := (n : ℝ)) (b := (n : ℝ)+1) (by linarith) (by linarith)),
      rowCtTent_periodIntegral h₀]
    have hi := ih h₀
    change (∫ x in (1/2 : ℝ)..(n : ℝ), rowCtTent x*x^(-3 : ℤ)) =
      2+2*(harmonic n : ℝ)-2*(harmonic (2*n) : ℝ)-1/(2*(n : ℝ)) at hi
    rw [hi]
    have hidx : 2*(n+1)=2*n+1+1 := by omega
    rw [hidx, harmonic_succ (2*n+1), harmonic_succ (2*n), harmonic_succ n]
    push_cast
    field_simp
    ring

end CatalanCore.Uniform.Content.Generic.UR
