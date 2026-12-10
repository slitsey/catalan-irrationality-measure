module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Phase
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Set

theorem between_of_avoids {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) {a b x₀ : ℝ} (hx₀ : x₀ ∈ s)
    (h₀ : a < f x₀ ∧ f x₀ < b) (ha : ∀ x ∈ s, f x ≠ a)
    (hb : ∀ x ∈ s, f x ≠ b) : ∀ x ∈ s, a < f x ∧ f x < b := by
  intro x hx
  constructor
  · by_contra hn
    obtain ⟨y,hy,he⟩ := hs.intermediate_value hx hx₀ hf ⟨le_of_not_gt hn,h₀.1.le⟩
    exact ha y hy he
  · by_contra hn
    obtain ⟨y,hy,he⟩ := hs.intermediate_value hx₀ hx hf ⟨h₀.2.le,le_of_not_gt hn⟩
    exact hb y hy he

/-- The open band phase stays in one fixed interval between successive multiples of pi. -/
theorem phase_strip {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (hne : s.Nonempty) (h : ∀ x ∈ s, Real.sin (f x) ≠ 0) :
    ∃ k : ℤ, ∀ x ∈ s, (k : ℝ)*Real.pi < f x ∧ f x < ((k : ℝ)+1)*Real.pi := by
  obtain ⟨x₀,hx₀⟩ := hne
  let k : ℤ := ⌊f x₀ / Real.pi⌋
  have hp := Real.pi_pos
  have hlo : (k : ℝ)*Real.pi ≤ f x₀ := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hhi : f x₀ < ((k : ℝ)+1)*Real.pi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have havoid : ∀ m : ℤ, ∀ x ∈ s, f x ≠ (m : ℝ)*Real.pi := by
    intro m x hx he
    exact h x hx (Real.sin_eq_zero_iff.mpr ⟨m,he.symm⟩)
  refine ⟨k,between_of_avoids hs hf hx₀ ⟨lt_of_le_of_ne hlo (Ne.symm (havoid k x₀ hx₀)),hhi⟩
    (havoid k) ?_⟩
  simpa only [Int.cast_add, Int.cast_one] using havoid (k+1)

/-- A continuous integer-valued real function is constant on a connected set. -/
theorem integer_values_constant {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (hi : ∀ x ∈ s, ∃ k : ℤ, f x = (k : ℝ)) :
    ∀ a ∈ s, ∀ b ∈ s, f a = f b := by
  have no_lt : ∀ a ∈ s, ∀ b ∈ s, ¬ f a < f b := by
    intro a ha b hb hab
    obtain ⟨k,hk⟩ := hi a ha
    obtain ⟨l,hl⟩ := hi b hb
    have hkl : k < l := by exact_mod_cast (show (k : ℝ) < (l : ℝ) by simpa [hk,hl] using hab)
    have hkl' : (k : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast (show k+1 ≤ l by omega)
    obtain ⟨x,hx,he⟩ := hs.intermediate_value ha hb hf
      (show (k : ℝ)+1/2 ∈ Icc (f a) (f b) by rw [hk,hl]; constructor <;> linarith)
    obtain ⟨m,hm⟩ := hi x hx
    have he' : (2*m : ℤ) = 2*k+1 := by
      have : (2 : ℝ)*(m : ℝ) = 2*(k : ℝ)+1 := by rw [← hm]; linarith
      exact_mod_cast this
    omega
  intro a ha b hb
  exact le_antisymm (le_of_not_gt (no_lt b hb a ha)) (le_of_not_gt (no_lt a ha b hb))

theorem gap_phase_constant {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (hne : s.Nonempty) (h : ∀ x ∈ s, Real.sin (f x) = 0) :
    ∃ k : ℤ, ∀ x ∈ s, f x = (k : ℝ)*Real.pi := by
  have hi : ∀ x ∈ s, ∃ k : ℤ, f x / Real.pi = (k : ℝ) := by
    intro x hx
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp (h x hx)
    refine ⟨k,?_⟩
    rw [← hk, mul_div_cancel_right₀ _ (ne_of_gt Real.pi_pos)]
  obtain ⟨a,ha⟩ := hne
  obtain ⟨k,hk⟩ := hi a ha
  refine ⟨k,fun x hx => ?_⟩
  have he := integer_values_constant hs (hf.div_const Real.pi) hi x hx a ha
  exact (div_eq_iff (ne_of_gt Real.pi_pos)).mp (he.trans hk)

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
