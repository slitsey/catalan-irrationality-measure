module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PhaseSign
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Intervals

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Set

/-- An algebraic sine sign and one endpoint value determine the phase strip.
The endpoint may be either end; no phase evaluation inside the band is needed. -/
theorem phase_between_neg_pi_zero_of_zero {f : ℝ → ℝ} {a b q : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hq : q ∈ Icc a b) (hq0 : f q = 0)
    (hs : ∀ x ∈ Ioo a b, Real.sin (f x) < 0) :
    ∀ x ∈ Ioo a b, -Real.pi < f x ∧ f x < 0 := by
  obtain ⟨k,hk⟩ := phase_strip isPreconnected_Ioo (hf.mono Ioo_subset_Icc_self)
    (nonempty_Ioo.mpr hab) (fun x hx => ne_of_lt (hs x hx))
  have hlo := nonnegative_closed_of_positive hab (hf.sub continuousOn_const)
    (f := fun x => f x-(k : ℝ)*Real.pi) (fun x hx => sub_pos.mpr (hk x hx).1) q hq
  have hhi := nonnegative_closed_of_positive hab (continuousOn_const.sub hf)
    (f := fun x => ((k : ℝ)+1)*Real.pi-f x) (fun x hx => sub_pos.mpr (hk x hx).2) q hq
  rw [hq0] at hlo hhi
  have hklo : (-1 : ℝ) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
  have hkhi : (k : ℝ) ≤ 0 := by nlinarith [Real.pi_pos]
  have hklo' : (-1 : ℤ) ≤ k := by exact_mod_cast hklo
  have hkhi' : k ≤ 0 := by exact_mod_cast hkhi
  have hkneg : k = -1 := by
    by_contra hn
    have hz : k = 0 := by omega
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
    have hr := hk x hx
    simp only [hz,Int.cast_zero,zero_mul,zero_add,one_mul] at hr
    exact (not_lt_of_gt (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2)) (hs x hx)
  intro x hx
  simpa only [hkneg,Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_add_cancel,
    zero_mul] using hk x hx

/-- A sine-positive branch is the reflected case of the same algebraic test. -/
theorem phase_between_zero_pi_of_zero {f : ℝ → ℝ} {a b q : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hq : q ∈ Icc a b) (hq0 : f q = 0)
    (hs : ∀ x ∈ Ioo a b, 0 < Real.sin (f x)) :
    ∀ x ∈ Ioo a b, 0 < f x ∧ f x < Real.pi := by
  have hh := phase_between_neg_pi_zero_of_zero hab hf.neg hq (by simp [hq0])
    (f := fun x => -f x) (by intro x hx; simpa only [Real.sin_neg,neg_lt_zero] using hs x hx)
  intro x hx
  have hx' := hh x hx
  constructor <;> linarith

#print axioms phase_between_neg_pi_zero_of_zero
#print axioms phase_between_zero_pi_of_zero

/-- One statement for either orientation: an endpoint multiple and the sign of
the shifted algebraic sine pin the entire open band to the adjacent strip. -/
theorem phase_strip_of_endpoint_multiple {f : ℝ → ℝ} {a b q : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hq : q ∈ Icc a b) (k : ℤ)
    (hqk : f q = (k : ℝ)*Real.pi) (upward : Bool)
    (hs : ∀ x ∈ Ioo a b, if upward then 0 < Real.sin (f x-(k : ℝ)*Real.pi)
      else Real.sin (f x-(k : ℝ)*Real.pi) < 0) :
    ∀ x ∈ Ioo a b, if upward then
      (k : ℝ)*Real.pi < f x ∧ f x < ((k : ℝ)+1)*Real.pi
      else ((k : ℝ)-1)*Real.pi < f x ∧ f x < (k : ℝ)*Real.pi := by
  cases upward with
  | false =>
    have hh := phase_between_neg_pi_zero_of_zero hab (hf.sub continuousOn_const) hq
      (f := fun x => f x-(k : ℝ)*Real.pi) (by rw [hqk,sub_self]) hs
    intro x hx
    have hh' := hh x hx
    constructor <;> nlinarith
  | true =>
    have hh := phase_between_zero_pi_of_zero hab (hf.sub continuousOn_const) hq
      (f := fun x => f x-(k : ℝ)*Real.pi) (by rw [hqk,sub_self]) hs
    intro x hx
    have hh' := hh x hx
    constructor <;> nlinarith

#print axioms phase_strip_of_endpoint_multiple

theorem endpoint_multiple_of_strip {f : ℝ → ℝ} {a b q : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hq : q ∈ Icc a b) (k : ℤ)
    (hs : ∀ x ∈ Ioo a b, (k : ℝ)*Real.pi < f x ∧ f x < ((k : ℝ)+1)*Real.pi)
    (he : ∃ m : ℤ, f q = (m : ℝ)*Real.pi) :
    f q = (k : ℝ)*Real.pi ∨ f q = ((k : ℝ)+1)*Real.pi := by
  obtain ⟨m,hm⟩ := he
  have hlo := nonnegative_closed_of_positive hab (hf.sub continuousOn_const)
    (f := fun x => f x-(k : ℝ)*Real.pi) (fun x hx => sub_pos.mpr (hs x hx).1) q hq
  have hhi := nonnegative_closed_of_positive hab (continuousOn_const.sub hf)
    (f := fun x => ((k : ℝ)+1)*Real.pi-f x) (fun x hx => sub_pos.mpr (hs x hx).2) q hq
  rw [hm] at hlo hhi
  have hmk : (k : ℝ) ≤ (m : ℝ) := by nlinarith [Real.pi_pos]
  have hkm : (m : ℝ) ≤ (k : ℝ)+1 := by nlinarith [Real.pi_pos]
  have hmk' : k ≤ m := by exact_mod_cast hmk
  have hkm' : m ≤ k+1 := by exact_mod_cast hkm
  have hm' : m = k ∨ m = k+1 := by omega
  rcases hm' with rfl | rfl
  · exact Or.inl hm
  · exact Or.inr (by simpa only [Int.cast_add,Int.cast_one] using hm)

#print axioms endpoint_multiple_of_strip

theorem endpoint_value_of_strip_and_cos {f : ℝ → ℝ} {a b q : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hq : q ∈ Icc a b) (k : ℤ)
    (hs : ∀ x ∈ Ioo a b, (k : ℝ)*Real.pi < f x ∧ f x < ((k : ℝ)+1)*Real.pi)
    (he : ∃ m : ℤ, f q = (m : ℝ)*Real.pi) (upper : Bool)
    (hc : if upper then Real.cos (f q)*Real.cos ((k : ℝ)*Real.pi) < 0
      else 0 < Real.cos (f q)*Real.cos ((k : ℝ)*Real.pi)) :
    f q = (if upper then ((k : ℝ)+1)*Real.pi else (k : ℝ)*Real.pi) := by
  have hstep : Real.cos (((k : ℝ)+1)*Real.pi) = -Real.cos ((k : ℝ)*Real.pi) := by
    rw [add_mul,one_mul,Real.cos_add_pi]
  obtain hl | hr := endpoint_multiple_of_strip hab hf hq k hs he
  · cases upper with
    | false => exact hl
    | true =>
      simp only [ite_true,hl] at hc
      nlinarith [sq_nonneg (Real.cos ((k : ℝ)*Real.pi))]
  · cases upper with
    | false =>
      simp only [Bool.false_eq_true,ite_false,hr,hstep] at hc
      nlinarith [sq_nonneg (Real.cos ((k : ℝ)*Real.pi))]
    | true => exact hr

#print axioms endpoint_value_of_strip_and_cos

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
