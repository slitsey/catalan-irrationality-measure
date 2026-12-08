module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Set Filter Topology

/-- Finite extrema data: every stationary point is named or lies on a named
constant band. No interval sign check is part of this certificate. -/
structure CriticalList (f : ℝ → ℝ) (a b : ℝ) where
  points : Finset ℝ
  bands : List (ℝ × ℝ)
  stationary : ∀ x ∈ Ioo a b, deriv f x = 0 →
    x ∈ points ∨ ∃ iv ∈ bands, x ∈ Icc iv.1 iv.2
  band_constant : ∀ iv ∈ bands, ∀ x ∈ Icc iv.1 iv.2, f x = f iv.1

theorem CriticalList.maximum_named {f : ℝ → ℝ} {a b : ℝ} (h : CriticalList f a b)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ x ∈ Icc a b, IsMaxOn f (Icc a b) x ∧
      (x = a ∨ x = b ∨ x ∈ h.points ∨ ∃ iv ∈ h.bands, f x = f iv.1) := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hf
  refine ⟨x, hx, hmax, ?_⟩
  by_cases ha : x = a
  · exact Or.inl ha
  by_cases hb : x = b
  · exact Or.inr (Or.inl hb)
  have hxa : a < x := lt_of_le_of_ne hx.1 (Ne.symm ha)
  have hxb : x < b := lt_of_le_of_ne hx.2 hb
  have hder := (hmax.isLocalMax (Icc_mem_nhds hxa hxb)).deriv_eq_zero
  rcases h.stationary x ⟨hxa,hxb⟩ hder with hp | ⟨iv,hiv,hxi⟩
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr ⟨iv,hiv,h.band_constant iv hiv x hxi⟩))

/-- Endpoint, stationary-value and band-level tests imply the whole interval bound. -/
theorem CriticalList.le_of_values {f : ℝ → ℝ} {a b M : ℝ} (h : CriticalList f a b)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ M) (hb : f b ≤ M)
    (hp : ∀ x ∈ h.points, f x ≤ M) (hbands : ∀ iv ∈ h.bands, f iv.1 ≤ M) :
    ∀ x ∈ Icc a b, f x ≤ M := by
  obtain ⟨y, hy, hmax, hcase⟩ := h.maximum_named hab hf
  have hbound : f y ≤ M := by
    rcases hcase with rfl | rfl | hyP | ⟨iv,hiv,he⟩
    · exact ha
    · exact hb
    · exact hp y hyP
    · exact he.trans_le (hbands iv hiv)
  exact fun x hx => (hmax hx).trans hbound

/-- Strict finite tests yield a strict sign throughout the interval. -/
theorem CriticalList.lt_of_values {f : ℝ → ℝ} {a b M : ℝ} (h : CriticalList f a b)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a < M) (hb : f b < M)
    (hp : ∀ x ∈ h.points, f x < M) (hbands : ∀ iv ∈ h.bands, f iv.1 < M) :
    ∀ x ∈ Icc a b, f x < M := by
  obtain ⟨y, hy, hmax, hcase⟩ := h.maximum_named hab hf
  have hbound : f y < M := by
    rcases hcase with rfl | rfl | hyP | ⟨iv,hiv,he⟩
    · exact ha
    · exact hb
    · exact hp y hyP
    · exact he.trans_lt (hbands iv hiv)
  exact fun x hx => (hmax hx).trans_lt hbound

/-- Equality at an interval endpoint is allowed, but every interior value is strict
when all named interior critical values and constant-band values are strict. -/
theorem CriticalList.lt_interior_of_values {f : ℝ → ℝ} {a b M : ℝ} (h : CriticalList f a b)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ M) (hb : f b ≤ M)
    (hp : ∀ x ∈ h.points, f x < M) (hbands : ∀ iv ∈ h.bands, f iv.1 < M) :
    ∀ x ∈ Ioo a b, f x < M := by
  have hle := h.le_of_values hab hf ha hb (fun x hx => (hp x hx).le)
    (fun iv hiv => (hbands iv hiv).le)
  intro x hx
  have hxM := hle x ⟨hx.1.le,hx.2.le⟩
  by_contra hn
  have he : f x = M := le_antisymm hxM (le_of_not_gt hn)
  have hm : IsMaxOn f (Icc a b) x := fun y hy => (hle y hy).trans_eq he.symm
  have hd := (hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)).deriv_eq_zero
  rcases h.stationary x hx hd with hxP | ⟨iv,hiv,hxi⟩
  · exact (ne_of_lt (hp x hxP)) he
  · exact (ne_of_lt ((h.band_constant iv hiv x hxi).trans_lt (hbands iv hiv))) he

def CriticalList.neg {f : ℝ → ℝ} {a b : ℝ} (h : CriticalList f a b) :
    CriticalList (-f) a b where
  points := h.points
  bands := h.bands
  stationary := by
    intro x hx hd
    rw [deriv.neg] at hd
    exact h.stationary x hx (neg_eq_zero.mp hd)
  band_constant := by
    intro iv hiv x hx
    exact congrArg Neg.neg (h.band_constant iv hiv x hx)

theorem CriticalList.ge_of_values {f : ℝ → ℝ} {a b M : ℝ} (h : CriticalList f a b)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : M ≤ f a) (hb : M ≤ f b)
    (hp : ∀ x ∈ h.points, M ≤ f x) (hbands : ∀ iv ∈ h.bands, M ≤ f iv.1) :
    ∀ x ∈ Icc a b, M ≤ f x := by
  have hh := h.neg.le_of_values hab hf.neg (neg_le_neg ha) (neg_le_neg hb)
    (fun x hx => neg_le_neg (hp x hx)) (fun iv hiv => neg_le_neg (hbands iv hiv))
  intro x hx
  exact neg_le_neg_iff.mp (hh x hx)

theorem CriticalList.gt_interior_of_values {f : ℝ → ℝ} {a b M : ℝ} (h : CriticalList f a b)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : M ≤ f a) (hb : M ≤ f b)
    (hp : ∀ x ∈ h.points, M < f x) (hbands : ∀ iv ∈ h.bands, M < f iv.1) :
    ∀ x ∈ Ioo a b, M < f x := by
  have hh := h.neg.lt_interior_of_values hab hf.neg (neg_le_neg ha) (neg_le_neg hb)
    (fun x hx => neg_lt_neg (hp x hx)) (fun iv hiv => neg_lt_neg (hbands iv hiv))
  intro x hx
  exact neg_lt_neg_iff.mp (hh x hx)

/-- The probe complementarity equations give its level without an interval hypothesis. -/
theorem probe_complementarity {x₁ x₂ ζ κ ρ u : ℝ}
    (hwidth : x₂-x₁ = ζ^2) (hlevel : ρ = 2*u+κ^2) (hcomp : κ*ζ = 0) :
    2*u ≤ ρ ∧ (x₁ < x₂ → ρ = 2*u) := by
  refine ⟨by nlinarith [sq_nonneg κ], ?_⟩
  intro hopen
  have hζ : ζ ≠ 0 := by intro hz; rw [hz] at hwidth; nlinarith
  have hκ : κ = 0 := (mul_eq_zero.mp hcomp).resolve_right hζ
  simpa only [hκ, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hlevel

theorem probe_bound_of_max {U : ℝ → ℝ} {x₁ x₂ ζ κ ρ : ℝ}
    (hwidth : x₂-x₁ = ζ^2) (hlevel : ρ = 2*U x₁+κ^2) (hcomp : κ*ζ = 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, U x ≤ U x₁) :
    ∀ x ∈ Icc (0 : ℝ) 1, 2*U x ≤ ρ := by
  have hh := (probe_complementarity hwidth hlevel hcomp).1
  intro x hx
  linarith [hmax x hx]

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
