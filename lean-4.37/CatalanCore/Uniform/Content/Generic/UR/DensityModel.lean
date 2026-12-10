module

public import CatalanCore.Uniform.Content.Generic.UR.DensityLadder
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Density, the cell model (C01 steps 8-9): the ladder of weighted closed counts is piecewise affine

On a structural cell the class types `i` (shapes of the local datum, constant on the cell) have weights
`W_i(x) = wa_i + wb_i x` (`x` times the label mass of the type, affine in `x`: the type regions are cut
out by the forms `φ_T`, `ψ_T` of `UR/Classes`) and closed rung counts and sums `n_i(v)`, `s_i(v)` that do
not depend on `x` (the integers `q_T(x)` are frozen on the cell).  The pooled count and sum are
`N(v;x) = Σ_i W_i(x) n_i(v)`, `S(v;x) = Σ_i W_i(x) s_i(v)`, the target is `H` (`x` times `H u`), and the
density is the ladder `Φ(x) = S(c-1;x) + (H - N(c-1;x)) c` at the cut `c = min{v : N(v;x) ≥ H}`.

* `CellModel`: the interface every row discharges (closed counts of its rung list on a cell).
* `CellModel.cut_exists`: the cut exists on the cell and lies in `[vlo, vhi]`.
* `CellModel.brk`: the decision roots (rational, finitely many).
* `CellModel.phi_affine`: `Φ` is affine with rational coefficients on every interval of the cell free of
  decision roots.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set

namespace CatalanCore.Uniform.Content.Generic.UR


/-- **A cell model.**  See the module docstring.  `vlo` bounds the rungs below (`n_low`), `vhi` is a
level at which the pooled count already reaches the target everywhere on the cell (`hi_ok`; the capacity
`Σ_C min(h, dim C) ≥ h` of Theorem UR at the cut). -/
structure CellModel (ι : Type) [Fintype ι] where
  l : ℝ
  r : ℝ
  wa : ι → ℚ
  wb : ι → ℚ
  n : ι → ℤ → ℕ
  s : ι → ℤ → ℤ
  H : ℚ
  vlo : ℤ
  vhi : ℤ
  H_pos : 0 < H
  n_mono : ∀ i, Monotone (n i)
  n_low : ∀ i v, v < vlo → n i v = 0
  W_nonneg : ∀ x ∈ Ioo l r, ∀ i, 0 ≤ (wa i : ℝ) + wb i * x
  hi_ok : ∀ x ∈ Ioo l r, (H : ℝ) ≤ ∑ i, ((wa i : ℝ) + wb i * x) * n i vhi

namespace CellModel

variable {ι : Type} [Fintype ι] (M : CellModel ι)

/-- The pooled count `N(v; x)`. -/
noncomputable def N (v : ℤ) (x : ℝ) : ℝ := ∑ i, ((M.wa i : ℝ) + M.wb i * x) * M.n i v

/-- The pooled sum `S(v; x)`. -/
noncomputable def S (v : ℤ) (x : ℝ) : ℝ := ∑ i, ((M.wa i : ℝ) + M.wb i * x) * M.s i v

/-- The density of the cell: the ladder at the cut (any cut; unique by `cutF_unique`). -/
noncomputable def phi (c : ℤ) (x : ℝ) : ℝ := ladF (fun v => M.N v x) (fun v => M.S v x) M.H c

lemma N_mono {x : ℝ} (hx : x ∈ Ioo M.l M.r) : Monotone (fun v => M.N v x) := by
  intro a b hab
  unfold N
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast M.n_mono i hab) (M.W_nonneg x hx i)

lemma N_low {x : ℝ} {v : ℤ} (hv : v < M.vlo) : M.N v x = 0 := by
  unfold N
  exact Finset.sum_eq_zero fun i _ => by rw [M.n_low i v hv]; simp

open Classical in
/-- **The cut exists** on the cell and lies in `[vlo, vhi]`. -/
theorem cut_exists {x : ℝ} (hx : x ∈ Ioo M.l M.r) :
    ∃ c : ℤ, M.vlo ≤ c ∧ c ≤ M.vhi ∧ IsCutF (fun v => M.N v x) (M.H : ℝ) c := by
  have hH : (0 : ℝ) < M.H := by exact_mod_cast M.H_pos
  have hmono := M.N_mono hx
  have hhi : (M.H : ℝ) ≤ M.N M.vhi x := M.hi_ok x hx
  have hvlohi : M.vlo ≤ M.vhi := by
    by_contra h
    push Not at h
    have := M.N_low (x := x) h
    rw [N] at this
    unfold N at hhi
    linarith
  -- the least `v` with `H ≤ N v x`
  obtain ⟨c, hc, hmin⟩ := Int.exists_least_of_bdd (P := fun v : ℤ => (M.H : ℝ) ≤ M.N v x)
    ⟨M.vlo, fun v hv => by
      by_contra h
      push Not at h
      have := M.N_low (x := x) h
      linarith⟩ ⟨M.vhi, hhi⟩
  have hclo : M.vlo ≤ c := by
    by_contra h
    push Not at h
    have := M.N_low (x := x) h
    linarith
  have hchi : c ≤ M.vhi := hmin M.vhi hhi
  exact ⟨c, hclo, hchi, hc, fun v hv => by
    by_contra h
    push Not at h
    exact absurd (hmin v h) (not_le.mpr hv)⟩

/-- The decision form `N(v; x) - H = dA v + dB v x` (rational coefficients). -/
def dA (v : ℤ) : ℚ := (∑ i, M.wa i * (M.n i v : ℚ)) - M.H

def dB (v : ℤ) : ℚ := ∑ i, M.wb i * (M.n i v : ℚ)

lemma N_sub_H (v : ℤ) (x : ℝ) : M.N v x - M.H = (M.dA v : ℝ) + (M.dB v : ℝ) * x := by
  unfold N dA dB
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Rat.cast_add]
  have e1 : (∑ i, ((M.wa i : ℝ) + M.wb i * x) * (M.n i v : ℝ)) =
      (∑ i, (M.wa i : ℝ) * (M.n i v : ℝ)) + x * ∑ i, (M.wb i : ℝ) * (M.n i v : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]; ring

/-- The decision roots of the cell: the roots of the non-constant forms `N(v;x) - H` for
`v ∈ [vlo, vhi]` (the only levels at which the cut can sit). -/
def brk : Set ℝ := {x | ∃ v ∈ Icc M.vlo M.vhi, M.dB v ≠ 0 ∧ (M.dA v : ℝ) + (M.dB v : ℝ) * x = 0}

lemma brk_rat : ∀ b ∈ M.brk, ∃ q : ℚ, (q : ℝ) = b := by
  rintro b ⟨v, -, hB, hb⟩
  refine ⟨-(M.dA v) / M.dB v, ?_⟩
  have : (M.dB v : ℝ) ≠ 0 := by exact_mod_cast hB
  push_cast
  field_simp
  linarith

lemma brk_finite : M.brk.Finite := by
  refine ((Set.finite_Icc M.vlo M.vhi).image (fun v : ℤ => (((-(M.dA v) / M.dB v : ℚ)) : ℝ))).subset ?_
  rintro b ⟨v, hv, hB, hb⟩
  refine ⟨v, hv, ?_⟩
  have : (M.dB v : ℝ) ≠ 0 := by exact_mod_cast hB
  push_cast
  field_simp
  linarith

/-- Sign of the decision at one level is constant on a root-free interval inside the cell. -/
private lemma sign_const {l' r' x₀ : ℝ} (hl : l' < x₀) (hr : x₀ < r') (v : ℤ)
    (hno : ∀ b ∈ M.brk, b ∉ Ioo l' r') (hv : v ∈ Icc M.vlo M.vhi) :
    (0 < M.N v x₀ - M.H → ∀ x, l' < x → x < r' → 0 < M.N v x - M.H) ∧
    (M.N v x₀ - M.H < 0 → ∀ x, l' < x → x < r' → M.N v x - M.H < 0) := by
  simp only [N_sub_H]
  by_cases hB : M.dB v = 0
  · have hB' : (M.dB v : ℝ) = 0 := by exact_mod_cast hB
    simp only [hB', zero_mul, add_zero]
    exact ⟨fun h _ _ _ => h, fun h _ _ _ => h⟩
  · have hno' : ∀ x, l' < x → x < r' → (M.dA v : ℝ) + (M.dB v : ℝ) * x ≠ 0 := fun x h1 h2 h3 =>
      hno x ⟨v, hv, hB, h3⟩ ⟨h1, h2⟩
    rcases affine_sign_const hno' with hp | hn
    · refine ⟨fun _ x h1 h2 => hp x h1 h2, fun h => ?_⟩
      exact absurd (hp x₀ hl hr) (not_lt.mpr h.le)
    · refine ⟨fun h => ?_, fun _ x h1 h2 => hn x h1 h2⟩
      exact absurd (hn x₀ hl hr) (not_lt.mpr h.le)

/-- **`Φ` is affine on every decision-free interval of the cell.**  The cut is constant there, and the
ladder `S(c-1) + (H - N(c-1)) c` has rational coefficients. -/
theorem phi_affine {l' r' : ℝ} (hl : M.l ≤ l') (hr : r' ≤ M.r) (hlr : l' < r')
    (hno : ∀ b ∈ M.brk, b ∉ Ioo l' r') :
    ∃ (c : ℤ) (A B : ℚ), ∀ x ∈ Ioo l' r', IsCutF (fun v => M.N v x) (M.H : ℝ) c ∧
      ladF (fun v => M.N v x) (fun v => M.S v x) (M.H : ℝ) c = (A : ℝ) + (B : ℝ) * x := by
  set x₀ : ℝ := (l' + r') / 2 with hx₀
  have hx₀l : l' < x₀ := by rw [hx₀]; linarith
  have hx₀r : x₀ < r' := by rw [hx₀]; linarith
  have hcell : ∀ x, l' < x → x < r' → x ∈ Ioo M.l M.r := fun x h1 h2 =>
    ⟨lt_of_le_of_lt hl h1, lt_of_lt_of_le h2 hr⟩
  obtain ⟨c, hclo, hchi, hcut⟩ := M.cut_exists (hcell x₀ hx₀l hx₀r)
  have hHc : ∀ x, l' < x → x < r' → (M.H : ℝ) ≤ M.N c x := by
    intro x h1 h2
    have hs := M.sign_const hx₀l hx₀r c hno ⟨hclo, hchi⟩
    rcases eq_or_lt_of_le hcut.1 with h | h
    · have h : (M.H : ℝ) = M.N c x₀ := h
      by_cases hB : M.dB c = 0
      · have hB' : (M.dB c : ℝ) = 0 := by exact_mod_cast hB
        have e1 := M.N_sub_H c x₀
        have e2 := M.N_sub_H c x
        simp only [hB', zero_mul, add_zero] at e1 e2
        have : M.N c x₀ - M.H = 0 := by rw [← h]; ring
        linarith
      · exact absurd ⟨c, ⟨hclo, hchi⟩, hB, by have := M.N_sub_H c x₀; rw [← h] at this; linarith⟩
          (fun hb => hno _ hb ⟨hx₀l, hx₀r⟩)
    · have := hs.1 (by linarith) x h1 h2
      linarith
  have hHc1 : ∀ x, l' < x → x < r' → M.N (c - 1) x < (M.H : ℝ) := by
    intro x h1 h2
    have hlt := hcut.2 (c - 1) (by omega)
    by_cases hv : c - 1 < M.vlo
    · rw [M.N_low hv]; exact_mod_cast M.H_pos
    · have hs := M.sign_const hx₀l hx₀r (c - 1) hno ⟨by omega, by omega⟩
      have := hs.2 (by linarith) x h1 h2
      linarith
  refine ⟨c, (∑ i, M.wa i * (M.s i (c - 1) : ℚ)) + (M.H - ∑ i, M.wa i * (M.n i (c - 1) : ℚ)) * c,
    (∑ i, M.wb i * (M.s i (c - 1) : ℚ)) + (0 - ∑ i, M.wb i * (M.n i (c - 1) : ℚ)) * c, fun x hx => ?_⟩
  have hxc := hcell x hx.1 hx.2
  refine ⟨isCutF_of_mono (M.N_mono hxc) (hHc x hx.1 hx.2) (hHc1 x hx.1 hx.2), ?_⟩
  have e1 : M.S (c - 1) x = ((∑ i, M.wa i * (M.s i (c - 1) : ℚ) : ℚ) : ℝ) +
      ((∑ i, M.wb i * (M.s i (c - 1) : ℚ) : ℚ) : ℝ) * x := by
    unfold S
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : M.N (c - 1) x = ((∑ i, M.wa i * (M.n i (c - 1) : ℚ) : ℚ) : ℝ) +
      ((∑ i, M.wb i * (M.n i (c - 1) : ℚ) : ℚ) : ℝ) * x := by
    unfold N
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [ladF_affine (A₁ := ((∑ i, M.wa i * (M.s i (c - 1) : ℚ) : ℚ) : ℝ))
    (B₁ := ((∑ i, M.wb i * (M.s i (c - 1) : ℚ) : ℚ) : ℝ))
    (A₂ := ((∑ i, M.wa i * (M.n i (c - 1) : ℚ) : ℚ) : ℝ))
    (B₂ := ((∑ i, M.wb i * (M.n i (c - 1) : ℚ) : ℚ) : ℝ)) (A₃ := (M.H : ℝ)) (B₃ := 0) (x := x) c e1 e2
    (by simp)]
  push_cast
  ring

end CellModel

end CatalanCore.Uniform.Content.Generic.UR
