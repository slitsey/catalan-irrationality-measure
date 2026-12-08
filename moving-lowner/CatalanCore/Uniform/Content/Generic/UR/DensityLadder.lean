module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Density, generic ladder layer (C01 steps 8-9, C44 Theorem T parts 1-2)

The ladder of a pooled count family, with no row or class structure.  `N v` is the pooled count of
rungs `≤ v` (the `n(v)` of `UR/Rungs`), `S v` their sum, `T` the target `H h`.

* `IsCutF N T c`: `c = min{v : N v ≥ T}`.  `cutF_unique`, `isCutF_of_mono` (two inequalities at `c` and
  `c - 1` suffice for a monotone `N`).
* `ladF N S T c = S (c-1) + (T - N (c-1)) c` (the ladder of `UR/WF`, in count-function form).
* `affine_sign_const`: an affine function with no root on an interval has constant strict sign, so a
  decision `T ≤ N v` is constant on a root-free interval (cell form of the cut).
* Translation covariance (Theorem T, proof step 1): `cutF_shift` (the cut moves by `D` when the counts
  move by `D` in `v` and by `ΔT` in value, and the target by `ΔT`) and `ladF_shift`:
  `ladF N' S' T' (c + D) = ladF N S T c + D T + G` when `S' (v + D) = S v + D N v + G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CatalanCore.Uniform.Content.Generic.UR

section Ladder

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `c` is the cut: the least integer `v` with `N v ≥ T`. -/
def IsCutF (N : ℤ → R) (T : R) (c : ℤ) : Prop := T ≤ N c ∧ ∀ v : ℤ, v < c → N v < T

/-- The ladder `S(c-1) + (T - N(c-1)) c`. -/
def ladF (N S : ℤ → R) (T : R) (c : ℤ) : R := S (c - 1) + (T - N (c - 1)) * (c : R)

theorem cutF_unique {N : ℤ → R} {T : R} {c c' : ℤ} (h : IsCutF N T c) (h' : IsCutF N T c') :
    c = c' := by
  rcases lt_trichotomy c c' with hc | hc | hc
  · exact absurd h.1 (not_le.mpr (h'.2 c hc))
  · exact hc
  · exact absurd h'.1 (not_le.mpr (h.2 c' hc))

theorem isCutF_of_mono {N : ℤ → R} (hN : Monotone N) {T : R} {c : ℤ} (h1 : T ≤ N c)
    (h2 : N (c - 1) < T) : IsCutF N T c :=
  ⟨h1, fun v hv => lt_of_le_of_lt (hN (by omega)) h2⟩

/-- Cell form of the ladder: for a fixed cut `c` it is `S(c-1) + (T - N(c-1)) c`, so it is affine
whenever `S(c-1)`, `N(c-1)`, `T` are (the cut being constant on the cell). -/
theorem ladF_affine {N S : ℤ → R} {T : R} (c : ℤ) {A₁ B₁ A₂ B₂ A₃ B₃ x : R}
    (hS : S (c - 1) = A₁ + B₁ * x) (hN : N (c - 1) = A₂ + B₂ * x) (hT : T = A₃ + B₃ * x) :
    ladF N S T c = (A₁ + (A₃ - A₂) * (c : R)) + (B₁ + (B₃ - B₂) * (c : R)) * x := by
  unfold ladF
  rw [hS, hN, hT]
  ring

private lemma sign_aux {A B a b l r : R} (ha : l < a) (hb : b < r) (hla : a < r) (hlb : l < b)
    (h1 : A + B * a < 0) (h2 : 0 < A + B * b) : ∃ x, l < x ∧ x < r ∧ A + B * x = 0 := by
  set t : R := -(A + B * a) / ((A + B * b) - (A + B * a)) with ht
  have hden : 0 < (A + B * b) - (A + B * a) := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hden]; linarith
  refine ⟨a + t * (b - a), ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have : t * ((A + B * b) - (A + B * a)) = -(A + B * a) := by
      rw [ht]; exact div_mul_cancel₀ _ hden.ne'
    nlinarith

/-- An affine function with no root on an interval has constant strict sign there. -/
theorem affine_sign_const {A B l r : R} (hno : ∀ x, l < x → x < r → A + B * x ≠ 0) :
    (∀ x, l < x → x < r → 0 < A + B * x) ∨ (∀ x, l < x → x < r → A + B * x < 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x₁, h1l, h1r, h1⟩, ⟨x₂, h2l, h2r, h2⟩⟩ := hcon
  have p1 : A + B * x₁ < 0 := lt_of_le_of_ne h1 (hno x₁ h1l h1r)
  have p2 : 0 < A + B * x₂ := lt_of_le_of_ne h2 (Ne.symm (hno x₂ h2l h2r))
  -- the sign flips between x₁ and x₂ in some order; use the root of the affine function
  rcases lt_trichotomy x₁ x₂ with h | h | h
  · obtain ⟨x, hx1, hx2, hx⟩ := sign_aux (l := l) (r := r) h1l h2r h1r h2l p1 p2
    exact hno x hx1 hx2 hx
  · subst h; linarith
  · -- B changes sign orientation: apply to -A, -B
    have q1 : (-A) + (-B) * x₂ < 0 := by linarith
    have q2 : 0 < (-A) + (-B) * x₁ := by linarith
    obtain ⟨x, hx1, hx2, hx⟩ := sign_aux (A := -A) (B := -B) (l := l) (r := r) h2l h1r h2r h1l q1 q2
    exact hno x hx1 hx2 (by linarith)

/-! ### Translation covariance (Theorem T, proof step 1) -/

/-- **The cut shifts uniformly.**  If the counts at the shifted parameter are the old counts moved by `D`
in `v` and by `ΔT` in value, and the target moved by `ΔT`, the cut moves by `D`. -/
theorem cutF_shift {N N' : ℤ → R} {T T' ΔT : R} {c : ℤ} (D : ℤ) (h : IsCutF N T c)
    (hN : ∀ v, N' (v + D) = N v + ΔT) (hT : T' = T + ΔT) : IsCutF N' T' (c + D) := by
  refine ⟨?_, fun v hv => ?_⟩
  · rw [hN, hT]; linarith [h.1]
  · have := h.2 (v - D) (by omega)
    have e := hN (v - D)
    rw [show v - D + D = v by ring] at e
    rw [e, hT]; linarith

/-- **The ladder shifts by `D T + G`.**  If the sums satisfy `S' (v + D) = S v + D N v + G` (each old
rung moves by `D`, the new rungs contribute `G`), then the ladder at the shifted cut is the old ladder
plus `D T + G`: the cut shift `D` and the target `T` are all that enter, besides `G`. -/
theorem ladF_shift {N N' S S' : ℤ → R} {T T' ΔT G : R} {c : ℤ} (D : ℤ)
    (hN : ∀ v, N' (v + D) = N v + ΔT) (hT : T' = T + ΔT)
    (hS : ∀ v, S' (v + D) = S v + (D : R) * N v + G) :
    ladF N' S' T' (c + D) = ladF N S T c + (D : R) * T + G := by
  unfold ladF
  have e1 := hS (c - 1)
  have e2 := hN (c - 1)
  rw [show c + D - 1 = c - 1 + D by ring, e1, e2, hT]
  push_cast
  ring

end Ladder

end CatalanCore.Uniform.Content.Generic.UR
