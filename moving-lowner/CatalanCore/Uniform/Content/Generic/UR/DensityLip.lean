module

public import CatalanCore.Uniform.Content.Generic.UR.DensityLadder
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Density, the ladder depends on the counts only, and is Lipschitz in them (per-prime error, C01 step 8)

For a rung family with counts `N(v)` (rungs `≤ v`) and sums `S(v) = v N(v) - Σ_{w<v} N(w)`, the ladder is
`T c - Σ_{vlo ≤ w < c} N(w)` at the cut `c` (`ladF_eq_LF`), and the cut maximises this concave function of
`c` (`LF_le_at_cut`).  Hence two count families that differ by at most `ε` on `[vlo, vhi)` have ladders that
differ by at most `ε (vhi - vlo)` (`ladF_lip`): this is the discrete-versus-continuum comparison of the
per-prime error (`|c_p - n Φ(p/n)| ≤ B n/p`), with `ε` the number of mis-sorted classes (`O(1)`) times the
largest count per class, and `vhi - vlo = O(1/x)`.
-/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-- `Σ_{vlo ≤ w < c} N w`. -/
def Lsum (N : ℤ → ℝ) (vlo c : ℤ) : ℝ := ∑ w ∈ Ico vlo c, N w

/-- `L(c) = T c - Σ_{vlo ≤ w < c} N w`. -/
def LF (N : ℤ → ℝ) (T : ℝ) (vlo c : ℤ) : ℝ := T * c - Lsum N vlo c

lemma Lsum_succ (N : ℤ → ℝ) {vlo w : ℤ} (hw : vlo ≤ w) : Lsum N vlo (w + 1) = Lsum N vlo w + N w := by
  unfold Lsum
  have : Ico vlo (w + 1) = insert w (Ico vlo w) := by
    ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [this, Finset.sum_insert (by simp), add_comm]

/-- **The ladder is `L` at the cut.** -/
theorem ladF_eq_LF {N S : ℤ → ℝ} {T : ℝ} {vlo : ℤ} (hlow : ∀ v, v < vlo → N v = 0)
    (hS : ∀ v, S v = v * N v - Lsum N vlo v) {c : ℤ} (hc : vlo ≤ c) :
    ladF N S T c = LF N T vlo c := by
  unfold ladF LF
  rw [hS]
  by_cases h : vlo ≤ c - 1
  · have : Lsum N vlo c = Lsum N vlo (c - 1) + N (c - 1) := by
      rw [← Lsum_succ N h]; congr 1; ring
    rw [this]; push_cast; ring
  · have hc1 : c - 1 < vlo := by omega
    have h0 : N (c - 1) = 0 := hlow _ hc1
    have e1 : Lsum N vlo (c - 1) = 0 := by unfold Lsum; rw [Finset.Ico_eq_empty (by omega)]; simp
    have e2 : Lsum N vlo c = 0 := by unfold Lsum; rw [Finset.Ico_eq_empty (by omega)]; simp
    rw [e1, e2, h0]; push_cast; ring

lemma LF_succ (N : ℤ → ℝ) (T : ℝ) {vlo w : ℤ} (hw : vlo ≤ w) :
    LF N T vlo (w + 1) = LF N T vlo w + (T - N w) := by
  unfold LF
  rw [Lsum_succ N hw]
  push_cast; ring

/-- **The cut maximises `L`.** -/
theorem LF_le_at_cut {N : ℤ → ℝ} (hN : Monotone N) {T : ℝ} {c : ℤ} (hc : IsCutF N T c) {vlo : ℤ}
    (hlo : vlo ≤ c) {c' : ℤ} (hc' : vlo ≤ c') : LF N T vlo c' ≤ LF N T vlo c := by
  rcases le_total c' c with h | h
  · -- below the cut `L` increases
    obtain ⟨k, hk⟩ := Int.exists_add_of_le h
    have key : ∀ k : ℕ, c' + k ≤ c → LF N T vlo c' ≤ LF N T vlo (c' + k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by push_cast at hk; omega)
        have h2 := LF_succ N T (vlo := vlo) (w := c' + k) (by omega)
        have h3 := hc.2 (c' + k) (by push_cast at hk; omega)
        have : c' + ((k + 1 : ℕ) : ℤ) = c' + k + 1 := by push_cast; ring
        rw [this, h2]; linarith
    have := key k (by omega)
    rwa [← hk] at this
  · obtain ⟨k, hk⟩ := Int.exists_add_of_le h
    have key : ∀ k : ℕ, LF N T vlo (c + k) ≤ LF N T vlo c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 := LF_succ N T (vlo := vlo) (w := c + k) (by omega)
        have h3 : T ≤ N (c + k) := le_trans hc.1 (hN (by omega))
        have : c + ((k + 1 : ℕ) : ℤ) = c + k + 1 := by push_cast; ring
        rw [this, h2]; linarith
    have := key k
    rwa [← hk] at this

lemma Lsum_diff {N N' : ℤ → ℝ} {vlo vhi c : ℤ} {ε : ℝ} (hε : 0 ≤ ε) (hlo : vlo ≤ c) (hc : c ≤ vhi)
    (hd : ∀ w, vlo ≤ w → w < vhi → |N w - N' w| ≤ ε) :
    |Lsum N vlo c - Lsum N' vlo c| ≤ ε * ((vhi - vlo : ℤ) : ℝ) := by
  unfold Lsum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∑ w ∈ Ico vlo c, |N w - N' w| ≤ ∑ w ∈ Ico vlo c, ε :=
    Finset.sum_le_sum fun w hw => hd w (Finset.mem_Ico.mp hw).1 (by have := (Finset.mem_Ico.mp hw).2; omega)
  refine this.trans ?_
  rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
  have h1 : ((c - vlo).toNat : ℝ) ≤ ((vhi - vlo : ℤ) : ℝ) := by
    have : ((c - vlo).toNat : ℤ) ≤ vhi - vlo := by omega
    exact_mod_cast this
  nlinarith

/-- **Lipschitz dependence of the ladder on the counts.**  Cuts `c`, `c'` in `[vlo, vhi]`, counts within
`ε` on `[vlo, vhi)`: the ladders differ by at most `ε (vhi - vlo)`. -/
theorem ladF_lip {N N' S S' : ℤ → ℝ} {T : ℝ} {vlo vhi c c' : ℤ} {ε : ℝ} (hε : 0 ≤ ε)
    (hN : Monotone N) (hN' : Monotone N') (hlow : ∀ v, v < vlo → N v = 0)
    (hlow' : ∀ v, v < vlo → N' v = 0) (hS : ∀ v, S v = v * N v - Lsum N vlo v)
    (hS' : ∀ v, S' v = v * N' v - Lsum N' vlo v) (hc : IsCutF N T c) (hc' : IsCutF N' T c')
    (h1 : vlo ≤ c) (h2 : c ≤ vhi) (h1' : vlo ≤ c') (h2' : c' ≤ vhi)
    (hd : ∀ w, vlo ≤ w → w < vhi → |N w - N' w| ≤ ε) :
    |ladF N S T c - ladF N' S' T c'| ≤ ε * ((vhi - vlo : ℤ) : ℝ) := by
  rw [ladF_eq_LF hlow hS h1, ladF_eq_LF hlow' hS' h1']
  have a1 := LF_le_at_cut hN hc h1 h1'
  have a2 := LF_le_at_cut hN' hc' h1' h1
  have d1 := Lsum_diff (N := N) (N' := N') (vlo := vlo) (vhi := vhi) (c := c') hε h1' h2' hd
  have d2 := Lsum_diff (N := N) (N' := N') (vlo := vlo) (vhi := vhi) (c := c) hε h1 h2 hd
  unfold LF at *
  rw [abs_le] at d1 d2 ⊢
  constructor <;> nlinarith [d1.1, d1.2, d2.1, d2.2]

end CatalanCore.Uniform.Content.Generic.UR
