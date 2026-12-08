module

public import CatalanCore.Uniform.Content.Generic.UR.DensityError
public import CatalanCore.Uniform.Content.Generic.UR.Readoff

@[expose] public section

/-!
# Density, the per-prime error against `universal_readoff` (UR step 9, hbulk)

`readoff_ladder_close`: the ladder `readLadder` of the read-off rungs (pooled classes and `∞`, the right side of
`universal_readoff`) differs from `n Φ_M(p/n)` by at most `ε (vhi - vlo)`, when the pooled counts `readN` are
within `ε` of `n N(v; p/n)` on `[vlo, vhi)` (`ε = O(1)` mis-sorted classes times the largest count per class,
`vhi - vlo = O(1/x)`: `|c_p - n Φ(p/n)| ≤ B n/p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Finset

namespace CatalanCore.Uniform.Content.Generic.UR

lemma rcnt_mono (l : List ℤ) : Monotone (rcnt l) := by
  intro a b hab
  unfold rcnt
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega

lemma rcnt_below (l : List ℤ) (lo : ℤ) (hl : ∀ a ∈ l, lo ≤ a) {v : ℤ} (hv : v < lo) : rcnt l v = 0 := by
  unfold rcnt
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  have := hl a ha
  simp only [decide_eq_true_eq]; omega

section Main

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- **The per-prime error.**  See the module docstring. -/
theorem readoff_ladder_close {ι : Type} [Fintype ι] (M : CellModel ι) (hc : M.Cons)
    (T : List (UREntry v)) (TI : List (InfEntry v)) (kind : InfKind K) (F : NodeFamily) (n p h : ℕ)
    (hloI : ∀ a ∈ readInfRungs TI kind F n p h, M.vlo ≤ a)
    (hlo : ∀ r ∈ classLabels F p, ∀ a ∈ classRungs T F n p h r, M.vlo ≤ a)
    {x ε : ℝ} (hn : 0 < n) (hε : 0 ≤ ε)
    (hW : ∀ i, 0 ≤ (M.wa i : ℝ) + M.wb i * x) (hhi : (M.H : ℝ) ≤ M.N M.vhi x)
    (hh : (h : ℝ) = n * M.H) {c : ℤ} (hc1 : readN T TI kind F n p h (c - 1) < h)
    (hc2 : h ≤ readN T TI kind F n p h c) (hcap : h ≤ readN T TI kind F n p h M.vhi)
    (hd : ∀ w, M.vlo ≤ w → w < M.vhi →
      |(readN T TI kind F n p h w : ℝ) - n * M.N w x| ≤ ε)
    {c' : ℤ} (hcut : IsCutF (fun v => M.N v x) (M.H : ℝ) c') :
    |((readLadder T TI kind F n p h c : ℤ) : ℝ) -
        n * ladF (fun v => M.N v x) (fun v => M.S v x) (M.H : ℝ) c'| ≤ ε * ((M.vhi - M.vlo : ℤ) : ℝ) := by
  have hmono : Monotone (readN T TI kind F n p h) := by
    intro a b hab
    unfold readN
    exact Nat.add_le_add (rcnt_mono _ hab) (Finset.sum_le_sum fun r _ => rcnt_mono _ hab)
  have hlow : ∀ w, w < M.vlo → readN T TI kind F n p h w = 0 := by
    intro w hw
    unfold readN
    rw [rcnt_below _ _ hloI hw, Finset.sum_eq_zero fun r hr => rcnt_below _ _ (hlo r hr) hw]
    rfl
  have hSd : ∀ w, (readS T TI kind F n p h w : ℝ) =
      w * (readN T TI kind F n p h w : ℝ) - ∑ u ∈ Ico M.vlo w, (readN T TI kind F n p h u : ℝ) := by
    intro w
    unfold readS readN
    push_cast
    rw [rsum_cons _ M.vlo hloI w]
    have : ∀ r ∈ classLabels F p, ((rsum (classRungs T F n p h r) w : ℤ) : ℝ) =
        w * (rcnt (classRungs T F n p h r) w : ℝ) -
          ∑ u ∈ Ico M.vlo w, (rcnt (classRungs T F n p h r) u : ℝ) := fun r hr => by
      rw [rsum_cons _ M.vlo (hlo r hr) w]; push_cast; ring
    rw [Finset.sum_congr rfl this]
    push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Ico M.vlo w) (t := classLabels F p)] 
    ring
  have key := M.ladder_close hc (x := x) (n := (n : ℝ)) (ε := ε) (by exact_mod_cast hn) hε hW hhi
    (readN T TI kind F n p h) (readS T TI kind F n p h) hmono hlow hSd h hh hc1 hc2 hcap hd hcut
  simpa [readLadder] using key

end Main

end CatalanCore.Uniform.Content.Generic.UR
