module

public import CatalanCore.Uniform.Decay.Machine.Eval.Poly
public import CatalanCore.Uniform.Decay.Machine.Eval.Tube

@[expose] public section

/-!# DF05 pw-assemble: ball lemmas for the end charts

`fballSubset` soundness, soundness of the leg balls (`pointBall`, `velocityBall`, `pieceBall`) and of the
`τ`-cover of the segment `[0, τ*]`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.Eval

theorem fballSubset_sound {S : ℕ} (hS : 0 < S) {K D : FBall} (h : fballSubset K D = true) {z : ℂ}
    (hz : K.Contains S z) : D.Contains S z := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold fballSubset at h
  have h1 := of_decide_eq_true h
  have h2 : (|((K.re : ℝ) - D.re)| + |((K.im : ℝ) - D.im)|) ≤ (D.rad : ℝ) - K.rad := by
    have : (((K.re - D.re).natAbs : ℕ) : ℝ) + ((K.im - D.im).natAbs : ℕ) + (K.rad : ℝ) ≤ D.rad := by
      exact_mod_cast h1
    rw [Nat.cast_natAbs, Nat.cast_natAbs] at this
    push_cast at this
    simpa using (by linarith : (|((K.re : ℝ) - D.re)| + |((K.im : ℝ) - D.im)|) ≤ (D.rad : ℝ) - K.rad)
  unfold FBall.Contains at hz ⊢
  have e : z - D.cen S = (z - K.cen S) + (K.cen S - D.cen S) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖K.cen S - D.cen S‖ ≤ (|((K.re : ℝ) - D.re)| + |((K.im : ℝ) - D.im)|) / S := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, FBall.cen_re, FBall.cen_im]
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hS', ← add_div]
  have h4 : (|((K.re : ℝ) - D.re)| + |((K.im : ℝ) - D.im)|) / S ≤ ((D.rad : ℝ) - K.rad) / S :=
    div_le_div_of_nonneg_right h2 hS'.le
  have h5 : ((D.rad : ℝ) - K.rad) / S = (D.rad : ℝ) / S - (K.rad : ℝ) / S := sub_div _ _ _
  linarith

theorem Leg.point_eq (l : Leg) (t : ℝ) : l.point t = l.start + (t : ℂ) * l.velocity := by
  unfold Leg.point Leg.velocity
  cases l.shape <;> simp <;> ring

theorem int_half_err (a : ℤ) : |((a / 2 : ℤ) : ℝ) - (a : ℝ) / 2| ≤ 1 / 2 := by
  have h1 := Int.emod_add_mul_ediv a 2
  have h2 := Int.emod_nonneg a (by norm_num : (2 : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 2)
  have e : (a : ℝ) = ((a % 2 : ℤ) : ℝ) + 2 * ((a / 2 : ℤ) : ℝ) := by exact_mod_cast h1.symm
  have h4 : ((a % 2 : ℤ) : ℝ) ≥ 0 := by exact_mod_cast h2
  have h5 : ((a % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : a % 2 ≤ 1)
  rw [abs_le]; constructor <;> linarith

theorem tauCover_segment {S : ℕ} (hS : 0 < S) {t : FBall} {τs : ℂ} (h : t.Contains S τs) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (⟨t.re / 2, t.im / 2, t.rad + (t.l1 + 1) / 2 + 1⟩ : FBall).Contains S ((r : ℂ) * τs) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨hr0, hr1⟩ := hr
  unfold FBall.Contains at h ⊢
  have hcn := FBall.norm_cen_le hS t
  set c := t.cen S with hc
  set cc : ℂ := (⟨t.re / 2, t.im / 2, t.rad + (t.l1 + 1) / 2 + 1⟩ : FBall).cen S with hcc
  have hcc1 : ‖cc - c / 2‖ ≤ 1 / S := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a1 := int_half_err t.re
    have a2 := int_half_err t.im
    have e1 : (cc - c / 2).re = (((t.re / 2 : ℤ) : ℝ) - (t.re : ℝ) / 2) / S := by
      simp [hcc, hc, FBall.cen]; ring
    have e2 : (cc - c / 2).im = (((t.im / 2 : ℤ) : ℝ) - (t.im : ℝ) / 2) / S := by
      simp [hcc, hc, FBall.cen]; ring
    rw [e1, e2, abs_div, abs_div, abs_of_pos hS', ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hS'.le
  have e : (r : ℂ) * τs - cc = (r : ℂ) * (τs - c) + ((r : ℂ) - 1 / 2) * c - (cc - c / 2) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) hcc1).trans ?_
  have n1 : ‖(r : ℂ) * (τs - c)‖ ≤ (t.rad : ℝ) / S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    calc r * ‖τs - c‖ ≤ 1 * ((t.rad : ℝ) / S) := mul_le_mul hr1 h (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have n2 : ‖((r : ℂ) - 1 / 2) * c‖ ≤ (1 / 2) * ((t.l1 : ℝ) / S) := by
    rw [norm_mul]
    have : ‖(r : ℂ) - 1 / 2‖ ≤ 1 / 2 := by
      have e2 : (r : ℂ) - 1 / 2 = ((r - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    exact mul_le_mul this hcn (norm_nonneg _) (by norm_num)
  have h3 : (t.l1 : ℝ) ≤ 2 * (((t.l1 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : t.l1 ≤ 2 * ((t.l1 + 1) / 2))
  have h4 : (((t.rad + (t.l1 + 1) / 2 + 1 : ℕ) : ℝ)) / S =
      (t.rad : ℝ) / S + (((t.l1 + 1) / 2 : ℕ) : ℝ) / S + 1 / S := by push_cast; ring
  show _ ≤ (((t.rad + (t.l1 + 1) / 2 + 1 : ℕ) : ℝ)) / S
  rw [h4]
  have h5 : (1 / 2) * ((t.l1 : ℝ) / S) ≤ (((t.l1 + 1) / 2 : ℕ) : ℝ) / S := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hS'.le
  linarith


/-- The disc `|τ| ≤ R`, centred at `0`, with `R > 2 |τ*|` (the Krawczyk certificate of the chart is over it). -/
def tauDisc (t : FBall) : FBall := ⟨0, 0, 2 * (t.l1 + t.rad) + 1⟩

theorem tauDisc_contains_iff {S : ℕ} (t : FBall) (z : ℂ) :
    (tauDisc t).Contains S z ↔ ‖z‖ ≤ ((2 * (t.l1 + t.rad) + 1 : ℕ) : ℝ) / S := by
  unfold FBall.Contains tauDisc
  have : (⟨0, 0, 2 * (t.l1 + t.rad) + 1⟩ : FBall).cen S = 0 := by
    apply Complex.ext <;> simp [FBall.cen]
  rw [this, sub_zero]

theorem norm_le_of_contains {S : ℕ} (hS : 0 < S) {t : FBall} {τs : ℂ} (h : t.Contains S τs) :
    ‖τs‖ ≤ ((t.l1 + t.rad : ℕ) : ℝ) / S := by
  have h1 := FBall.norm_cen_le hS t
  have h2 : ‖τs‖ ≤ ‖t.cen S‖ + ‖τs - t.cen S‖ := by
    calc ‖τs‖ = ‖t.cen S + (τs - t.cen S)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h3 : ((t.l1 + t.rad : ℕ) : ℝ) / S = (t.l1 : ℝ) / S + (t.rad : ℝ) / S := by push_cast; ring
  rw [h3]
  unfold FBall.Contains at h
  linarith

theorem tauDisc_segment {S : ℕ} (hS : 0 < S) {t : FBall} {τs : ℂ} (h : t.Contains S τs) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : (tauDisc t).Contains S ((r : ℂ) * τs) := by
  rw [tauDisc_contains_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  have h1 := norm_le_of_contains hS h
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h2 : ((t.l1 + t.rad : ℕ) : ℝ) / S ≤ ((2 * (t.l1 + t.rad) + 1 : ℕ) : ℝ) / S :=
    div_le_div_of_nonneg_right (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (t.l1 + t.rad)]) hS'.le
  calc r * ‖τs‖ ≤ 1 * ‖τs‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
    _ ≤ _ := by linarith

theorem norm_le_half_tauDisc {S : ℕ} (hS : 0 < S) {t : FBall} {τs : ℂ} (h : t.Contains S τs) :
    ‖τs‖ ≤ (((2 * (t.l1 + t.rad) + 1 : ℕ) : ℝ) / S) / 2 := by
  have h1 := norm_le_of_contains hS h
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have : ((t.l1 + t.rad : ℕ) : ℝ) / S ≤ (((2 * (t.l1 + t.rad) + 1 : ℕ) : ℝ) / S) / 2 := by
    rw [div_div, div_le_div_iff₀ hS' (by positivity)]
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (t.l1 + t.rad)]
  linarith

end CatalanCore.Uniform.Decay.Machine
