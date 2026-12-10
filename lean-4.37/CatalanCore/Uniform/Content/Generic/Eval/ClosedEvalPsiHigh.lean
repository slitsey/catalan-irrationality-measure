module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalTrigamma
public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalZeta

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

open CatalanCore.Uniform.Content.Generic.UR (psi1R)

private theorem digammaTerm_remainder {t u : ℝ} (ht : |t| ≤ 1 / 2)
    (hu : 7 / 2 ≤ u) (D : ℕ) :
    |(1 / u - 1 / (u + t)) -
      ∑ j ∈ Finset.range D, ((-1 : ℝ) ^ j * t ^ (j + 1)) * (u⁻¹) ^ (j + 2)| ≤
      ((1 / 7 : ℝ) ^ D) * (u⁻¹) ^ 2 := by
  have hu' : 0 < u := by linarith
  have htu : 0 < u + t := by linarith [(abs_le.mp ht).1]
  have hh := term_expand u t hu' htu D
  have hs : (∑ j ∈ Finset.range D, ((-1 : ℝ) ^ j * t ^ (j + 1)) * (u⁻¹) ^ (j + 2)) =
      ∑ j ∈ Finset.range D, (-1) ^ j * t ^ (j + 1) / u ^ (j + 2) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [inv_pow, div_eq_mul_inv]
  rw [hs, hh, add_sub_cancel_left]
  have hv : |t| / u ≤ 1 / 7 := by rw [div_le_iff₀ hu']; linarith
  have hlinear : |t| * u ≤ u + t := by
    nlinarith [mul_le_mul_of_nonneg_right ht hu'.le, (abs_le.mp ht).1]
  have hlast : |t| / (u * (u + t)) ≤ (u⁻¹) ^ 2 := by
    rwa [inv_pow, div_le_iff₀ (mul_pos hu' htu),
      show (u ^ 2)⁻¹ * (u * (u + t)) = (u + t) / u by field_simp,
      le_div_iff₀ hu']
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (mul_pos (pow_pos hu' _) htu), pow_succ, pow_succ]
  calc
    _ = (|t| / u) ^ D * (|t| / (u * (u + t))) := by
      rw [abs_mul, abs_pow, div_pow]
      field_simp [hu'.ne', htu.ne']
      <;> ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hv D) hlast (by positivity) (by positivity)

noncomputable def digammaPoly (t : ℝ) (D : ℕ) : ℝ :=
  ∑ j ∈ Finset.range D, ((-1 : ℝ) ^ j * t ^ (j + 1)) * zT (j + 2)

private theorem digammaPoly_hasSum (t : ℝ) (D : ℕ) :
    HasSum (fun n : ℕ => ∑ j ∈ Finset.range D, ((-1 : ℝ) ^ j * t ^ (j + 1)) *
      ((((n : ℝ) + 7 / 2)⁻¹) ^ (j + 2))) (digammaPoly t D) := by
  induction D with
  | zero => simp [digammaPoly]
  | succ D ih =>
    simp only [digammaPoly, Finset.sum_range_succ] at ih ⊢
    exact ih.add ((summable_zT (show 2 ≤ D + 2 by omega)).hasSum.mul_left _)

theorem digamma_taylor_general {t : ℝ} (ht : |t| ≤ 1 / 2) (D : ℕ) :
    |psiR (7 / 2 + t) - psiR (7 / 2) - digammaPoly t D| ≤ (1 / 7 : ℝ) ^ D := by
  let u := fun n : ℕ => (n : ℝ) + 7 / 2
  let f := fun n : ℕ => 1 / u n - 1 / (u n + t)
  let e := fun n : ℕ => f n - ∑ j ∈ Finset.range D, ((-1 : ℝ) ^ j * t ^ (j + 1)) *
    (u n)⁻¹ ^ (j + 2)
  let B := fun n : ℕ => ((1 / 7 : ℝ) ^ D) * (u n)⁻¹ ^ 2
  have hx : 0 < (7 / 2 + t : ℝ) := by linarith [(abs_le.mp ht).1]
  have hf : HasSum f (psiR (7 / 2 + t) - psiR (7 / 2)) := by
    have h := (psiR_hasSum hx).sub (psiR_hasSum (x := 7 / 2) (by norm_num))
    convert h using 1
    · funext n
      unfold f u
      rw [show (7 / 2 : ℝ) + t + n = (n : ℝ) + 7 / 2 + t by ring,
        show (7 / 2 : ℝ) + n = (n : ℝ) + 7 / 2 by ring]
      ring
    · ring
  have hs : HasSum e (psiR (7 / 2 + t) - psiR (7 / 2) - digammaPoly t D) :=
    hf.sub (digammaPoly_hasSum t D)
  have hB : HasSum B (((1 / 7 : ℝ) ^ D) * zT 2) :=
    (summable_zT (by decide : 2 ≤ 2)).hasSum.mul_left _
  have hpt : ∀ n : ℕ, |e n| ≤ B n := by
    intro n
    apply digammaTerm_remainder ht _ D
    unfold u
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlo : -(((1 / 7 : ℝ) ^ D) * zT 2) ≤ psiR (7 / 2 + t) - psiR (7 / 2) - digammaPoly t D := by
    rw [← hB.neg.tsum_eq, ← hs.tsum_eq]
    exact hB.neg.summable.tsum_le_tsum (fun n => (abs_le.mp (hpt n)).1) hs.summable
  have hhi : psiR (7 / 2 + t) - psiR (7 / 2) - digammaPoly t D ≤ ((1 / 7 : ℝ) ^ D) * zT 2 := by
    rw [← hs.tsum_eq, ← hB.tsum_eq]
    exact hs.summable.tsum_le_tsum (fun n => (abs_le.mp (hpt n)).2) hB.summable
  have hz : zT 2 ≤ 1 := zT_two_enclose.2.trans (by norm_num)
  exact (abs_le.mpr ⟨hlo, hhi⟩).trans (mul_le_of_le_one_right (by positivity) hz)

/-- Taylor coefficients rounded once at a working scale shared across atoms. -/
def closedTaylorTable (k D : ℕ) : List ClosedInterval :=
  (List.range D).map (fun j => (closedZetaWide (j + 2) (k + 8)).round (2 ^ (k + 8)))

theorem closedTaylorTable_sound (k D : ℕ) {j : ℕ} (hj : j < D) :
    ((closedTaylorTable k D).getD j (ClosedInterval.point 0)).Has (zT (j + 2)) := by
  have h : (closedTaylorTable k D)[j]? = some ((closedZetaWide (j + 2) (k + 8)).round (2 ^ (k + 8))) := by
    simp [closedTaylorTable, List.getElem?_range hj]
  rw [List.getD, h]
  exact ClosedInterval.has_round (by positivity) (closedZetaWide_sound (by omega) _)

def taylorHorner (scale : ℕ) (coeff : ℕ → ClosedInterval) (x : ℚ) :
    ℕ → ℕ → ClosedInterval
  | 0, _ => ClosedInterval.point 0
  | d + 1, i =>
    (coeff i).add ((((taylorHorner scale coeff x d (i + 1)).scale x).round scale))

theorem taylorHorner_sound {T : ℕ} (hT : 0 < T)
    (c : ℕ → ClosedInterval) (v : ℕ → ℝ) (x : ℚ) (d i : ℕ)
    (h : ∀ j < d, (c (i + j)).Has (v (i + j))) :
    (taylorHorner T c x d i).Has (∑ j ∈ Finset.range d, v (i + j) * (x : ℝ) ^ j) := by
  induction d generalizing i with
  | zero => simpa only [taylorHorner, Finset.sum_range_zero, Rat.cast_zero] using ClosedInterval.has_point 0
  | succ d ih =>
    have htail : ∀ j < d, (c (i + 1 + j)).Has (v (i + 1 + j)) := by
      intro j hj
      rw [show i + 1 + j = i + (j + 1) by omega]
      exact h _ (by omega)
    have hh := ClosedInterval.has_add (by simpa only [Nat.add_zero] using h 0 (by omega))
      (ClosedInterval.has_round hT (ClosedInterval.has_scale (ih (i + 1) htail) x))
    have he : v i + (x : ℝ) * (∑ j ∈ Finset.range d, v (i + 1 + j) * (x : ℝ) ^ j) =
        ∑ j ∈ Finset.range (d + 1), v (i + j) * (x : ℝ) ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm (v i)]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        rw [show i + 1 + j = i + (j + 1) by omega, pow_succ]
        ring
      · simp
    rw [he] at hh
    exact hh

private def digammaHighPoly (k D : ℕ) (table : List ClosedInterval) (t : ℚ) : ClosedInterval :=
  (taylorHorner (2 ^ (k + 8)) (fun j => table.getD j (ClosedInterval.point 0)) (-t) D 0).scale t

private theorem digammaHighPoly_sound (k D : ℕ) (t : ℚ) :
    (digammaHighPoly k D (closedTaylorTable k D) t).Has (digammaPoly (t : ℝ) D) := by
  have hs := taylorHorner_sound (T := 2 ^ (k + 8)) (by positivity)
    (fun j => (closedTaylorTable k D).getD j (ClosedInterval.point 0))
    (fun j => zT (j + 2)) (-t) D 0 (by intro j hj; simpa only [Nat.zero_add] using closedTaylorTable_sound k D hj)
  have h := ClosedInterval.has_scale hs t
  simp only [Rat.cast_neg, Nat.zero_add] at h
  unfold digammaPoly
  rw [Finset.mul_sum] at h
  convert h using 2 <;> try rfl
  rename_i j hj
  rw [show -(t : ℝ) = (-1 : ℝ) * t by ring, mul_pow, pow_succ]
  ring

/-- Precision-controlled Taylor degree. All atoms use one table. -/
def closedTaylorDegree (k : ℕ) : ℕ := k / 2 + 6

private def highPsiIncrement (q : ℚ) (n : ℕ) : ℚ := closedSum (fun j => 1 / (q + j)) n

private theorem highPsiIncrement_cast (q : ℚ) (n : ℕ) :
    (highPsiIncrement q n : ℝ) = ∑ j ∈ Finset.range n, 1 / ((q : ℝ) + (j : ℝ)) := by
  rw [highPsiIncrement, closedSum_cast]
  push_cast
  rfl

/-- Digamma relative to its Taylor centre with a precision-controlled coefficient table. -/
def closedPsiDeltaHigh (k : ℕ) (table : List ClosedInterval) (q : ℚ) : ClosedInterval :=
  let D := closedTaylorDegree k
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  let correction := highPsiIncrement y n - highPsiIncrement y 3
  ((digammaHighPoly k D table t).add (ClosedInterval.point correction)).add
    (ClosedInterval.symmetric 0 (1 / 7 ^ D))

theorem closedPsiDeltaHigh_sound (k : ℕ) {q : ℚ} (hq : 0 < q) :
    (closedPsiDeltaHigh k (closedTaylorTable k (closedTaylorDegree k)) q).Has
      (psiR (q : ℝ) - psiR (7 / 2)) := by
  let D := closedTaylorDegree k
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, hy1⟩ := closedUnitShift_bounds hq
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1' : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  have ht' : (t : ℝ) = (y : ℝ) - 1 / 2 := by unfold t; push_cast; norm_num
  have ht : |(t : ℝ)| ≤ 1 / 2 := by rw [ht', abs_le]; constructor <;> linarith
  have hq' : (q : ℝ) = (y : ℝ) + (n : ℝ) := by unfold y; push_cast; ring
  have hz : 7 / 2 + (t : ℝ) = (y : ℝ) + 3 := by rw [ht']; ring
  have hp := closed_psi_shift hy' n
  have h3 := closed_psi_shift hy' 3
  rw [← hq', ← highPsiIncrement_cast y n] at hp
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← highPsiIncrement_cast y 3] at h3
  have hr := digamma_taylor_general ht D
  rw [hz, h3] at hr
  have hrem : (ClosedInterval.symmetric 0 (1 / 7 ^ D)).Has
      (psiR (q : ℝ) - psiR (7 / 2) -
        (digammaPoly (t : ℝ) D + ((highPsiIncrement y n - highPsiIncrement y 3 : ℚ) : ℝ))) := by
    apply ClosedInterval.has_symmetric
    push_cast
    norm_num at hr ⊢
    convert hr using 2
    · rw [hp]
      ring
    · simp only [div_pow, one_div, inv_pow]
  have hbase := ClosedInterval.has_add (digammaHighPoly_sound k D t)
    (ClosedInterval.has_point (highPsiIncrement y n - highPsiIncrement y 3))
  simpa only [closedPsiDeltaHigh, add_sub_cancel] using ClosedInterval.has_add hbase hrem

end CatalanCore.Uniform.Content.Generic.Eval

