module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalPsiPrecise

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

private def precisePiSquared (p : ℕ) (rows : ClosedTaylorRows) : ClosedInterval :=
  let first := closedFromFixed (closedPreciseTaylorScale p) (rows.psi.headD ⟨0, 0⟩)
  (first.add (ClosedInterval.point (4 + 4 / 9 + 4 / 25))).scale 2

private theorem precisePiSquared_sound (p d : ℕ) (hd : 0 < d) :
    (precisePiSquared p (closedPreciseTaylorRows p d)).Has (Real.pi ^ 2) := by
  cases d with
  | zero => omega
  | succ d =>
    have hh := (closedPreciseTaylorRows_sound p (d + 1)).1
    rw [List.range_succ_eq_map, List.map_cons] at hh
    obtain ⟨head, tail, hhead, _, he⟩ := List.forall₂_cons_right_iff.mp hh
    have hfirst : ((closedPreciseTaylorRows p (d + 1)).psi).headD ⟨0, 0⟩ = head := by simp [he]
    have h := closedFromFixed_sound (closedOddScale_pos (p + 9)) hhead
    unfold precisePiSquared
    rw [hfirst]
    have hpi := ClosedInterval.has_scale (ClosedInterval.has_add h
      (ClosedInterval.has_point (4 + 4 / 9 + 4 / 25))) 2
    rw [zT_two] at hpi
    push_cast at hpi
    convert hpi using 2 <;> try rfl
    ring

private theorem precisePiSquared_width (p d : ℕ) (hd : 0 < d) :
    (precisePiSquared p (closedPreciseTaylorRows p d)).width ≤ 4 / (2 : ℝ) ^ (p + 10) := by
  cases d with
  | zero => omega
  | succ d =>
    let rows := closedPreciseTaylorRows p (d + 1)
    have hne : rows.psi ≠ [] := by simp [rows, closedPreciseTaylorRows]
    have hhead : rows.psi.headD ⟨0, 0⟩ ∈ rows.psi := by
      cases h : rows.psi with
      | nil => exact (hne h).elim
      | cons a as => simp
    have h := (closedPreciseTaylorRows_width p (d + 1)).1 _ hhead
    have hT : (2 : ℝ) ^ (p + 10) ≤ (closedPreciseTaylorScale p : ℝ) := by
      unfold closedPreciseTaylorScale closedOddScale
      push_cast
      rw [show p + 9 + 1 = p + 10 by omega]
      linarith
    have hw := (div_le_div_of_nonneg_right h
      (Nat.cast_nonneg (α := ℝ) (closedPreciseTaylorScale p))).trans
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hT)
    unfold precisePiSquared
    dsimp only
    rw [ClosedInterval.width_scale, ClosedInterval.width_add, ClosedInterval.width_point, add_zero,
      closedFromFixed_width]
    rw [show |((2 : ℚ) : ℝ)| = (2 : ℝ) by norm_num]
    calc
      _ ≤ 2 * (2 / (2 : ℝ) ^ (p + 10)) := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ = _ := by ring

private def precisePositiveLogInterval (p : ℕ) (I : ClosedInterval) : ClosedInterval :=
  ((closedLogRatPrecise p (max 1 I.1)).1, (closedLogRatPrecise p (max 1 I.2)).2)

private theorem cast_max_one {q : ℚ} : ((max 1 q : ℚ) : ℝ) = max 1 (q : ℝ) := by
  rw [Rat.cast_max, Rat.cast_one]

private theorem precisePositiveLogInterval_sound {I : ClosedInterval} {x : ℝ}
    (hx : 1 ≤ x) (hI : I.Has x) (p : ℕ) :
    (precisePositiveLogInterval p I).Has (Real.log x) := by
  have hl₁ : (0 : ℚ) < max 1 I.1 := zero_lt_one.trans_le (le_max_left ..)
  have hl₂ : (0 : ℚ) < max 1 I.2 := zero_lt_one.trans_le (le_max_left ..)
  have hlow : ((max 1 I.1 : ℚ) : ℝ) ≤ x := by rw [cast_max_one]; exact max_le hx hI.1
  have hhigh : x ≤ ((max 1 I.2 : ℚ) : ℝ) := by rw [cast_max_one]; exact hI.2.trans (le_max_right ..)
  exact ⟨(closedLogRatPrecise_sound hl₁ p).1.trans
      (Real.log_le_log (by exact_mod_cast hl₁) hlow),
    (Real.log_le_log (zero_lt_one.trans_le hx) hhigh).trans (closedLogRatPrecise_sound hl₂ p).2⟩

private theorem log_diff_le_diff {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ b - a := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := ha'.trans_le hab
  rw [← Real.log_div hb'.ne' ha'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hb' ha')).trans ?_
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ ha').mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha)]

private theorem precisePositiveLogInterval_width {I : ClosedInterval}
    (hI : I.1 ≤ I.2) (p : ℕ) :
    (precisePositiveLogInterval p I).width ≤ I.width + 2 / (2 : ℝ) ^ p := by
  let L := max 1 I.1
  let U := max 1 I.2
  have h₀ : (1 : ℝ) ≤ L := by exact_mod_cast (le_max_left (1 : ℚ) I.1)
  have h₁ : (L : ℝ) ≤ U := by exact_mod_cast max_le_max_left 1 hI
  have hl : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  have hu : 0 < U := zero_lt_one.trans_le (le_max_left ..)
  have hw : (U : ℝ) - L ≤ I.width := by
    unfold U L ClosedInterval.width
    rw [cast_max_one, cast_max_one]
    have h : (I.1 : ℝ) ≤ I.2 := by exact_mod_cast hI
    rcases le_total (I.2 : ℝ) 1 with h₂ | h₂
    · rw [max_eq_left h₂, max_eq_left (h.trans h₂)]
      linarith
    · rw [max_eq_right h₂]
      have hh := le_max_right (1 : ℝ) (I.1 : ℝ)
      linarith
  have hL := closedLogRatPrecise_sound hl p
  have hU := closedLogRatPrecise_sound hu p
  have hwL := closedLogRatPrecise_width hl p
  have hwU := closedLogRatPrecise_width hu p
  have hlog := (log_diff_le_diff h₀ h₁).trans hw
  unfold ClosedInterval.width at hwL hwU
  change ((closedLogRatPrecise p U).2 : ℝ) - (closedLogRatPrecise p L).1 ≤ _
  have h₁' := hL.2
  have h₂' := hU.1
  have hb : ((closedLogRatPrecise p U).2 : ℝ) - (closedLogRatPrecise p L).1 ≤
      1 / (2 : ℝ) ^ p + 1 / (2 : ℝ) ^ p + I.width := by
    linarith only [h₁', h₂', hwL, hwU, hlog]
  exact hb.trans_eq (by ring)

structure ClosedTaylorCentres where
  psi : ClosedInterval
  gamma : ClosedInterval

def closedPreciseCentres (p : ℕ) (rows : ClosedTaylorRows) : ClosedTaylorCentres :=
  let d := closedPreciseTaylorDegree p
  let p' := p + 10
  let piLog := precisePositiveLogInterval p' (precisePiSquared p rows)
  let a := (closedLogRatPrecise p' (15 / 8)).add (piLog.scale (1 / 4))
  let atHalf := closedPreciseGammaPoly p rows (1 / 2)
  let psi := (((closedLogNatPrecise p' 6).sub a).sub atHalf).scale 2
  ⟨psi.add (ClosedInterval.symmetric 0 (closedTaylorRadius d)), a⟩


theorem closedPreciseCentres_sound (p : ℕ) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    let centres := closedPreciseCentres p rows
    centres.psi.Has (psiR (7 / 2)) ∧ centres.gamma.Has (Real.log (Real.Gamma (7 / 2))) := by
  let d := closedPreciseTaylorDegree p
  let rows := closedPreciseTaylorRows p d
  let centres := closedPreciseCentres p rows
  have hd : 0 < d := by unfold d closedPreciseTaylorDegree; omega
  have hp := precisePiSquared_sound p d hd
  have hPi : 1 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 1)]
  have hpiLog := precisePositiveLogInterval_sound hPi hp (p + 10)
  have hanchor : centres.gamma.Has (Real.log (Real.Gamma (7 / 2))) := by
    have h := ClosedInterval.has_add (closedLogRatPrecise_sound (by norm_num : 0 < (15 / 8 : ℚ)) (p + 10))
      (ClosedInterval.has_scale hpiLog (1 / 4))
    rw [logGamma_center]
    push_cast at h
    convert h using 2 <;> try rfl
    ring
  refine ⟨?_, hanchor⟩
  have hΓ : Real.Gamma (4 : ℝ) = 6 := by
    convert Real.Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial]
  have hr := logGamma_taylor_error (t := 1 / 2) (by norm_num) d
  rw [show (7 / 2 : ℝ) + 1 / 2 = 4 by norm_num, hΓ] at hr
  let u := Real.log 6 - Real.log (Real.Gamma (7 / 2)) - logGammaPolynomial (1 / 2) d
  have hrem : (ClosedInterval.symmetric 0 (closedTaylorRadius d)).Has (psiR (7 / 2) - 2 * u) := by
    apply ClosedInterval.has_symmetric
    have he : psiR (7 / 2) - 2 * u = (2 : ℝ) *
        -(Real.log 6 - Real.log (Real.Gamma (7 / 2)) -
          1 / 2 * psiR (7 / 2) - logGammaPolynomial (1 / 2) d) := by unfold u; ring
    simp only [Rat.cast_zero, sub_zero]
    rw [he, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), div_pow, one_pow] at hh
    change _ ≤ ((closedTaylorRadius d : ℚ) : ℝ)
    unfold closedTaylorRadius
    push_cast
    linarith only [hh]
  have h := ClosedInterval.has_scale (ClosedInterval.has_sub
    (ClosedInterval.has_sub (closedLogNatPrecise_sound (by decide : 0 < (6 : ℕ)) (p + 10)) hanchor)
    (closedPreciseGammaPoly_sound p d (1 / 2))) 2
  have hh : ((((closedLogNatPrecise (p + 10) 6).sub centres.gamma).sub
      (closedPreciseGammaPoly p rows (1 / 2))).scale 2).Has (2 * u) := by
    simpa only [u, Rat.cast_natCast, Nat.cast_ofNat, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] using h
  have ht := ClosedInterval.has_add hh hrem
  rw [show 2 * u + (psiR (7 / 2) - 2 * u) = psiR (7 / 2) by ring] at ht
  exact ht

theorem closedPreciseCentres_width (p : ℕ) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    let centres := closedPreciseCentres p rows
    centres.psi.width ≤ 32 / (2 : ℝ) ^ (p + 10) ∧
      centres.gamma.width ≤ 4 / (2 : ℝ) ^ (p + 10) := by
  let d := closedPreciseTaylorDegree p
  let rows := closedPreciseTaylorRows p d
  let centres := closedPreciseCentres p rows
  let grid : ℝ := (2 : ℝ) ^ (p + 10)
  have hd : 0 < d := by unfold d closedPreciseTaylorDegree; omega
  have hgrid : 0 < grid := by unfold grid; positivity
  have hpi := precisePiSquared_sound p d hd
  have hi : (precisePiSquared p rows).1 ≤ (precisePiSquared p rows).2 := by
    exact_mod_cast hpi.1.trans hpi.2
  have hw := precisePositiveLogInterval_width hi (p + 10)
  have hpiw := precisePiSquared_width p d hd
  have hlog := closedLogRatPrecise_width (by norm_num : 0 < (15 / 8 : ℚ)) (p + 10)
  have hgamma : centres.gamma.width ≤ 4 / grid := by
    unfold centres closedPreciseCentres
    dsimp only
    rw [ClosedInterval.width_add, ClosedInterval.width_scale]
    norm_num
    have h := mul_le_mul_of_nonneg_left (hw.trans
      (add_le_add hpiw (le_refl (2 / (2 : ℝ) ^ (p + 10))))) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    change (closedLogRatPrecise (p + 10) (15 / 8)).width +
      (1 / 4) * (precisePositiveLogInterval (p + 10) (precisePiSquared p rows)).width ≤ 4 / grid
    dsimp only [grid]
    refine (add_le_add hlog h).trans ?_
    field_simp
    <;> norm_num
  have ha := closedPreciseGammaPoly_width p d (t := (1 / 2 : ℚ)) (by norm_num)
  have h6 := closedLogNatPrecise_width (by decide : 0 < (6 : ℕ)) (p + 10)
  have hr := closedTaylorRemainder_width p
  have hR : 2 * (closedTaylorRadius d : ℝ) ≤ 1 / grid := by
    have hr₀ : (0 : ℝ) ≤ (closedTaylorRadius d : ℚ) := by unfold closedTaylorRadius; push_cast; positivity
    have h : 2 * (closedTaylorRadius d : ℝ) ≤ 4 * ((d : ℝ) + 1) * (closedTaylorRadius d : ℝ) := by
      nlinarith only [mul_nonneg (show 0 ≤ 4 * (d : ℝ) + 2 by positivity) hr₀]
    have hpow : grid ≤ (2 : ℝ) ^ (p + 12) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (h.trans hr).trans (div_le_div_of_nonneg_left (by norm_num) hgrid hpow)
  refine ⟨?_, hgamma⟩
  change centres.psi.width ≤ 32 / grid
  unfold centres closedPreciseCentres
  dsimp only
  rw [ClosedInterval.width_add, ClosedInterval.width_scale, ClosedInterval.width_sub,
    ClosedInterval.width_sub, ClosedInterval.width_symmetric]
  norm_num
  change 2 * ((closedLogNatPrecise (p + 10) 6).width + centres.gamma.width +
    (closedPreciseGammaPoly p rows (1 / 2)).width) + 2 * (closedTaylorRadius d : ℝ) ≤ 32 / grid
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h6 hgamma) ha)
    (by norm_num)) hR).trans ?_
  change 2 * (1 / grid + 4 / grid + 6 / grid) + 1 / grid ≤ 32 / grid
  field_simp
  <;> norm_num

private theorem closedGammaLogShift {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.log (Real.Gamma (y + (n : ℝ))) =
      Real.log (Real.Gamma y) + ∑ j ∈ Finset.range n, Real.log (y + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < y + (n : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne',
      Real.log_mul hpos.ne' (Real.Gamma_pos_of_pos hpos).ne', ih, Finset.sum_range_succ]
    ring

def closedLogGammaPrecise (p : ℕ) (rows : ClosedTaylorRows) (centres : ClosedTaylorCentres)
    (q : ℚ) : ClosedInterval :=
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  let d := closedPreciseTaylorDegree p
  let near := (centres.gamma.add (centres.psi.scale t)).add (closedPreciseGammaPoly p rows t)
  let rest := ClosedInterval.symmetric 0 (|t| * closedTaylorRadius d)
  (near.add rest).add (closedLogGammaCorrection p y n)

theorem closedLogGammaPrecise_sound (p : ℕ) {q : ℚ} (hq : 0 < q) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    let centres := closedPreciseCentres p rows
    (closedLogGammaPrecise p rows centres q).Has (Real.log (Real.Gamma (q : ℝ))) := by
  let d := closedPreciseTaylorDegree p
  let rows := closedPreciseTaylorRows p d
  let centres := closedPreciseCentres p rows
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, ht, hq', hz⟩ := closedTaylorWindow hq
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h := closedPreciseCentres_sound p
  have ha := ClosedInterval.has_add (ClosedInterval.has_add h.2
    (ClosedInterval.has_scale h.1 t)) (closedPreciseGammaPoly_sound p d t)
  let u := Real.log (Real.Gamma (7 / 2)) + (t : ℝ) * psiR (7 / 2) + logGammaPolynomial (t : ℝ) d
  have hr : (ClosedInterval.symmetric 0 (|t| * closedTaylorRadius d)).Has
      (Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - u) := by
    apply ClosedInterval.has_symmetric
    have he : Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - u =
        Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - Real.log (Real.Gamma (7 / 2)) -
          (t : ℝ) * psiR (7 / 2) - logGammaPolynomial (t : ℝ) d := by unfold u; ring
    have hb : |(t : ℝ)| * (1 / (7 : ℝ) ^ d) = (1 / 7 : ℝ) ^ d * |(t : ℝ)| := by
      rw [div_pow, one_pow, mul_comm]
    unfold closedTaylorRadius
    push_cast
    rw [sub_zero, he, hb]
    exact logGamma_taylor_error (t := (t : ℝ)) ht d
  have hh := ClosedInterval.has_add ha hr
  change ClosedInterval.Has _ (u + (Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - u)) at hh
  rw [show u + (Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - u) =
    Real.log (Real.Gamma (7 / 2 + (t : ℝ))) by ring] at hh
  have hp := closedGammaLogShift hy' n
  have h3 := closedGammaLogShift hy' 3
  rw [← hq'] at hp
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← hz] at h3
  have he : Real.log (Real.Gamma (q : ℝ)) = Real.log (Real.Gamma (7 / 2 + (t : ℝ))) +
      ((∑ j ∈ Finset.range n, Real.log ((y : ℝ) + (j : ℝ))) -
        ∑ j ∈ Finset.range 3, Real.log ((y : ℝ) + (j : ℝ))) := by
    rw [hp, h3]
    ring
  rw [he]
  exact ClosedInterval.has_add hh (closedLogGammaCorrection_sound hy p n)


theorem closedLogGammaPrecise_width (p : ℕ) {q : ℚ} (hq : 0 < q) :
    let rows := closedPreciseTaylorRows p (closedPreciseTaylorDegree p)
    let centres := closedPreciseCentres p rows
    (closedLogGammaPrecise p rows centres q).width ≤ 1 / (2 : ℝ) ^ p := by
  let d := closedPreciseTaylorDegree p
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  obtain ⟨hy, ht, _, _⟩ := closedTaylorWindow hq
  have h := closedPreciseCentres_width p
  have ht' := mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ (32 : ℝ) / (2 : ℝ) ^ (p + 10))
  have hs := (mul_le_mul_of_nonneg_left h.1 (abs_nonneg (t : ℝ))).trans ht'
  have hc := closedLogGammaCorrection_width hy p n
  have hp := closedPreciseGammaPoly_width p d ht
  have hrad : (0 : ℝ) ≤ (closedTaylorRadius d : ℚ) := by
    unfold closedTaylorRadius
    push_cast
    positivity
  have hr := closedTaylorRemainder_width p
  have hpad : 2 * (|(t : ℝ)| * (closedTaylorRadius d : ℝ)) ≤ 1 / (2 : ℝ) ^ (p + 12) := by
    refine le_trans ?_ hr
    have h₁ := mul_le_mul_of_nonneg_right ht hrad
    have h₂ := mul_nonneg (show 0 ≤ 4 * (d : ℝ) + 3 by positivity) hrad
    nlinarith only [h₁, h₂]
  unfold closedLogGammaPrecise
  dsimp only
  rw [ClosedInterval.width_add, ClosedInterval.width_add, ClosedInterval.width_add,
    ClosedInterval.width_add, ClosedInterval.width_scale, ClosedInterval.width_symmetric]
  have hpad' : 2 * ((|t| * closedTaylorRadius d : ℚ) : ℝ) ≤ 1 / (2 : ℝ) ^ (p + 12) := by
    push_cast
    exact hpad
  refine (add_le_add (add_le_add (add_le_add (add_le_add h.2 hs) hp) hpad') hc).trans ?_
  rw [pow_add (2 : ℝ) p 10, pow_add (2 : ℝ) p 12, pow_add (2 : ℝ) p 4]
  norm_num
  field_simp
  <;> nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

end CatalanCore.Uniform.Content.Generic.Eval
