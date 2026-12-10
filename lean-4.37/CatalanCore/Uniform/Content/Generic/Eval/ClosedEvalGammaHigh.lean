module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalPsiHigh
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open Set

namespace CatalanCore.Uniform.Content.Generic.Eval

open scoped Topology

private theorem logGamma_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (Real.Gamma y)) (psiR x) x := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  refine (TauCeti.hasDerivAt_logGamma hx').real_of_complex.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [TauCeti.logGamma_ofReal (mem_Ioi.mp hy), Complex.ofReal_re]

noncomputable def logGammaPolynomial (t : ℝ) (D : ℕ) : ℝ :=
  ∑ j ∈ Finset.range D, ((-1 : ℝ) ^ j * zT (j + 2) / ((j : ℝ) + 2)) * t ^ (j + 2)

private theorem logGammaPolynomial_deriv (t : ℝ) (D : ℕ) :
    HasDerivAt (fun x => logGammaPolynomial x D) (digammaPoly t D) t := by
  unfold logGammaPolynomial digammaPoly
  refine HasDerivAt.fun_sum (fun (j : ℕ) (_ : j ∈ Finset.range D) => ?_)
  have h := (hasDerivAt_pow (j + 2) t).const_mul ((-1 : ℝ) ^ j * zT (j + 2) / ((j : ℝ) + 2))
  convert h using 1
  rw [show j + 2 - 1 = j + 1 by omega]
  push_cast
  field_simp <;> ring

theorem logGamma_taylor_error {t : ℝ} (ht : |t| ≤ 1 / 2) (D : ℕ) :
    |Real.log (Real.Gamma (7 / 2 + t)) - Real.log (Real.Gamma (7 / 2)) -
      t * psiR (7 / 2) - logGammaPolynomial t D| ≤ (1 / 7 : ℝ) ^ D * |t| := by
  let E := fun z : ℝ => Real.log (Real.Gamma (7 / 2 + z)) -
    Real.log (Real.Gamma (7 / 2)) - z * psiR (7 / 2) - logGammaPolynomial z D
  let J : Set ℝ := Icc (-(1 / 2)) (1 / 2)
  have hzero : 0 ∈ J := by norm_num [J, mem_Icc]
  have hmem : t ∈ J := by simpa only [J, mem_Icc] using (abs_le.mp ht)
  have hderiv (z : ℝ) (hz : z ∈ J) :
      HasDerivAt E (psiR (7 / 2 + z) - psiR (7 / 2) - digammaPoly z D) z := by
    have hz' : 0 < (7 / 2 : ℝ) + z := by
      have := hz.1
      linarith
    have hh := (logGamma_deriv hz').comp z ((hasDerivAt_id z).const_add (7 / 2))
    have hμ := ((hh.sub_const (Real.log (Real.Gamma (7 / 2)))).sub
      ((hasDerivAt_id z).mul_const (psiR (7 / 2)))).sub (logGammaPolynomial_deriv z D)
    simp only [mul_one, one_mul, id] at hμ
    apply hμ.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => by
      simp only [E, Pi.sub_apply, Function.comp_apply])
  have hval := (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (f := E) (C := (1 / 7 : ℝ) ^ D)
    (fun z hz => (hderiv z hz).differentiableAt)
    (fun z hz => by
      rw [(hderiv z hz).deriv, Real.norm_eq_abs]
      exact digamma_taylor_general (abs_le.mpr (by simpa only [J, mem_Icc] using hz)) D)
    hzero hmem
  have hE0 : E 0 = 0 := by
    unfold E logGammaPolynomial
    simp only [add_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [zero_pow (by omega), mul_zero]
  simpa only [hE0, sub_zero, Real.norm_eq_abs, E] using hval

private def gammaPolyBox (k D : ℕ) (table : List ClosedInterval) (t : ℚ) : ClosedInterval :=
  let coeff := fun j : ℕ => (table.getD j (ClosedInterval.point 0)).scale (1 / ((j : ℚ) + 2))
  (taylorHorner (2 ^ (k + 8)) coeff (-t) D 0).scale (t ^ 2)

private theorem gammaPolyBox_sound (k D : ℕ) (t : ℚ) :
    (gammaPolyBox k D (closedTaylorTable k D) t).Has (logGammaPolynomial (t : ℝ) D) := by
  let c := fun j : ℕ => ((closedTaylorTable k D).getD j (ClosedInterval.point 0)).scale (1 / ((j : ℚ) + 2))
  let v := fun j : ℕ => ((1 / ((j : ℚ) + 2) : ℚ) : ℝ) * zT (j + 2)
  have hc (j : ℕ) (hj : j < D) : (c j).Has (v j) :=
    ClosedInterval.has_scale (closedTaylorTable_sound k D hj) _
  have hh := taylorHorner_sound (T := 2 ^ (k + 8)) (by positivity) c v (-t) D 0
    (fun j hj => by simpa only [Nat.zero_add] using hc j hj)
  have h := ClosedInterval.has_scale hh (t ^ 2)
  simp only [Rat.cast_pow, Nat.zero_add, Rat.cast_neg, Finset.mul_sum] at h
  unfold logGammaPolynomial
  convert h using 2 <;> try rfl
  rename_i j hj
  dsimp [v]
  push_cast
  rw [show -(t : ℝ) = (-1 : ℝ) * t by ring, mul_pow, pow_add]
  ring

private def piSquaredBox (table : List ClosedInterval) : ClosedInterval :=
  ((table.getD 0 (ClosedInterval.point 0)).add (ClosedInterval.point (4 + 4 / 9 + 4 / 25))).scale 2

private theorem piSquaredBox_sound (k D : ℕ) (hD : 0 < D) :
    (piSquaredBox (closedTaylorTable k D)).Has (Real.pi ^ 2) := by
  have h := ClosedInterval.has_scale (ClosedInterval.has_add
    (closedTaylorTable_sound k D hD) (ClosedInterval.has_point (4 + 4 / 9 + 4 / 25))) 2
  rw [zT_two] at h
  push_cast at h
  have he : (2 : ℝ) * (Real.pi ^ 2 / 2 - (4 + 4 / 9 + 4 / 25) +
      (4 + 4 / 9 + 4 / 25)) = Real.pi ^ 2 := by ring
  rw [he] at h
  exact h

private def logPiSquaredBox (k : ℕ) (table : List ClosedInterval) : ClosedInterval :=
  let I := piSquaredBox table
  ((closedLogRat k (max 1 I.1)).1, (closedLogRat k I.2).2)

private theorem logPiSquaredBox_sound (k D : ℕ) (hD : 0 < D) :
    (logPiSquaredBox k (closedTaylorTable k D)).Has (Real.log (Real.pi ^ 2)) := by
  let I := piSquaredBox (closedTaylorTable k D)
  obtain ⟨hl, hu⟩ := piSquaredBox_sound k D hD
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlo : (0 : ℚ) < max 1 I.1 := zero_lt_one.trans_le (le_max_left ..)
  have hhi' : (0 : ℝ) < I.2 := (by positivity : 0 < Real.pi ^ 2).trans_le hu
  have hhi : (0 : ℚ) < I.2 := by exact_mod_cast hhi'
  have hm : ((max 1 I.1 : ℚ) : ℝ) ≤ Real.pi ^ 2 := by
    rcases le_total I.1 1 with h | h
    · rw [max_eq_left h]
      simpa using hpi
    · rw [max_eq_right h]
      exact hl
  have hlo' : (0 : ℝ) < (max 1 I.1 : ℚ) := by exact_mod_cast hlo
  exact ⟨(closedLogRat_sound hlo k).1.trans (Real.log_le_log hlo' hm),
    (Real.log_le_log (by positivity) hu).trans (closedLogRat_sound hhi k).2⟩

theorem logGamma_center : Real.log (Real.Gamma (7 / 2)) =
    Real.log (15 / 8) + Real.log (Real.pi ^ 2) / 4 := by
  have h : Real.Gamma (7 / 2) = (15 / 8) * √Real.pi := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [h, Real.log_mul (by norm_num) (by positivity), Real.log_sqrt Real.pi_pos.le, Real.log_pow]
  norm_num
  ring

private def gammaAnchor (k D : ℕ) (table : List ClosedInterval) : ClosedInterval :=
  (closedLogRat k (15 / 8)).add ((logPiSquaredBox k table).scale (1 / 4))

private theorem gammaAnchor_sound (k D : ℕ) (hD : 0 < D) :
    (gammaAnchor k D (closedTaylorTable k D)).Has (Real.log (Real.Gamma (7 / 2))) := by
  rw [logGamma_center]
  have hh := ClosedInterval.has_add (closedLogRat_sound (q := 15 / 8) (by norm_num) k)
    (ClosedInterval.has_scale (logPiSquaredBox_sound k D hD) (1 / 4))
  push_cast at hh
  convert hh using 2 <;> try rfl
  ring

/-- Recover the common digamma centre from two exact Gamma values. -/
def closedPsiCentreHigh (k : ℕ) (table : List ClosedInterval) : ClosedInterval :=
  let D := closedTaylorDegree k
  let A := gammaAnchor k D table
  let l := ((closedLogNat k 6).sub A).sub (gammaPolyBox k D table (1 / 2))
  (l.scale 2).add (ClosedInterval.symmetric 0 (1 / 7 ^ D))

theorem closedPsiCentreHigh_sound (k : ℕ) :
    (closedPsiCentreHigh k (closedTaylorTable k (closedTaylorDegree k))).Has (psiR (7 / 2)) := by
  let D := closedTaylorDegree k
  have hD : 0 < D := by unfold D closedTaylorDegree; omega
  have hΓ : Real.Gamma (4 : ℝ) = 6 := by
    convert Real.Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial]
  have hr := logGamma_taylor_error (t := 1 / 2) (by norm_num) D
  rw [show (7 / 2 : ℝ) + 1 / 2 = 4 by norm_num, hΓ] at hr
  let u := Real.log 6 - Real.log (Real.Gamma (7 / 2)) - logGammaPolynomial (1 / 2) D
  have habs : |psiR (7 / 2) - 2 * u| ≤ 1 / (7 : ℝ) ^ D := by
    have he : psiR (7 / 2) - 2 * u = (2 : ℝ) *
        -(Real.log 6 - Real.log (Real.Gamma (7 / 2)) -
          1 / 2 * psiR (7 / 2) - logGammaPolynomial (1 / 2) D) := by unfold u; ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), div_pow, one_pow] at hh
    linarith only [hh]
  have hh := ClosedInterval.has_scale (ClosedInterval.has_sub
    (ClosedInterval.has_sub (closedLogNat_sound (by decide : 0 < (6 : ℕ)) k) (gammaAnchor_sound k D hD))
    (gammaPolyBox_sound k D (1 / 2))) 2
  have hh' : (((closedLogNat k 6).sub (gammaAnchor k D (closedTaylorTable k D))).sub
    (gammaPolyBox k D (closedTaylorTable k D) (1 / 2)) |>.scale 2).Has (2 * u) := by
    simpa only [Rat.cast_ofNat, Nat.cast_ofNat, Rat.cast_div, Rat.cast_one, u] using hh
  have hrem : (ClosedInterval.symmetric 0 (1 / 7 ^ D)).Has (psiR (7 / 2) - 2 * u) := by
    apply ClosedInterval.has_symmetric
    push_cast
    simpa using habs
  have he := ClosedInterval.has_add hh' hrem
  rw [show 2 * u + (psiR (7 / 2) - 2 * u) = psiR (7 / 2) by ring] at he
  exact he

private def gammaNearBox (k : ℕ) (table : List ClosedInterval) (t : ℚ) : ClosedInterval :=
  let D := closedTaylorDegree k
  let p := gammaPolyBox k D table t
  let c := gammaAnchor k D table
  let slope := (closedPsiCentreHigh k table).scale t
  (((c.add slope).add p).add (ClosedInterval.symmetric 0 (|t| / 7 ^ D)))

private theorem gammaNearBox_sound (k : ℕ) {t : ℚ} (ht : |(t : ℝ)| ≤ 1 / 2) :
    (gammaNearBox k (closedTaylorTable k (closedTaylorDegree k)) t).Has
      (Real.log (Real.Gamma (7 / 2 + (t : ℝ)))) := by
  let D := closedTaylorDegree k
  have hD : 0 < D := by unfold D closedTaylorDegree; omega
  let u := Real.log (Real.Gamma (7 / 2)) + (t : ℝ) * psiR (7 / 2) + logGammaPolynomial (t : ℝ) D
  have hbase := ClosedInterval.has_add (ClosedInterval.has_add (gammaAnchor_sound k D hD)
    (ClosedInterval.has_scale (closedPsiCentreHigh_sound k) t)) (gammaPolyBox_sound k D t)
  have hrem : (ClosedInterval.symmetric 0 (|t| / 7 ^ D)).Has
      (Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - u) := by
    apply ClosedInterval.has_symmetric
    have he : Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - u =
        Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - Real.log (Real.Gamma (7 / 2)) -
          (t : ℝ) * psiR (7 / 2) - logGammaPolynomial (t : ℝ) D := by unfold u; ring
    have hb : |(t : ℝ)| / (7 : ℝ) ^ D = (1 / 7 : ℝ) ^ D * |(t : ℝ)| := by
      rw [div_pow, one_pow]
      ring
    rw [he]
    push_cast
    rw [hb]
    simpa only [sub_zero] using logGamma_taylor_error ht D
  have h := ClosedInterval.has_add hbase hrem
  change ClosedInterval.Has _ (u + (Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - u)) at h
  rw [show u + (Real.log (Real.Gamma (7 / 2 + (t : ℝ))) - u) =
    Real.log (Real.Gamma (7 / 2 + (t : ℝ))) by ring] at h
  exact h

private def intervalMeet (A B : ClosedInterval) : ClosedInterval :=
  (max A.1 B.1, min A.2 B.2)

private theorem intervalMeet_sound {A B : ClosedInterval} {x : ℝ} (hA : A.Has x) (hB : B.Has x) :
    (intervalMeet A B).Has x := by
  unfold intervalMeet ClosedInterval.Has
  rw [Rat.cast_max, Rat.cast_min]
  exact ⟨max_le hA.1 hB.1, le_min hA.2 hB.2⟩

/-- Intersect the shifted Stirling enclosure with the integrated Taylor bound. -/
def closedLogGammaHigh (k : ℕ) (table : List ClosedInterval) (q : ℚ) : ClosedInterval :=
  let n := closedUnitShift q
  let y := q - (n : ℚ)
  let t := y - 1 / 2
  let near := gammaNearBox k table t
  let correction := (closedLogRat k (closedProduct y n)).sub (closedLogRat k (closedProduct y 3))
  intervalMeet (closedLogGamma k q) (near.add correction)

theorem closedLogGammaHigh_sound (k : ℕ) {q : ℚ} (hq : 0 < q) :
    (closedLogGammaHigh k (closedTaylorTable k (closedTaylorDegree k)) q).Has
      (Real.log (Real.Gamma (q : ℝ))) := by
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
  have hp := logGamma_shift hy n
  have h3 := logGamma_shift hy 3
  rw [← hq'] at hp
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← hz] at h3
  have hp' : Real.log (Real.Gamma (q : ℝ)) =
      Real.log (Real.Gamma (7 / 2 + (t : ℝ))) +
        (Real.log (closedProduct y n : ℝ) - Real.log (closedProduct y 3 : ℝ)) := by
    rw [hp, h3]
    ring
  unfold closedLogGammaHigh
  dsimp only
  apply intervalMeet_sound (closedLogGamma_sound hq k)
  rw [hp']
  exact ClosedInterval.has_add (gammaNearBox_sound k ht) (ClosedInterval.has_sub
    (closedLogRat_sound (closedProduct_pos hy n) k) (closedLogRat_sound (closedProduct_pos hy 3) k))

end CatalanCore.Uniform.Content.Generic.Eval

