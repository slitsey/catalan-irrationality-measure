module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalZetaAnalytic
public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalFixedWidth

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

private def ivSub (I J : Iv) : Iv := I.add J.neg

private theorem enc_ivSub {T : ℕ} {I J : Iv} {x y : ℝ}
    (hI : EncT T I x) (hJ : EncT T J y) : EncT T (ivSub I J) (x - y) := by
  simpa only [ivSub, sub_eq_add_neg] using enc_add hI (enc_neg hJ)

private def differenceRow : List Iv → List Iv
  | [] => []
  | a :: as =>
    match as with
    | [] => []
    | b :: _ => ivSub a b :: differenceRow as

private theorem differenceRow_length (xs : List Iv) :
    (differenceRow xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [differenceRow, List.length_cons] at ih ⊢
      omega

private def rowHas (T : ℕ) (f : ℕ → ℝ) : List Iv → Prop
  | [] => True
  | a :: as => EncT T a (f 0) ∧ rowHas T (fun n => f (n + 1)) as

private theorem rowHas_difference {T : ℕ} {f : ℕ → ℝ} {xs : List Iv}
    (h : rowHas T f xs) : rowHas T (fun n => f n - f (n + 1)) (differenceRow xs) := by
  induction xs generalizing f with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      exact ⟨enc_ivSub h.1 h.2.1, ih h.2⟩

private def eulerIv : ℕ → List Iv → Iv
  | 0, _ => ⟨0, 0⟩
  | _ + 1, [] => ⟨0, 0⟩
  | D + 1, a :: as => (a.add (eulerIv D (differenceRow (a :: as)))).divN 2

private theorem eulerIv_sound {T : ℕ} {f : ℕ → ℝ} {xs : List Iv}
    (D : ℕ) (h : rowHas T f xs) (hD : D ≤ xs.length) :
    EncT T (eulerIv D xs) (eulerApproximant D f) := by
  induction D generalizing xs f with
  | zero => simp [EncT, eulerIv, eulerApproximant]
  | succ D ih =>
    cases xs with
    | nil => simp at hD
    | cons a as =>
      have hs : D ≤ (differenceRow (a :: as)).length := by
        rw [differenceRow_length]; omega
      have hd := ih (rowHas_difference h) hs
      exact enc_divN (enc_add h.1 hd) (by decide)


private theorem differenceRow_width {W : ℝ} {xs : List Iv}
    (h : ∀ a ∈ xs, a.tickWidth ≤ W) :
    ∀ a ∈ differenceRow xs, a.tickWidth ≤ 2 * W := by
  induction xs with
  | nil => simp [differenceRow]
  | cons a as ih =>
    cases as with
    | nil => simp [differenceRow]
    | cons b bs =>
      intro c hc
      simp only [differenceRow, List.mem_cons] at hc
      rcases hc with rfl | hc
      · unfold ivSub
        rw [Iv.tickWidth_add, Iv.tickWidth_neg]
        have h₁ := h a (List.mem_cons_self ..)
        have h₂ := h b (by simp)
        linarith only [h₁, h₂]
      · apply ih (fun d hd ↦ h d (List.mem_cons_of_mem _ hd)) c
        exact hc

private theorem eulerIv_width (D : ℕ) {W : ℝ} (hW : 0 ≤ W) {xs : List Iv}
    (h : ∀ a ∈ xs, a.tickWidth ≤ W) :
    (eulerIv D xs).tickWidth ≤ (D : ℝ) * W + 4 := by
  induction D generalizing xs W with
  | zero => simp only [eulerIv, Iv.tickWidth, Int.cast_zero, sub_self, Nat.cast_zero, zero_mul, zero_add]; norm_num
  | succ D ih =>
    cases xs with
    | nil =>
      simp only [eulerIv, Iv.tickWidth, Int.cast_zero, sub_self]
      positivity
    | cons a as =>
      have ha := h a (List.mem_cons_self ..)
      have hh := ih (show 0 ≤ 2 * W by positivity) (differenceRow_width h)
      rw [eulerIv]
      apply (Iv.tickWidth_divN _ (by decide : 0 < (2 : ℕ))).trans
      rw [Iv.tickWidth_add]
      push_cast
      nlinarith only [ha, hh, hW]

private def seedIv (p T n : ℕ) : Iv :=
  let v := T / (n + 1) ^ p
  ⟨v, (v : ℤ) + 1⟩

private theorem seedIv_sound (p T n : ℕ) :
    EncT T (seedIv p T n) (((1 + (n : ℝ))⁻¹) ^ p) := by
  have hp : 0 < (n + 1) ^ p := by positivity
  have h := nat_div_bounds T ((n + 1) ^ p) hp
  unfold seedIv EncT
  dsimp only
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one, inv_pow]
  have he : ((1 + (n : ℝ)) ^ p)⁻¹ * (T : ℝ) = (T : ℝ) / (((n + 1) ^ p : ℕ) : ℝ) := by
    push_cast
    rw [add_comm (1 : ℝ), div_eq_mul_inv, mul_comm]
  rw [he]
  exact ⟨h.1, h.2.le⟩

private def seedRow (p T : ℕ) : ℕ → ℕ → List Iv
  | 0, _ => []
  | D + 1, i => seedIv p T i :: seedRow p T D (i + 1)

private theorem seedRow_length (p T D i : ℕ) : (seedRow p T D i).length = D := by
  induction D generalizing i with
  | zero => rfl
  | succ D ih => simp [seedRow, ih]

private theorem seedRow_sound (p T D i : ℕ) :
    rowHas T (fun n => ((1 + ((n + i : ℕ) : ℝ))⁻¹) ^ p) (seedRow p T D i) := by
  induction D generalizing i with
  | zero => trivial
  | succ D ih =>
    constructor
    · simpa only [Nat.zero_add] using seedIv_sound p T i
    · have he : (fun n : ℕ => ((1 + (((n + 1) + i : ℕ) : ℝ))⁻¹) ^ p) =
          fun n : ℕ => ((1 + ((n + (i + 1) : ℕ) : ℝ))⁻¹) ^ p := by
        funext n
        rw [show n + 1 + i = n + (i + 1) by omega]
      rw [he]
      exact ih (i + 1)

private def fromIv (T : ℕ) (I : Iv) : ClosedInterval :=
  ((I.lo : ℚ) / T, (I.hi : ℚ) / T)

private theorem fromIv_sound {T : ℕ} (hT : 0 < T) {I : Iv} {x : ℝ}
    (hI : EncT T I x) : (fromIv T I).Has x := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  unfold fromIv ClosedInterval.Has
  push_cast
  exact ⟨(div_le_iff₀ ht).mpr hI.1, (le_div_iff₀ ht).mpr hI.2⟩

/-- Enclose the alternating reciprocal-power sum by fixed-point Euler acceleration. -/
private def etaBox (p k : ℕ) : ClosedInterval :=
  let D := k + p + 8
  let T := closedOddScale (D + (D + 1).log2 + 8)
  let rows := seedRow p T D 0
  (fromIv T (eulerIv D rows)).add (ClosedInterval.symmetric 0 (2 / 2 ^ D))

private theorem etaBox_sound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (etaBox p k).Has (eulerAlt (fun n : ℕ => ((1 + (n : ℝ))⁻¹) ^ p)) := by
  let D := k + p + 8
  let T := closedOddScale (D + (D + 1).log2 + 8)
  let f := fun n : ℕ => ((1 + (n : ℝ))⁻¹) ^ p
  have hT : 0 < T := closedOddScale_pos _
  have hrow : rowHas T f (seedRow p T D 0) := by
    simpa only [Nat.add_zero] using seedRow_sound p T D 0
  have hD : D ≤ (seedRow p T D 0).length := by rw [seedRow_length]
  have ha := fromIv_sound hT (eulerIv_sound D hrow hD)
  have hb : (ClosedInterval.symmetric 0 (2 / 2 ^ D)).Has
      (eulerAlt f - eulerApproximant D f) := by
    apply ClosedInterval.has_symmetric
    push_cast
    simpa only [f, inv_pow, sub_zero] using reciprocal_euler_error hp D
  have hsum := ClosedInterval.has_add ha hb
  rw [show eulerApproximant D f + (eulerAlt f - eulerApproximant D f) = eulerAlt f by ring] at hsum
  exact hsum


private theorem seedRow_width (p T D i : ℕ) :
    ∀ a ∈ seedRow p T D i, a.tickWidth ≤ 1 := by
  induction D generalizing i with
  | zero => simp [seedRow]
  | succ D ih =>
    intro a ha
    simp only [seedRow, List.mem_cons] at ha
    rcases ha with rfl | ha
    · unfold seedIv Iv.tickWidth
      push_cast
      linarith
    · exact ih (i + 1) a ha

private theorem etaBox_width (p k : ℕ) :
    (etaBox p k).width ≤ 5 / (2 : ℝ) ^ (k + p + 8) := by
  let D := k + p + 8
  let T := closedOddScale (D + (D + 1).log2 + 8)
  have hE := eulerIv_width D (by norm_num : (0 : ℝ) ≤ 1) (seedRow_width p T D 0)
  have hT : (0 : ℝ) < T := by exact_mod_cast closedOddScale_pos _
  have hb : (D : ℝ) + 4 ≤ (2 : ℝ) ^ ((D + 1).log2 + 8) := by
    have hh := (closed_pow_log2_succ (D + 1)).le
    have he : (D + 1).log2 + 8 = ((D + 1).log2 + 1) + 7 := by omega
    rw [he, pow_add]
    push_cast at hh
    norm_num
    nlinarith only [hh, Nat.cast_nonneg (α := ℝ) D]
  have ht : (2 : ℝ) ^ D * ((D : ℝ) + 4) ≤ (T : ℝ) := by
    have hh := closedOddScale_ge_real (D + (D + 1).log2 + 8)
    rw [Nat.add_assoc, pow_add] at hh
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans hh
  have hsmall : (eulerIv D (seedRow p T D 0)).tickWidth / (T : ℝ) ≤ 1 / (2 : ℝ) ^ D := by
    apply (div_le_div_iff₀ hT (by positivity)).mpr
    rw [one_mul, mul_comm _ ((2 : ℝ) ^ D)]
    exact (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hE)
      (pow_nonneg (by norm_num) D)).trans ht
  change ((closedFromFixed T (eulerIv D (seedRow p T D 0))).add
    (ClosedInterval.symmetric 0 (2 / 2 ^ D))).width ≤ _
  rw [ClosedInterval.width_add, closedFromFixed_width, ClosedInterval.width_symmetric]
  push_cast
  dsimp only [D] at hsmall ⊢
  exact (add_le_add hsmall (le_refl (2 * (2 / (2 : ℝ) ^ (k + p + 8))))).trans_eq (by ring)

private noncomputable def recipPow (p n : ℕ) : ℝ := ((1 + (n : ℝ))⁻¹) ^ p

private theorem recipPow_summable {p : ℕ} (hp : 2 ≤ p) : Summable (recipPow p) := by
  have hs := (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · unfold recipPow
    positivity
  · have hx : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx' : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    have hi := (inv_le_one₀ hx').mpr hx
    have hb := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (1 + (n : ℝ))⁻¹) hi hp
    unfold recipPow
    push_cast
    rw [add_comm (n : ℝ), one_div, ← inv_pow]
    exact hb

private theorem zetaFactor_pos {p : ℕ} (hp : 2 ≤ p) : (0 : ℝ) < 2 ^ p - 2 := by
  have hb : (4 : ℝ) ≤ 2 ^ p := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
  linarith

private theorem zT_eq_euler {p : ℕ} (hp : 2 ≤ p) :
    zT p = (2 ^ p * (2 ^ p - 1) / (2 ^ p - 2)) * eulerAlt (recipPow p) -
      ((2 : ℝ) ^ p + (2 / 3 : ℝ) ^ p + (2 / 5 : ℝ) ^ p) := by
  have hs := recipPow_summable hp
  have hinj₀ : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp only at h; omega
  have hinj₁ : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp only at h; omega
  have he := hs.comp_injective hinj₀
  have ho := hs.comp_injective hinj₁
  let E := ∑' n : ℕ, recipPow p (2 * n)
  let O := ∑' n : ℕ, recipPow p (2 * n + 1)
  let R := ∑' n : ℕ, recipPow p n
  have hsplit : E + O = R := tsum_even_add_odd he ho
  have hf : ∀ n : ℕ, recipPow p (2 * n + 1) = (1 / (2 : ℝ) ^ p) * recipPow p n := by
    intro n
    unfold recipPow
    push_cast
    rw [show 1 + (2 * (n : ℝ) + 1) = 2 * (1 + (n : ℝ)) by ring, mul_inv_rev,
      mul_pow, inv_pow, ← one_div, mul_comm]
    simp only [inv_pow, one_div]
  have hO : O = (1 / (2 : ℝ) ^ p) * R := by
    unfold O R
    simp_rw [hf, tsum_mul_left]
  have hA : eulerAlt (recipPow p) = E - O := by
    have hAltE : ∀ n : ℕ, (-1 : ℝ) ^ (2 * n) * recipPow p (2 * n) = recipPow p (2 * n) := by
      intro n
      rw [pow_mul]
      norm_num
    have hAltO : ∀ n : ℕ, (-1 : ℝ) ^ (2 * n + 1) * recipPow p (2 * n + 1) =
        -recipPow p (2 * n + 1) := by
      intro n
      rw [pow_succ, pow_mul]
      norm_num
    have haE : Summable (fun n : ℕ => (-1 : ℝ) ^ (2 * n) * recipPow p (2 * n)) :=
      he.congr (fun n => (hAltE n).symm)
    have haO : Summable (fun n : ℕ => (-1 : ℝ) ^ (2 * n + 1) * recipPow p (2 * n + 1)) :=
      ho.neg.congr (fun n => (hAltO n).symm)
    have ha := tsum_even_add_odd (f := fun n => (-1 : ℝ) ^ n * recipPow p n) haE haO
    simp_rw [hAltE, hAltO, tsum_neg] at ha
    unfold E O eulerAlt
    rw [sub_eq_add_neg, ha]
  let g := fun n : ℕ => (((n : ℝ) + 1 / 2)⁻¹) ^ p
  have hg (n : ℕ) : g n = (2 : ℝ) ^ p * recipPow p (2 * n) := by
    unfold g recipPow
    push_cast
    rw [show (n : ℝ) + 1 / 2 = (1 + 2 * (n : ℝ)) / 2 by ring, inv_div, div_eq_mul_inv, mul_pow]
  have hg_s : Summable g := (he.mul_left _).congr (fun n => (hg n).symm)
  have hsum : (∑' n : ℕ, g n) = (2 : ℝ) ^ p * E := by
    unfold E
    simp_rw [hg, tsum_mul_left]
  have h3 := hg_s.sum_add_tsum_nat_add 3
  have hz : (∑' n : ℕ, g (n + 3)) = zT p := by
    unfold zT
    apply tsum_congr
    intro n
    unfold g
    push_cast
    ring
  have hx : ∑ n ∈ Finset.range 3, g n =
      (2 : ℝ) ^ p + (2 / 3 : ℝ) ^ p + (2 / 5 : ℝ) ^ p := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g]
    norm_num
  rw [hx, hz, hsum] at h3
  let P : ℝ := 2 ^ p
  have hP : 0 < P := by dsimp [P]; positivity
  have hP2 : 0 < P - 2 := zetaFactor_pos hp
  change zT p = (P * (P - 1) / (P - 2)) * eulerAlt (recipPow p) - _ 
  have ht : (P - 2) * E = (P - 1) * eulerAlt (recipPow p) := by
    change O = (1 / P) * R at hO
    have hh : P * O = R := by rw [hO]; field_simp [hP.ne']
    rw [hA]
    linear_combination hh - hsplit
  have ht' : P * E = (P * (P - 1) / (P - 2)) * eulerAlt (recipPow p) := by
    have hquot : E = (P - 1) * eulerAlt (recipPow p) / (P - 2) :=
      (eq_div_iff hP2.ne').mpr (by simpa only [mul_comm E (P - 2)] using ht)
    rw [hquot]
    ring
  change _ + zT p = P * E at h3
  rw [ht'] at h3
  linarith

/-- Higher-precision Hurwitz coefficients. The same table supplies both
Taylor series. -/
def closedZetaWide (p k : ℕ) : ClosedInterval :=
  let P : ℚ := 2 ^ p
  let factor := P * (P - 1) / (P - 2)
  (ClosedInterval.scale factor (etaBox p k)).sub
    (ClosedInterval.point ((2 : ℚ) ^ p + (2 / 3 : ℚ) ^ p + (2 / 5 : ℚ) ^ p))

theorem closedZetaWide_sound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (closedZetaWide p k).Has (zT p) := by
  have h := ClosedInterval.has_sub
    (ClosedInterval.has_scale (etaBox_sound hp k)
      ((2 : ℚ) ^ p * (2 ^ p - 1) / (2 ^ p - 2)))
    (ClosedInterval.has_point ((2 : ℚ) ^ p + (2 / 3 : ℚ) ^ p + (2 / 5 : ℚ) ^ p))
  rw [zT_eq_euler hp]
  push_cast at h
  exact h


/-- Width of the high-precision coefficient enclosure before storage on the Taylor grid. -/
theorem closedZetaWide_width {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (closedZetaWide p k).width ≤ 10 / (2 : ℝ) ^ (k + 8) := by
  let A : ℝ := 2 ^ p
  have hA : 4 ≤ A := by
    exact (show (2 : ℝ) ^ 2 = 4 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hp
  let F := A * (A - 1) / (A - 2)
  have hF₀ : 0 ≤ F := by
    dsimp [F]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hF : F ≤ 2 * A := by
    dsimp [F]
    apply (div_le_iff₀ (show 0 < A - 2 by linarith)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ A - 3 by linarith)]
  have he := etaBox_width p k
  unfold closedZetaWide
  dsimp only
  rw [ClosedInterval.width_sub, ClosedInterval.width_point, add_zero, ClosedInterval.width_scale]
  push_cast
  change |F| * (etaBox p k).width ≤ _
  rw [abs_of_nonneg hF₀]
  calc
    _ ≤ F * (5 / (2 : ℝ) ^ (k + p + 8)) := mul_le_mul_of_nonneg_left he hF₀
    _ ≤ (2 * A) * (5 / (2 : ℝ) ^ (k + p + 8)) :=
      mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by
      have h : k + p + 8 = p + (k + 8) := by omega
      rw [h, pow_add]
      dsimp [A]
      field_simp
      <;> ring

end CatalanCore.Uniform.Content.Generic.Eval

