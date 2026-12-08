module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedBall
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedInv
public import CatalanCore.Uniform.Decay.Machine.Eval.BallContr
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# DF05 evaluator, ev-core: the `e`-th root of a ball, certified by a contraction

For every `e ≥ 1` (not only `e ∈ {1, 2}`), `FBall.rootCheck` is a Boolean check on an UNTRUSTED
integer witness `w = (wr + wi I)/S` and a radius `ρ/S`: the chord Newton map `y ↦ y - (y^e - z)/(e w^(e-1))`
contracts the closed ball `B(w, ρ/S)` into itself for every `z` of the input ball `b`
(`contraction_disc`, the same contraction as `solveRoot?`; this is `FixedSqrt`'s job for `e = 2`).
Soundness: the ball holds exactly one `e`-th root of every `z` in `b`, and it is not `0`.
The root is the one in the ball: the sheet (principal or not) is chosen by the witness, and the
caller (`wDisc?`) selects the sheet by the hand-off check, so no branch is promised here.

Check, with `m = max |wr| |wi|` (so `m/S ≤ ‖w‖`), `M = m^(e-1)`, `T = (m + ρ)^(e-1)`, and the defect
`X = ‖S^(e-1) b - w^e S^e‖₁ + rad · S^(e-1)` (units of `1/S^e`):
`ρ < m`, `T < 2 M`, `X + T ρ e ≤ 2 ρ e M`. The contraction constant is `q = T/M - 1 < 1`.
-/

namespace CatalanCore.Uniform.Decay.Machine.Eval

/-- `(wr + wi I)^n` on the Gaussian integers. -/
def cpowZ (wr wi : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (wr * (cpowZ wr wi n).1 - wi * (cpowZ wr wi n).2,
              wr * (cpowZ wr wi n).2 + wi * (cpowZ wr wi n).1)

theorem cpowZ_cast (wr wi : ℤ) : ∀ n : ℕ,
    (((cpowZ wr wi n).1 : ℤ) : ℂ) + (((cpowZ wr wi n).2 : ℤ) : ℂ) * Complex.I =
      ((wr : ℂ) + (wi : ℂ) * Complex.I) ^ n
  | 0 => by simp [cpowZ]
  | n + 1 => by
      have ih := cpowZ_cast wr wi n
      rw [pow_succ', ← ih]
      simp only [cpowZ]
      push_cast
      linear_combination (-(wi : ℂ) * ((cpowZ wr wi n).2 : ℤ)) * Complex.I_sq

/-- The `ℓ¹` defect `S^(e-1) b - w^e S^e` of a root witness, in units of `1/S^e`. -/
def rootErr (S e : ℕ) (b : FBall) (wr wi : ℤ) : ℕ :=
  (((cpowZ wr wi e).1 - (S : ℤ) ^ (e - 1) * b.re).natAbs +
    ((cpowZ wr wi e).2 - (S : ℤ) ^ (e - 1) * b.im).natAbs)

/-- The checked data: witness `(wr, wi)`, radius `ρ`. -/
def rootCheck (S e : ℕ) (b : FBall) (wr wi : ℤ) (ρ : ℕ) : Bool :=
  decide (1 ≤ e ∧ ρ < max wr.natAbs wi.natAbs ∧
    (max wr.natAbs wi.natAbs + ρ) ^ (e - 1) < 2 * max wr.natAbs wi.natAbs ^ (e - 1) ∧
    (rootErr S e b wr wi + b.rad * S ^ (e - 1)) + (max wr.natAbs wi.natAbs + ρ) ^ (e - 1) * ρ * e ≤
      2 * ρ * e * max wr.natAbs wi.natAbs ^ (e - 1))

theorem norm_one_add_pow_sub_one {u : ℂ} : ∀ k : ℕ, ‖(1 + u) ^ k - 1‖ ≤ (1 + ‖u‖) ^ k - 1
  | 0 => by simp
  | k + 1 => by
      have ih := norm_one_add_pow_sub_one (u := u) k
      have e : (1 + u) ^ (k + 1) - 1 = (1 + u) * ((1 + u) ^ k - 1) + u := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h1 : ‖1 + u‖ ≤ 1 + ‖u‖ := (norm_add_le _ _).trans (by simp)
      have h2 : 0 ≤ ‖(1 + u) ^ k - 1‖ := norm_nonneg _
      have h3 : ‖1 + u‖ * ‖(1 + u) ^ k - 1‖ ≤ (1 + ‖u‖) * ((1 + ‖u‖) ^ k - 1) :=
        mul_le_mul h1 ih h2 (by positivity)
      calc _ ≤ (1 + ‖u‖) * ((1 + ‖u‖) ^ k - 1) + ‖u‖ := by linarith
        _ = _ := by ring

theorem norm_int_add_mul_I (A B : ℤ) : ‖((A : ℤ) : ℂ) + ((B : ℤ) : ℂ) * Complex.I‖ ≤ |(A : ℝ)| + |(B : ℝ)| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp

theorem final_ineq {A B s sk c Mm Tt ρ : ℝ} (hs : 0 < s) (hsk : 0 < sk) (hc : 0 < c) (hM : 0 < Mm)
    (h : A + B * sk + Tt * ρ * c ≤ 2 * ρ * c * Mm) :
    (A / (sk * s) + B / s) / (c * (Mm / sk)) + (Tt / Mm - 1) * (ρ / s) ≤ ρ / s := by
  have e : (A / (sk * s) + B / s) / (c * (Mm / sk)) + (Tt / Mm - 1) * (ρ / s) - ρ / s =
      (A + B * sk + Tt * ρ * c - 2 * ρ * c * Mm) / (s * (c * Mm)) := by
    field_simp
    ring
  have h0 : (A + B * sk + Tt * ρ * c - 2 * ρ * c * Mm) / (s * (c * Mm)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

theorem rootCheck_sound {S e : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z)
    {wr wi : ℤ} {ρ : ℕ} (h : rootCheck S e b wr wi ρ = true) :
    ∃ s : ℂ, (⟨wr, wi, ρ⟩ : FBall).Contains S s ∧ s ^ e = z ∧ s ≠ 0 ∧
      ∀ y : ℂ, (⟨wr, wi, ρ⟩ : FBall).Contains S y → y ^ e = z → y = s := by
  unfold rootCheck at h
  rw [decide_eq_true_eq] at h
  obtain ⟨he, hρm, hT, hX⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hT hX
  generalize hmdef : max wr.natAbs wi.natAbs = m at hρm hT hX
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hmpos : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hmpos
  set wB : FBall := ⟨wr, wi, ρ⟩ with hwB
  set w : ℂ := wB.cen S with hw
  have hμ : (m : ℝ) / S ≤ ‖w‖ := by
    have := FBall.le_norm_cen hS wB
    have hm : wB.m = m := by simp [FBall.m, hwB, hmdef]
    rwa [hm] at this
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hμ
  have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
  set R : ℝ := (ρ : ℝ) / S with hR
  have hR0 : 0 ≤ R := by positivity
  -- the ratio bound
  have hratio : ∀ η : ℂ, ‖η - w‖ ≤ R → ‖(η - w) / w‖ ≤ (ρ : ℝ) / m := by
    intro η hη
    rw [norm_div]
    calc ‖η - w‖ / ‖w‖ ≤ R / ((m : ℝ) / S) := by
          apply div_le_div₀ hR0 hη (by positivity) hμ
      _ = (ρ : ℝ) / m := by rw [hR]; field_simp
  set M : ℝ := (m : ℝ) ^ k with hM
  set T : ℝ := ((m : ℝ) + ρ) ^ k with hTdef
  have hMpos : 0 < M := by positivity
  have hTM : T / M = (1 + (ρ : ℝ) / m) ^ k := by
    rw [hTdef, hM, ← div_pow]; congr 1; field_simp
  have hTc : T < 2 * M := by
    have : ((((m + ρ) ^ k : ℕ)) : ℝ) < ((2 * m ^ k : ℕ) : ℝ) := by exact_mod_cast hT
    push_cast at this; exact this
  set q : ℝ := (1 + (ρ : ℝ) / m) ^ k - 1 with hq
  have hq0 : 0 ≤ q := by
    have hρm0 : (0 : ℝ) ≤ (ρ : ℝ) / m := by positivity
    have : (1 : ℝ) ≤ (1 + (ρ : ℝ) / m) ^ k := one_le_pow₀ (by linarith)
    linarith
  have hq1 : q < 1 := by
    have : (1 + (ρ : ℝ) / m) ^ k < 2 := by
      rw [← hTM, div_lt_iff₀ hMpos]; linarith
    linarith
  -- derivative bound
  have hder : ∀ η ∈ Metric.closedBall w R,
      ‖1 - (((k + 1 : ℕ) : ℂ) * η ^ (k + 1 - 1)) / (((k + 1 : ℕ) : ℂ) * w ^ (k + 1 - 1))‖ ≤ q := by
    intro η hη
    rw [Metric.mem_closedBall, dist_eq_norm] at hη
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have e1 : 1 - (((k + 1 : ℕ) : ℂ) * η ^ (k + 1 - 1)) / (((k + 1 : ℕ) : ℂ) * w ^ (k + 1 - 1)) =
        -((1 + (η - w) / w) ^ k - 1) := by
      simp only [Nat.add_sub_cancel]
      have : 1 + (η - w) / w = η / w := by field_simp; ring
      rw [this, div_pow]
      field_simp
      ring
    rw [e1, norm_neg]
    refine (norm_one_add_pow_sub_one k).trans ?_
    have := hratio η hη
    have h3 : (1 + ‖(η - w) / w‖) ^ k ≤ (1 + (ρ : ℝ) / m) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    rw [hq]; linarith
  -- the map condition
  have hmap : ‖(w ^ (k + 1) - z) / (((k + 1 : ℕ) : ℂ) * w ^ (k + 1 - 1))‖ + q * R ≤ R := by
    simp only [Nat.add_sub_cancel]
    have hwc : w = ((wr : ℂ) + (wi : ℂ) * Complex.I) / (S : ℂ) := by
      apply Complex.ext <;> simp [hw, hwB, FBall.cen]
    have hbc : b.cen S = ((b.re : ℂ) + (b.im : ℂ) * Complex.I) / (S : ℂ) := by
      apply Complex.ext <;> simp [FBall.cen]
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    have hpow := cpowZ_cast wr wi (k + 1)
    have e : w ^ (k + 1) - b.cen S =
        ((((cpowZ wr wi (k + 1)).1 - (S : ℤ) ^ k * b.re : ℤ) : ℂ) +
          (((cpowZ wr wi (k + 1)).2 - (S : ℤ) ^ k * b.im : ℤ) : ℂ) * Complex.I) /
          (S : ℂ) ^ (k + 1) := by
      rw [hwc, hbc, div_pow, ← hpow]
      push_cast
      field_simp
      ring
    have hdef : ‖w ^ (k + 1) - b.cen S‖ ≤ (rootErr S (k + 1) b wr wi : ℝ) / (S : ℝ) ^ (k + 1) := by
      rw [e, norm_div, norm_pow, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (norm_int_add_mul_I _ _).trans ?_
      simp only [rootErr, Nat.cast_add, natAbs_cast, Nat.add_sub_cancel]
      exact le_refl _
    have hzc : ‖z - b.cen S‖ ≤ (b.rad : ℝ) / S := hz
    have hfn : ‖w ^ (k + 1) - z‖ ≤ (rootErr S (k + 1) b wr wi : ℝ) / (S : ℝ) ^ (k + 1) + (b.rad : ℝ) / S := by
      have e2 : w ^ (k + 1) - z = (w ^ (k + 1) - b.cen S) - (z - b.cen S) := by ring
      rw [e2]
      exact (norm_sub_le _ _).trans (add_le_add hdef hzc)
    have hdn : (((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / S) ^ k ≤ ‖((k + 1 : ℕ) : ℂ) * w ^ k‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      gcongr
    have hdpos : 0 < (((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / S) ^ k := by positivity
    have hq1' : ‖(w ^ (k + 1) - z) / (((k + 1 : ℕ) : ℂ) * w ^ k)‖ ≤
        ((rootErr S (k + 1) b wr wi : ℝ) / (S : ℝ) ^ (k + 1) + (b.rad : ℝ) / S) /
          ((((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / S) ^ k) := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hfn hdpos hdn
    have hXc : ((rootErr S (k + 1) b wr wi : ℝ) + (b.rad : ℝ) * (S : ℝ) ^ k) +
        T * ρ * ((k + 1 : ℕ) : ℝ) ≤ 2 * ρ * ((k + 1 : ℕ) : ℝ) * M := by
      have h' : (((rootErr S (k + 1) b wr wi + b.rad * S ^ k) + (m + ρ) ^ k * ρ * (k + 1) : ℕ) : ℝ) ≤
          ((2 * ρ * (k + 1) * m ^ k : ℕ) : ℝ) := by exact_mod_cast hX
      push_cast at h' ⊢
      rw [hTdef, hM]
      exact h'
    have hfin : ((rootErr S (k + 1) b wr wi : ℝ) / (S : ℝ) ^ (k + 1) + (b.rad : ℝ) / S) /
          ((((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / S) ^ k) + q * R ≤ R := by
      have hq' : q = T / M - 1 := by rw [hq, hTM]
      have e3 : (S : ℝ) ^ (k + 1) = (S : ℝ) ^ k * S := pow_succ _ _
      have e4 : ((m : ℝ) / S) ^ k = M / (S : ℝ) ^ k := by rw [hM, div_pow]
      rw [hq', hR, e3, e4]
      exact final_ineq hS' (by positivity) (by positivity) hMpos hXc
    linarith
  have hd0 : ((k + 1 : ℕ) : ℂ) * w ^ (k + 1 - 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (pow_ne_zero _ hw0)
  obtain ⟨r, hrmem, hr0, huniq, -, -⟩ := contraction_disc
    (f := fun y : ℂ => y ^ (k + 1) - z) (f' := fun y => ((k + 1 : ℕ) : ℂ) * y ^ (k + 1 - 1))
    (fun y => (hasDerivAt_pow (k + 1) y).sub_const z) hd0 hR0 hq0 hq1 hder hmap
  have hlow : (m : ℝ) / S - R ≤ ‖w‖ - R := by linarith
  have hrr : ‖r - w‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hrmem
  refine ⟨r, hrr, by simpa [sub_eq_zero] using hr0, ?_, ?_⟩
  · intro hr
    have h1 : ‖w‖ ≤ ‖r - w‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub 0 r w
      simpa [hr, norm_sub_rev] using this
    have h2 : (ρ : ℝ) < m := by exact_mod_cast hρm
    have h3 : R < (m : ℝ) / S := by rw [hR]; gcongr
    linarith
  · intro y hy hyz
    exact huniq y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy) (by simpa [sub_eq_zero] using hyz)

/-! ### The search for a witness (untrusted) and the ball root -/

/-- The chord/Newton step `w ↦ ((e-1) w + c / w^(e-1)) / e` on centres (rounding is untrusted). -/
def rootStep (S e : ℕ) (c w : FBall) : FBall :=
  match FBall.inv? S (FBall.pow S w (e - 1)) with
  | none => w
  | some i =>
    let t := FBall.mul S c i
    ⟨(((e : ℤ) - 1) * w.re + t.re) / (e : ℤ), (((e : ℤ) - 1) * w.im + t.im) / (e : ℤ), 0⟩

def rootIter (S e : ℕ) (c : FBall) : ℕ → FBall → FBall
  | 0, w => w
  | n + 1, w => rootIter S e c n (rootStep S e c w)

/-- Starting points: a real number above `|c|^(1/e)` (to a factor 2), tilted by `t/4`. -/
def rootStart (S e : ℕ) (b : FBall) (t : ℤ) : FBall :=
  let R : ℤ := (2 : ℤ) ^ ((Nat.log2 (S ^ (e - 1) * b.l1) + e) / e)
  ⟨R, t * R / 4, 0⟩

/-- The radius: iterate `ρ ↦ ⌈X / (e (2M - T(ρ)))⌉` downward from above. -/
def rootRadIter (S e : ℕ) (b : FBall) (wr wi : ℤ) : ℕ → ℕ → ℕ
  | 0, ρ => ρ
  | n + 1, ρ =>
    if (max wr.natAbs wi.natAbs + ρ) ^ (e - 1) < 2 * max wr.natAbs wi.natAbs ^ (e - 1) then
      rootRadIter S e b wr wi n
        (ceilDiv (rootErr S e b wr wi + b.rad * S ^ (e - 1))
          (e * (2 * max wr.natAbs wi.natAbs ^ (e - 1) - (max wr.natAbs wi.natAbs + ρ) ^ (e - 1))))
    else ρ

def rootTry (S e : ℕ) (b : FBall) (t : ℤ) : Option FBall :=
  let w := rootIter S e b 16 (rootStart S e b t)
  let ρ := rootRadIter S e b w.re w.im 6
    (2 * ceilDiv (rootErr S e b w.re w.im + b.rad * S ^ (e - 1)) (e * max w.re.natAbs w.im.natAbs ^ (e - 1)) + 1)
  if rootCheck S e b w.re w.im ρ then some ⟨w.re, w.im, ρ⟩ else none

namespace FBall

/-- An `e`-th root ball of `b`, for any `e ≥ 1`: the first of five tilted Newton witnesses that
passes `rootCheck`. `none` when no witness passes. -/
def root? (S e : ℕ) (b : FBall) : Option FBall :=
  [0, 2, -2, 4, -4].foldr (fun t acc => (rootTry S e b t).or acc) none

theorem rootCheck_pos {S e : ℕ} {b : FBall} {wr wi : ℤ} {ρ : ℕ}
    (h : rootCheck S e b wr wi ρ = true) : 1 ≤ e := by
  unfold rootCheck at h
  rw [decide_eq_true_eq] at h
  exact h.1

theorem root?_sound {S e : ℕ} (hS : 0 < S) {b r : FBall} {z : ℂ} (hz : b.Contains S z)
    (h : root? S e b = some r) :
    1 ≤ e ∧ ∃ s : ℂ, r.Contains S s ∧ s ^ e = z ∧ s ≠ 0 ∧
      ∀ y : ℂ, r.Contains S y → y ^ e = z → y = s := by
  have key : ∀ ts : List ℤ, ts.foldr (fun t acc => (rootTry S e b t).or acc) none = some r →
      ∃ t ∈ ts, rootTry S e b t = some r := by
    intro ts
    induction ts with
    | nil => intro h; simp at h
    | cons t ts ih =>
      intro h
      simp only [List.foldr_cons] at h
      cases ht : rootTry S e b t with
      | some r' =>
        rw [ht] at h
        simp only [Option.some_or, Option.some.injEq] at h
        exact ⟨t, List.mem_cons_self, by rw [ht, h]⟩
      | none =>
        rw [ht] at h
        simp only [Option.none_or] at h
        obtain ⟨t', ht', h'⟩ := ih h
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩
  obtain ⟨t, -, ht⟩ := key _ h
  unfold rootTry at ht
  simp only [] at ht
  split_ifs at ht with hc
  obtain rfl := Option.some.inj ht
  exact ⟨rootCheck_pos hc, rootCheck_sound hS hz hc⟩

end FBall

-- smoke tests of the witness search (kernel)
example : (FBall.root? (scaleOf 64) 3 (FBall.ofInt (scaleOf 64) 8)).isSome = true := by decide +kernel
example : (FBall.root? (scaleOf 64) 3 (FBall.ofInt (scaleOf 64) (-8))).isSome = true := by decide +kernel
example : (FBall.root? (scaleOf 64) 4 (FBall.ofInt (scaleOf 64) (-16))).isSome = true := by decide +kernel
example : (FBall.root? (scaleOf 64) 5 ⟨(scaleOf 64 : ℤ) / 100000, (scaleOf 64 : ℤ) / 70000, 3⟩).isSome = true := by
  decide +kernel

#print axioms CatalanCore.Uniform.Decay.Machine.Eval.rootCheck_sound
#print axioms CatalanCore.Uniform.Decay.Machine.Eval.FBall.root?_sound

end CatalanCore.Uniform.Decay.Machine.Eval
