module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedBall
public import CatalanCore.Uniform.Decay.Machine.Eval.CSqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# DF05 evaluator, ev-core: principal square root, certified by a witness

The principal square root is `csqrt z = exp (log z / 2)` (`0` at `0`). Its ball enclosure uses an
UNTRUSTED integer witness `w` (Newton iteration, `sqrtWit`) and a one-line CHECK, so nothing is
proved about the witness code:

For any integer `w = (wr + wi I)/S` with `wr > 0`, since `s = csqrt z` has `Re s ≥ 0` and `s² = z`,
`(s - w)(s + w) = z - w²` and `|s + w| ≥ Re w = wr/S`, hence
`|s - w| ≤ |z - w²| / (wr/S) ≤ (r/S + errW/S²) / (wr/S)` where `errW = ‖S c - w²‖_{ℓ¹}`.
The result radius is `ceilDiv (r S + errW) wr`. The ball may straddle the cut: then `errW` is
large and the radius says so; no off-cut hypothesis is needed for soundness.
-/

namespace CatalanCore.Uniform.Decay.Machine.Eval

theorem csqrt_sq (z : ℂ) : csqrt z * csqrt z = z := csqrt_mul_self z

/-- `log (csqrt z) = log z / 2`. -/
theorem log_csqrt {z : ℂ} (hz : z ≠ 0) : Complex.log (csqrt z) = Complex.log z / 2 := by
  rw [csqrt_eq_exp_of_ne hz]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have hpi := Real.pi_pos
  apply Complex.log_exp
  · rw [log_div_two_im]; linarith
  · rw [log_div_two_im]; linarith

/-- Newton iteration for the integer square root, structural on the fuel. The result is an
untrusted witness: nothing is proved about it. -/

def isqrtIter : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, n, x => if (x + n / x) / 2 < x then isqrtIter f n ((x + n / x) / 2) else x

/-- Integer square root witness (floor when the iteration has converged). The start value is an
odd number above the root. Untrusted: `sqrtCheck` checks the final witness. (Round 3: a precision-doubling
variant measured no faster in the kernel, 5.65 ms against 5.82 ms at 497 bits, and slower inside `sqrtWit`;
reverted.) -/
def isqrt (n : Nat) : Nat :=
  if n = 0 then 0 else isqrtIter 64 n (2 ^ (Nat.log2 n / 2 + 1) + 1)

/-- The witness for the root of `(a + b I)/S`: `(wr + wi I)/S` with `wr² - wi² ≈ S a`,
`2 wr wi ≈ S b`. The larger component comes from an `isqrt`; the smaller one from the division
`S b / (2 wr)` (resp. `S |b| / (2 wi)`), which stays accurate when the imaginary part is tiny
(the plain `isqrt` of `S (n - a) / 2` loses `a / b` units there). Untrusted, like `isqrt`. -/

def sqrtWit (S : Nat) (a b : Int) : Int × Int :=
  let n : Int := (isqrt (a * a + b * b).toNat : Nat)
  if 0 ≤ a then
    let p : Int := (isqrt ((S * (n + a).toNat) / 2) : Nat)
    (p, ((S : Int) * b) / (2 * p))
  else
    let q : Int := (isqrt ((S * (n - a).toNat) / 2) : Nat)
    (((S : Int) * (b.natAbs : Int)) / (2 * q), if b < 0 then -q else q)

/-- The `ℓ¹` defect `‖S c - w²‖` of a root witness, in units of `1/S²`. -/
def sqrtErr (S : Nat) (b : FBall) (wr wi : Int) : Nat :=
  ((S : Int) * b.re - (wr * wr - wi * wi)).natAbs + ((S : Int) * b.im - 2 * wr * wi).natAbs

theorem sqrtErr_cast (S : Nat) (b : FBall) (wr wi : Int) :
    (sqrtErr S b wr wi : ℝ) =
      |(S : ℝ) * b.re - ((wr : ℝ) * wr - (wi : ℝ) * wi)| + |(S : ℝ) * b.im - 2 * wr * wi| := by
  unfold sqrtErr
  rw [Nat.cast_add, natAbs_cast, natAbs_cast]
  push_cast
  try ring

namespace FBall

/-- The checked root ball for a witness. -/
def sqrtCheck (S : Nat) (b : FBall) (wr wi : Int) : FBall :=
  ⟨wr, wi, ceilDiv (b.rad * S + sqrtErr S b wr wi) wr.toNat⟩

theorem sqrtCheck_sound {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (hz : b.Contains S z)
    (wr wi : Int) (hwr : 0 < wr) : (sqrtCheck S b wr wi).Contains S (csqrt z) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hwr' : (0 : ℝ) < wr := by exact_mod_cast hwr
  have hwrN : ((wr.toNat : ℕ) : ℝ) = (wr : ℝ) := by
    have h : ((wr.toNat : ℕ) : ℤ) = wr := Int.toNat_of_nonneg hwr.le
    exact_mod_cast h
  have hwrNpos : 0 < wr.toNat := by omega
  unfold Contains at hz ⊢
  have hc : (sqrtCheck S b wr wi).cen S = (⟨(wr : ℝ) / S, (wi : ℝ) / S⟩ : ℂ) := rfl
  rw [hc]
  obtain ⟨wc, hwc⟩ : ∃ wc : ℂ, wc = ⟨(wr : ℝ) / S, (wi : ℝ) / S⟩ := ⟨_, rfl⟩
  have hwcre : wc.re = (wr : ℝ) / S := by rw [hwc]
  have hwcim : wc.im = (wi : ℝ) / S := by rw [hwc]
  rw [← hwc]
  -- the defect of the witness
  have hcw : ‖b.cen S - wc * wc‖ ≤ (sqrtErr S b wr wi : ℝ) / (S : ℝ) ^ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (b.cen S - wc * wc).re =
        ((S : ℝ) * b.re - ((wr : ℝ) * wr - (wi : ℝ) * wi)) / (S : ℝ) ^ 2 := by
      simp only [Complex.sub_re, Complex.mul_re, cen_re, hwcre, hwcim]
      field_simp
    have e2 : (b.cen S - wc * wc).im =
        ((S : ℝ) * b.im - 2 * wr * wi) / (S : ℝ) ^ 2 := by
      simp only [Complex.sub_im, Complex.mul_im, cen_im, hwcre, hwcim]
      field_simp
      ring
    rw [e1, e2, sqrtErr_cast, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (S : ℝ) ^ 2),
      ← add_div]
  have h2 : ‖z - wc * wc‖ ≤ (b.rad : ℝ) / S + (sqrtErr S b wr wi : ℝ) / (S : ℝ) ^ 2 := by
    have e : z - wc * wc = (z - b.cen S) + (b.cen S - wc * wc) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hz hcw)
  -- (s - w)(s + w) = z - w²
  have hs := csqrt_sq z
  have hfac : (csqrt z - wc) * (csqrt z + wc) = z - wc * wc := by
    calc (csqrt z - wc) * (csqrt z + wc) = csqrt z * csqrt z - wc * wc := by ring
      _ = z - wc * wc := by rw [hs]
  have hlow : (wr : ℝ) / S ≤ ‖csqrt z + wc‖ := by
    have h1 := (le_abs_self _).trans (Complex.abs_re_le_norm (csqrt z + wc))
    have h3 := csqrt_re_nonneg z
    rw [Complex.add_re, hwcre] at h1
    linarith
  have h1 : ‖csqrt z - wc‖ * ((wr : ℝ) / S) ≤ ‖z - wc * wc‖ := by
    calc ‖csqrt z - wc‖ * ((wr : ℝ) / S) ≤ ‖csqrt z - wc‖ * ‖csqrt z + wc‖ := by gcongr
      _ = ‖(csqrt z - wc) * (csqrt z + wc)‖ := (norm_mul _ _).symm
      _ = ‖z - wc * wc‖ := by rw [hfac]
  -- e * wr * S ≤ rad * S + err
  have h4 : ‖csqrt z - wc‖ * (wr : ℝ) * S ≤ (b.rad : ℝ) * S + (sqrtErr S b wr wi : ℝ) := by
    have h5 := h1.trans h2
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (S : ℝ) ^ 2)
    have e7 : (S : ℝ) ^ 2 * (‖csqrt z - wc‖ * ((wr : ℝ) / S)) = ‖csqrt z - wc‖ * wr * S := by
      field_simp
    have e8 : (S : ℝ) ^ 2 * ((b.rad : ℝ) / S + (sqrtErr S b wr wi : ℝ) / (S : ℝ) ^ 2) =
        (b.rad : ℝ) * S + (sqrtErr S b wr wi : ℝ) := by
      field_simp
    rw [e7, e8] at h6
    exact h6
  have hcd := ceilDiv_ge (b.rad * S + sqrtErr S b wr wi) hwrNpos
  rw [hwrN] at hcd
  push_cast at hcd
  rw [div_le_iff₀ hwr'] at hcd
  have h9 : ‖csqrt z - wc‖ * S ≤ ((ceilDiv (b.rad * S + sqrtErr S b wr wi) wr.toNat : ℕ) : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hwr'
    nlinarith
  show ‖csqrt z - wc‖ ≤ ((sqrtCheck S b wr wi).rad : ℝ) / S
  rw [le_div_iff₀ hS']
  exact h9

end FBall

/-- Principal square root of a ball. `none` when the witness has no positive real part. -/

def FBall.sqrt? (S : Nat) (b : FBall) : Option FBall :=
  match sqrtWit S b.re b.im with
  | (wr, wi) => if 0 < wr then some (FBall.sqrtCheck S b wr wi) else none

theorem FBall.sqrt?_sound {S : ℕ} (hS : 0 < S) {b r : FBall} {z : ℂ} (hz : b.Contains S z)
    (h : FBall.sqrt? S b = some r) : r.Contains S (csqrt z) := by
  unfold FBall.sqrt? at h
  generalize sqrtWit S b.re b.im = w at h
  obtain ⟨wr, wi⟩ := w
  dsimp only at h
  by_cases hw : 0 < wr
  · rw [if_pos hw] at h
    obtain rfl := Option.some.inj h
    exact FBall.sqrtCheck_sound hS hz wr wi hw
  · rw [if_neg hw] at h
    cases h

end CatalanCore.Uniform.Decay.Machine.Eval
