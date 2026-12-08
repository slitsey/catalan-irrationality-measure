module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedSqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# DF05 evaluator, ev-core: principal complex logarithm on a ball

`log? S k N b`: certify `b` off the cut (`offCut`), take `k` checked principal square roots
(`log z = 2^k log (z^(1/2^k))`, `csqrtIter`), subtract `1`, sum the Taylor series of
`log (1 + u) = Σ (-1)^(n+1) u^n / n` to `N` terms by Horner on balls, add the proved geometric tail
`2 ρ^(N+1)` (`ρ ≥ ‖u‖`, `ρ ≤ 1/2`), multiply by `2^k`. Needs no constants (no `π`, no `log 2`).
`k` and `N` are design numbers (precision budget): a bad choice makes the result `none` or wide,
never wrong. An atan is `(log (1 + i x) - log (1 - i x)) / (2 i)` by two calls.
-/

namespace CatalanCore.Uniform.Decay.Machine.Eval

/-! ### Iterated principal square root -/

/-- `k` principal square roots of a ball. -/
def FBall.sqrtIter (S : Nat) : Nat → FBall → Option FBall
  | 0, b => some b
  | k + 1, b => (FBall.sqrt? S b).bind (FBall.sqrtIter S k)

/-- `k` principal square roots of a number. -/
noncomputable def csqrtIter : Nat → ℂ → ℂ
  | 0, z => z
  | k + 1, z => csqrtIter k (csqrt z)

theorem FBall.sqrtIter_sound {S : ℕ} (hS : 0 < S) :
    ∀ (k : Nat) (b r : FBall) (z : ℂ), b.Contains S z → FBall.sqrtIter S k b = some r →
      r.Contains S (csqrtIter k z)
  | 0, b, r, z, hz, h => by
      simp only [FBall.sqrtIter, Option.some.injEq] at h
      subst h
      simpa [csqrtIter] using hz
  | k + 1, b, r, z, hz, h => by
      unfold FBall.sqrtIter at h
      cases hs : FBall.sqrt? S b with
      | none => rw [hs] at h; simp at h
      | some w =>
        rw [hs] at h
        simp only [Option.bind_some] at h
        exact FBall.sqrtIter_sound hS k w r (csqrt z) (FBall.sqrt?_sound hS hz hs) h

theorem two_pow_mul_log_csqrtIter :
    ∀ (k : Nat) (z : ℂ), z ≠ 0 → (2 : ℂ) ^ k * Complex.log (csqrtIter k z) = Complex.log z
  | 0, z, _ => by simp [csqrtIter]
  | k + 1, z, hz => by
      have ih := two_pow_mul_log_csqrtIter k (csqrt z) (csqrt_ne_zero hz)
      have h2 := log_csqrt hz
      simp only [csqrtIter]
      rw [h2] at ih
      calc (2 : ℂ) ^ (k + 1) * Complex.log (csqrtIter k (csqrt z))
          = 2 * ((2 : ℂ) ^ k * Complex.log (csqrtIter k (csqrt z))) := by ring
        _ = Complex.log z := by rw [ih]; ring

/-! ### The Taylor series of `log (1 + u)` by Horner on balls -/

/-- The sign `(-1)^(n+1)`. -/
def sgn (n : Nat) : Int := if n % 2 = 1 then 1 else -1

theorem sgn_cast (n : Nat) : ((sgn n : ℤ) : ℂ) = (-1) ^ (n + 1) := by
  unfold sgn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h' : ¬ n % 2 = 1 := by omega
    rw [if_neg h']
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    rw [pow_succ, pow_mul]; simp
  · rw [if_pos h]
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    subst hk
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; simp

/-- `Σ_{j<m} a_{n+j} u^j` with `a_n = (-1)^(n+1)/n`, by Horner. -/
noncomputable def logPoly (z : ℂ) : Nat → Nat → ℂ
  | 0, _ => 0
  | m + 1, n => ((sgn n : ℤ) : ℂ) / (n : ℂ) + z * logPoly z m (n + 1)

/-- The same on balls. -/

def FBall.logHorner (S : Nat) (u : FBall) : Nat → Nat → FBall
  | 0, _ => FBall.zero
  | m + 1, n => FBall.add (FBall.ofFrac S (sgn n) n) (FBall.mul S u (FBall.logHorner S u m (n + 1)))

theorem FBall.logHorner_sound {S : ℕ} (hS : 0 < S) {u : FBall} {z : ℂ} (hu : u.Contains S z) :
    ∀ m n : Nat, 0 < n → (FBall.logHorner S u m n).Contains S (logPoly z m n)
  | 0, n, _ => by simpa [FBall.logHorner, logPoly] using FBall.zero_sound S
  | m + 1, n, hn => by
      have h1 := FBall.ofFrac_sound hS (sgn n) hn
      have h2 := FBall.mul_sound hS hu (FBall.logHorner_sound hS hu m (n + 1) (by omega))
      exact FBall.add_sound h1 h2

theorem logPoly_sum (z : ℂ) : ∀ m n : Nat, logPoly z m n =
    ∑ j ∈ Finset.range m, ((sgn (j + n) : ℤ) : ℂ) / ((j + n : ℕ) : ℂ) * z ^ j
  | 0, n => by simp [logPoly]
  | m + 1, n => by
      rw [Finset.sum_range_succ', logPoly, logPoly_sum z m (n + 1), Finset.mul_sum]
      have : ∀ j ∈ Finset.range m, z * (((sgn (j + (n + 1)) : ℤ) : ℂ) / ((j + (n + 1) : ℕ) : ℂ) *
          z ^ j) = ((sgn (j + 1 + n) : ℤ) : ℂ) / ((j + 1 + n : ℕ) : ℂ) * z ^ (j + 1) := by
        intro j _
        rw [show j + 1 + n = j + (n + 1) by omega]
        ring
      rw [Finset.sum_congr rfl this]
      simp only [zero_add, pow_zero, mul_one]
      ring

theorem norm_f_le {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (m : ℕ) :
    ‖(-1 : ℂ) ^ (m + 1) * z ^ m / (m : ℂ)‖ ≤ ρ ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have e : ‖(-1 : ℂ) ^ (m + 1) * z ^ m / (m : ℂ)‖ = ‖z‖ ^ m / m := by
      simp [norm_div, norm_mul, norm_pow]
    rw [e]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc ‖z‖ ^ m / m ≤ ‖z‖ ^ m := div_le_self (by positivity) hm1
      _ ≤ ρ ^ m := pow_le_pow_left₀ (norm_nonneg _) hz m

/-- The geometric tail of the logarithm series. -/
theorem log1p_tail {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ ≤ 1 / 2) (N : ℕ) :
    ‖Complex.log (1 + z) - z * logPoly z N 1‖ ≤ 2 * ρ ^ (N + 1) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have hz1 : ‖z‖ < 1 := by linarith
  have hS := Complex.hasSum_taylorSeries_log hz1
  have h2 := (hasSum_nat_add_iff' (N + 1)).mpr hS
  have hlink : ∑ i ∈ Finset.range (N + 1), (-1 : ℂ) ^ (i + 1) * z ^ i / (i : ℂ) =
      z * logPoly z N 1 := by
    rw [logPoly_sum, Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [sgn_cast]
    push_cast
    ring
  rw [hlink] at h2
  have hg : HasSum (fun n : ℕ => ρ ^ (N + 1) * ρ ^ n) (ρ ^ (N + 1) * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ0 (by linarith)).mul_left _
  have hn := h2.norm_le_of_bounded hg (fun n =>
    (norm_f_le hz (n + (N + 1))).trans (le_of_eq (by rw [pow_add, mul_comm])))
  have hinv : (1 - ρ)⁻¹ ≤ 2 := by
    have h : (1 / 2 : ℝ) ≤ 1 - ρ := by linarith
    calc (1 - ρ)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  calc _ ≤ ρ ^ (N + 1) * (1 - ρ)⁻¹ := hn
    _ ≤ ρ ^ (N + 1) * 2 := by gcongr
    _ = _ := by ring

namespace FBall

/-- Ball for `log (1 + z)` from a ball for `z` with `2 (l1 + rad) ≤ S`. -/
def log1pBall (S N : Nat) (u : FBall) : FBall :=
  let P := mul S u (logHorner S u N 1)
  ⟨P.re, P.im, P.rad + ceilDiv (2 * (u.l1 + u.rad) ^ (N + 1)) (S ^ N)⟩

theorem log1pBall_sound {S : ℕ} (hS : 0 < S) {u : FBall} {z : ℂ} (hu : u.Contains S z)
    (hq : 2 * (u.l1 + u.rad) ≤ S) (N : Nat) :
    (log1pBall S N u).Contains S (Complex.log (1 + z)) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hP := mul_sound hS hu (logHorner_sound hS hu N 1 (by norm_num))
  set ρ : ℝ := ((u.l1 + u.rad : ℕ) : ℝ) / S with hρdef
  have hzρ : ‖z‖ ≤ ρ := by
    have h1 := norm_cen_le hS u
    unfold Contains at hu
    have h2 : ‖z‖ ≤ ‖z - u.cen S‖ + ‖u.cen S‖ := by
      have := norm_add_le (z - u.cen S) (u.cen S)
      simpa using this
    rw [hρdef]; push_cast
    rw [add_div]
    linarith
  have hρ : ρ ≤ 1 / 2 := by
    rw [hρdef, div_le_iff₀ hS']
    have : ((2 * (u.l1 + u.rad) : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hq
    push_cast at this ⊢
    linarith
  have hT := log1p_tail hzρ hρ N
  have hpos : 0 < S ^ N := pow_pos hS N
  have hC := ceilDiv_ge (2 * (u.l1 + u.rad) ^ (N + 1)) hpos
  push_cast at hC
  have e : 2 * ρ ^ (N + 1) = (2 * ((u.l1 : ℝ) + u.rad) ^ (N + 1) / (S : ℝ) ^ N) / S := by
    rw [hρdef]; push_cast
    rw [div_pow]; field_simp; ring
  rw [e] at hT
  have hT2 : (2 * ((u.l1 : ℝ) + u.rad) ^ (N + 1) / (S : ℝ) ^ N) / S ≤
      ((ceilDiv (2 * (u.l1 + u.rad) ^ (N + 1)) (S ^ N) : ℕ) : ℝ) / S := by gcongr
  unfold Contains at hP ⊢
  have hcen : (log1pBall S N u).cen S = (mul S u (logHorner S u N 1)).cen S := rfl
  rw [hcen]
  have hrad : ((log1pBall S N u).rad : ℝ) / S =
      ((mul S u (logHorner S u N 1)).rad : ℝ) / S +
        ((ceilDiv (2 * (u.l1 + u.rad) ^ (N + 1)) (S ^ N) : ℕ) : ℝ) / S := by
    simp only [log1pBall, Nat.cast_add]; ring
  rw [hrad]
  have e2 : Complex.log (1 + z) - (mul S u (logHorner S u N 1)).cen S =
      (Complex.log (1 + z) - z * logPoly z N 1) +
        (z * logPoly z N 1 - (mul S u (logHorner S u N 1)).cen S) := by ring
  rw [e2]
  have := (norm_add_le _ _).trans (add_le_add (hT.trans hT2) hP)
  linarith

/-- Principal logarithm of a ball: `k` square-root halvings, `N` series terms. `none` when the ball
is not certified off the cut, or the reduced ball is not within `1/2` of `1`. -/

def log? (S k N : Nat) (b : FBall) : Option FBall :=
  if offCut b then
    match sqrtIter S k b with
    | none => none
    | some w =>
      if 2 * ((sub w (one S)).l1 + (sub w (one S)).rad) ≤ S then
        some (mulInt ((2 ^ k : Nat) : Int) (log1pBall S N (sub w (one S))))
      else none
  else none

theorem log?_sound {S : ℕ} (hS : 0 < S) {k N : Nat} {b r : FBall} {z : ℂ} (hz : b.Contains S z)
    (h : log? S k N b = some r) : z ∈ Complex.slitPlane ∧ r.Contains S (Complex.log z) := by
  unfold log? at h
  by_cases hoff : offCut b = true
  · rw [if_pos hoff] at h
    have hslit := offCut_sound hS hz hoff
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hslit
    refine ⟨hslit, ?_⟩
    cases hw : sqrtIter S k b with
    | none => rw [hw] at h; simp at h
    | some w =>
      rw [hw] at h
      dsimp only at h
      by_cases hq : 2 * ((sub w (one S)).l1 + (sub w (one S)).rad) ≤ S
      · rw [if_pos hq] at h
        obtain rfl := Option.some.inj h
        have hy := sqrtIter_sound hS k b w z hz hw
        have hu := sub_sound hy (one_sound hS)
        have hl := log1pBall_sound hS hu hq N
        have hm := mulInt_sound ((2 ^ k : Nat) : Int) hl
        have e : 1 + (csqrtIter k z - 1) = csqrtIter k z := by ring
        rw [e] at hm
        have e2 : (((2 ^ k : Nat) : Int) : ℂ) * Complex.log (csqrtIter k z) = Complex.log z := by
          push_cast
          exact two_pow_mul_log_csqrtIter k z hz0
        rw [e2] at hm
        exact hm
      · rw [if_neg hq] at h; cases h
  · rw [if_neg hoff] at h; cases h

end FBall

end CatalanCore.Uniform.Decay.Machine.Eval
