module

public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurent

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset
open LogLaurent

/-! ## Lower-bound hypothesis of `represents_inv` / `represents_log`

The shape the reciprocal and logarithm closures consume: `m ρ^(i0 - q) ≤ ‖f ρ‖` on the whole segment `(0, 1]`.
The computed Boolean check is leading-term dominance: the leading ball (index `i0`) avoids `0`, every lower
coefficient is exactly `0`, and the lower bound of the leading term, minus the upper bounds of the rest of the
explicit part and of the remainder (all weighted by `ρ ≤ 1`), is positive. -/

/-- the lower bound hypothesis of `represents_inv` / `represents_log` -/
def LowerBoundOn (A : LogLaurent) (m : ℚ) (i0 : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (m : ℝ) * ρ ^ ((i0 : ℤ) - (A.q : ℤ)) ≤ ‖f ρ‖

/-- a lower bound of the modulus of every point of the ball (`(m - rad)/S`) -/
def FBall.lowNorm (S : ℕ) (b : FBall) : ℚ := ((b.m : ℚ) - b.rad) / S

theorem FBall.lowNorm_le {S : ℕ} (hS : 0 < S) {b : FBall} {z : ℂ} (h : b.Contains S z) :
    ((FBall.lowNorm S b : ℚ) : ℝ) ≤ ‖z‖ := by
  have hc := FBall.le_norm_cen hS b
  have h3 : ((FBall.lowNorm S b : ℚ) : ℝ) = (b.m : ℝ) / S - (b.rad : ℝ) / S := by
    unfold FBall.lowNorm; push_cast; ring
  have h4 : ‖b.cen S‖ ≤ ‖z‖ + ‖z - b.cen S‖ := by
    calc ‖b.cen S‖ = ‖z - (z - b.cen S)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖z - b.cen S‖ := by
        have := norm_sub_le z (z - b.cen S); exact this
  have h5 : ‖z - b.cen S‖ ≤ (b.rad : ℝ) / S := h
  rw [h3]; linarith

/-- the computed check: `some m` with `m > 0` and `m ρ^(i0 - q) ≤ ‖f ρ‖` on `(0, 1]` for every `f` represented by
the log-free germ `A` whose coefficients below `i0` vanish. -/
def lowerBound? (S : ℕ) (A : LogLaurent) (i0 : ℕ) : Option ℚ :=
  if A.coeffs.length = 1 ∧ i0 < (A.ser 0).len ∧ (i0 : ℤ) - (A.q : ℤ) ≤ A.ord ∧
      (List.range i0).all (fun i => decide (((A.ser 0).get i).re = 0 ∧ ((A.ser 0).get i).im = 0 ∧
        ((A.ser 0).get i).rad = 0)) then
    let m : ℚ := FBall.lowNorm S ((A.ser 0).get i0) -
      ∑ i ∈ Finset.Ico (i0 + 1) (A.ser 0).len, FBall.normUp S ((A.ser 0).get i) - A.rem
    if 0 < m then some m else none
  else none

theorem zero_ball_contains {S : ℕ} {b : FBall} {z : ℂ} (hre : b.re = 0) (him : b.im = 0) (hr : b.rad = 0)
    (h : b.Contains S z) : z = 0 := by
  unfold FBall.Contains at h
  have hc : b.cen S = 0 := by apply Complex.ext <;> simp [FBall.cen, hre, him]
  rw [hc, hr] at h
  simpa using h

theorem lowerBound?_sound {S : ℕ} (hS : 0 < S) {A : LogLaurent} {f : ℝ → ℂ} (hf : A.Represents S f)
    {i0 : ℕ} {m : ℚ} (h : lowerBound? S A i0 = some m) : 0 < m ∧ LowerBoundOn A m i0 f := by
  obtain ⟨a, hEnc, hrem, -, hbd⟩ := hf
  unfold lowerBound? at h
  split_ifs at h with hc
  obtain ⟨hlen1, hi0, hν, hz⟩ := hc
  dsimp only at h
  split_ifs at h with hm
  have h' := Option.some.inj h
  subst h'
  refine ⟨hm, ?_⟩
  intro ρ hρ
  obtain ⟨hρ0, hρ1⟩ := hρ
  set n := (A.ser 0).len with hn
  have hEn := hEnc 0
  have hzero : ∀ i < i0, a 0 i = 0 := by
    intro i hi
    have hmem := List.all_eq_true.mp hz i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at hmem
    exact zero_ball_contains hmem.1 hmem.2.1 hmem.2.2 (hEn i (lt_trans hi hi0))
  set ν : ℤ := (i0 : ℤ) - (A.q : ℤ) with hνdef
  have hρν : 0 < ρ ^ ν := zpow_pos hρ0 ν
  -- explicit part
  have hE : A.evalAt a ρ = ∑ i ∈ Finset.range n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) := by
    unfold LogLaurent.evalAt
    rw [hlen1]; simp <;> rfl
  have hsplit : ∑ i ∈ Finset.range n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) =
      a 0 i0 * (ρ : ℂ) ^ ν + ∑ i ∈ Finset.Ico (i0 + 1) n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hi0.le,
      Finset.sum_eq_sum_Ico_succ_bot hi0]
    have : ∑ i ∈ Finset.range i0, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i (Finset.mem_range.mp hi)]; simp
    rw [this, zero_add]
  -- the rest
  have hrest : ‖∑ i ∈ Finset.Ico (i0 + 1) n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))‖ ≤
      (∑ i ∈ Finset.Ico (i0 + 1) n, ((FBall.normUp S ((A.ser 0).get i) : ℚ) : ℝ)) * ρ ^ ν := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    rw [norm_mul, norm_czpow hρ0]
    have h1 := FBall.norm_le_normUp hS (hEn i hi2)
    have h2 : ρ ^ ((i : ℤ) - (A.q : ℤ)) ≤ ρ ^ ν := zpow_mono_le hρ0 hρ1 (by omega)
    exact mul_le_mul h1 h2 (zpow_pos hρ0 _).le (by
      exact (norm_nonneg _).trans h1)
  have hlead : ((FBall.lowNorm S ((A.ser 0).get i0) : ℚ) : ℝ) * ρ ^ ν ≤ ‖a 0 i0 * (ρ : ℂ) ^ ν‖ := by
    rw [norm_mul, norm_czpow hρ0]
    exact mul_le_mul_of_nonneg_right (FBall.lowNorm_le hS (hEn i0 hi0)) hρν.le
  have hR := hbd ρ ⟨hρ0, hρ1⟩
  have hR2 : ‖f ρ - A.evalAt a ρ‖ ≤ (A.rem : ℝ) * ρ ^ ν :=
    hR.trans (mul_le_mul_of_nonneg_left (zpow_mono_le hρ0 hρ1 hν) (by exact_mod_cast hrem))
  have htri : ‖A.evalAt a ρ‖ ≤ ‖f ρ‖ + ‖f ρ - A.evalAt a ρ‖ := by
    calc ‖A.evalAt a ρ‖ = ‖f ρ - (f ρ - A.evalAt a ρ)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  have htri2 : ‖a 0 i0 * (ρ : ℂ) ^ ν‖ ≤ ‖A.evalAt a ρ‖ +
      ‖∑ i ∈ Finset.Ico (i0 + 1) n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))‖ := by
    rw [hE, hsplit]
    calc ‖a 0 i0 * (ρ : ℂ) ^ ν‖ = ‖(a 0 i0 * (ρ : ℂ) ^ ν + ∑ i ∈ Finset.Ico (i0 + 1) n,
          a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))) - ∑ i ∈ Finset.Ico (i0 + 1) n,
          a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have hmcast : ((FBall.lowNorm S ((A.ser 0).get i0) -
      ∑ i ∈ Finset.Ico (i0 + 1) n, FBall.normUp S ((A.ser 0).get i) - A.rem : ℚ) : ℝ) =
      ((FBall.lowNorm S ((A.ser 0).get i0) : ℚ) : ℝ) -
      ∑ i ∈ Finset.Ico (i0 + 1) n, ((FBall.normUp S ((A.ser 0).get i) : ℚ) : ℝ) - (A.rem : ℝ) := by
    push_cast; ring
  rw [hmcast]
  nlinarith [hrest, hlead, hR2, htri, htri2]

/-- the reciprocal closure with the lower bound supplied by the check -/
theorem represents_inv_of_check {S : ℕ} (hS : 0 < S) {A AI : LogLaurent} {f : ℝ → ℂ}
    (hf : A.Represents S f) {i0 : ℕ} {m : ℚ} (hchk : lowerBound? S A i0 = some m)
    (hinv : A.inv? S m i0 = some AI) : AI.Represents S (fun ρ => (f ρ)⁻¹) :=
  represents_inv hS hf hinv (lowerBound?_sound hS hf hchk).2

/-- the logarithm closure with the lower bound supplied by the check -/
theorem represents_log_of_check {S : ℕ} (hS : 0 < S) {A B AI : LogLaurent} {Φ Φ' : ℝ → ℂ}
    (hΦ : A.Represents S Φ) (hΦ' : B.Represents S Φ')
    (hder : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' ρ) ρ)
    (hslit : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, Φ ρ ∈ Complex.slitPlane)
    {i0 : ℕ} {m : ℚ} (hchk : lowerBound? S A i0 = some m) (hinv : A.inv? S m i0 = some AI)
    (hlead : (i0 : ℤ) - (A.q : ℤ) < A.ord)
    {k N : ℕ} {lb : FBall} (hlb : FBall.log? S k N ((A.ser 0).get i0) = some lb)
    (hord : 0 ≤ (B.mul S AI).ord) :
    ((B.mul S AI).primitive lb).Represents S (fun ρ => Complex.log (Φ ρ)) :=
  represents_log hS hΦ hΦ' hder hslit hinv (lowerBound?_sound hS hΦ hchk).2 hlead hlb hord


#print axioms lowerBound?_sound
#print axioms represents_inv_of_check
#print axioms represents_log_of_check

end CatalanCore.Uniform.Decay.Machine.Eval
