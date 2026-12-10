module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaGeometry
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFirstArgument

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset CatalanCore.Uniform.Content.Generic.HOL
open scoped Topology

/-- The arithmetic conditions of the ordinary prime range. -/
structure LownerLambdaOrdinary (S : CauchyScheme) (T p : ℕ) : Prop where
  conductor : lownerLambdaConductor S < p
  span : T < p ^ 2
  shiftDen : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ a.1.den
  coeffDen : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ (S.netCoeff a.1 a.2).den
  numerator : ∀ a ∈ lownerActiveTerms S, |a.1.num| < (p : ℤ)
  shiftHeight : ∀ i < T, ∀ a ∈ lownerActiveTerms S,
    ((a.1.den : ℤ) * (i : ℤ) + a.1.num).natAbs < p ^ 2

theorem lownerLambda_shift_height_le (s : ℚ) (i H T : ℕ)
    (hi : i ≤ T) (hden : s.den ≤ H) (hnum : s.num.natAbs ≤ H) :
    ((s.den : ℤ) * (i : ℤ) + s.num).natAbs ≤ H * (T + 1) := by
  calc
    _ ≤ s.den * i + s.num.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
        Int.natAbs_add_le ((s.den : ℤ) * (i : ℤ)) s.num
    _ ≤ H * T + H := Nat.add_le_add (Nat.mul_le_mul hden hi) hnum
    _ = _ := (Nat.mul_succ H T).symm

/-- A fixed height bounding the conductor and the active rational data. -/
def lownerLambdaArithmeticHeight (S : CauchyScheme) : ℕ :=
  max (lownerLambdaConductor S) ((lownerActiveTerms S).sup fun a =>
    max a.1.den (max a.1.num.natAbs (S.netCoeff a.1 a.2).den))

theorem lownerLambdaArithmeticHeight_pos (S : CauchyScheme) :
    0 < lownerLambdaArithmeticHeight S :=
  (lownerLambdaConductor_pos S).trans_le (le_max_left _ _)

theorem lownerLambda_ordinary_of_height (S : CauchyScheme) (T p : ℕ)
    (hlarge : lownerLambdaArithmeticHeight S < p)
    (hsquare : lownerLambdaArithmeticHeight S * (T + 1) < p ^ 2) :
    LownerLambdaOrdinary S T p := by
  let H := lownerLambdaArithmeticHeight S
  have hTH : T ≤ H * (T + 1) := by
    have hH : 1 ≤ H := lownerLambdaArithmeticHeight_pos S
    exact (Nat.le_succ T).trans (by simpa using Nat.mul_le_mul_right (T + 1) hH)
  have hterm (a : ℚ × ℕ) (ha : a ∈ lownerActiveTerms S) :
      a.1.den ≤ H ∧ a.1.num.natAbs ≤ H ∧ (S.netCoeff a.1 a.2).den ≤ H := by
    have hh : max a.1.den (max a.1.num.natAbs (S.netCoeff a.1 a.2).den) ≤ H :=
      (Finset.le_sup (f := fun a => max a.1.den (max a.1.num.natAbs (S.netCoeff a.1 a.2).den)) ha).trans
        (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans hh,
      (le_max_left _ _).trans ((le_max_right _ _).trans hh),
      (le_max_right _ _).trans ((le_max_right _ _).trans hh)⟩
  have hnot {d : ℕ} (hd : 0 < d) (hle : d ≤ H) : ¬ p ∣ d :=
    fun h => (not_le_of_gt (hle.trans_lt hlarge)) (Nat.le_of_dvd hd h)
  exact ⟨(le_max_left _ _).trans_lt hlarge, hTH.trans_lt hsquare,
    fun a ha => hnot a.1.den_pos (hterm a ha).1,
    fun a ha => hnot (S.netCoeff a.1 a.2).den_pos (hterm a ha).2.2,
    fun a ha => by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (hterm a ha).2.1.trans_lt hlarge,
    fun i hi a ha => (lownerLambda_shift_height_le a.1 i H T hi.le
      (hterm a ha).1 (hterm a ha).2.1).trans_lt hsquare⟩

/-- A fixed linear square threshold suffices for all positive scales. -/
theorem lownerLambda_ordinary_square_threshold (S : CauchyScheme) (g : FrameGeometry) :
    ∃ L : ℕ, 0 < L ∧ ∀ n p : ℕ, 0 < n → lownerLambdaArithmeticHeight S < p → L * n < p ^ 2 →
      LownerLambdaOrdinary S ((g.cell n).1 + 2 * (g.cell n).2) p := by
  let H := lownerLambdaArithmeticHeight S
  obtain ⟨C, hC, hsize⟩ := lownerLambda_cell_height_growth g
  refine ⟨H * (2 * C + 1), Nat.mul_pos (lownerLambdaArithmeticHeight_pos S) (by omega), ?_⟩
  intro n p hn hp hsq
  apply lownerLambda_ordinary_of_height S _ p hp
  refine lt_of_le_of_lt ?_ hsq
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left H
  have h := hsize n
  have hc : C * (n + 1) ≤ (2 * C) * n := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_left C (show n + 1 ≤ 2 * n by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The fixed height and R1 square condition are eventually satisfied
uniformly on any positive-x compact interval. -/
theorem lownerLambda_eventually_ordinary (S : CauchyScheme) (g : FrameGeometry) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, (δ * (n : ℝ) ≤ p) →
      LownerLambdaOrdinary S ((g.cell n).1 + 2 * (g.cell n).2) p := by
  let H := lownerLambdaArithmeticHeight S
  obtain ⟨L, hL, hlim⟩ := lownerLambda_ordinary_square_threshold S g
  have hδsq : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ.ne'
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((H : ℝ) / δ) ((L : ℝ) / δ ^ 2))
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn p hp
  have hn1 : 0 < n := (Nat.succ_le_iff.mp ((le_max_left 1 N).trans hn))
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hHp : (H : ℝ) < p := by
    have h := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt (hN.trans_le hnN))
    exact (by simpa only [mul_comm] using h : (H : ℝ) < δ * (n : ℝ)).trans_le hp
  have hsquare : (L : ℝ) * n < (p : ℝ) ^ 2 := by
    have hcond := (div_lt_iff₀ hδsq).mp ((le_max_right _ _).trans_lt (hN.trans_le hnN))
    have h₂ := mul_lt_mul_of_pos_right hcond hnR
    have h₃ : (δ * (n : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hδ.le hnR.le) hp 2
    nlinarith only [h₂, h₃]
  exact hlim n p hn1 (by exact_mod_cast hHp) (by exact_mod_cast hsquare)

end CatalanCore.Uniform.Content.Generic.UR
