module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Crossing.Bound
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open MeasureTheory Filter Topology Set
open CatalanCore.Uniform.Decay.Class
open scoped ENNReal

private noncomputable def badCrossing (a : ℝ) (K n : ℕ) : Set ℝ :=
  ⋃ k ∈ Finset.Icc (-(((n + 1) * K : ℕ) : ℤ)) (((n + 1) * K : ℕ) : ℤ),
    Metric.ball (((k : ℝ) + a) / (n + 1 : ℕ)) (1 / ((n + 1 : ℕ) : ℝ) ^ 3)

private theorem card_signed_interval (t : ℕ) :
    (Finset.Icc (-(t : ℤ)) (t : ℤ)).card = 2 * t + 1 := by
  rw [Int.card_Icc]
  omega

private theorem badCrossing_measure (a : ℝ) (K n : ℕ) :
    volume (badCrossing a K n) ≤ ENNReal.ofReal ((4 * (K : ℝ) + 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hn0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  unfold badCrossing
  calc
    _ ≤ ∑ k ∈ Finset.Icc (-(((n + 1) * K : ℕ) : ℤ)) (((n + 1) * K : ℕ) : ℤ),
        volume (Metric.ball (((k : ℝ) + a) / (n + 1 : ℕ)) (1 / ((n + 1 : ℕ) : ℝ) ^ 3)) :=
      measure_biUnion_finset_le _ _
    _ = ((2 * ((n + 1) * K) + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 / ((n + 1 : ℕ) : ℝ) ^ 3) := by
      simp_rw [Real.volume_ball]
      simp only [Finset.sum_const, card_signed_interval, nsmul_eq_mul, mul_one_div]
    _ = ENNReal.ofReal (((2 * ((n + 1) * K) + 1 : ℕ) : ℝ) * (2 / ((n + 1 : ℕ) : ℝ) ^ 3)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      push_cast
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 3)).mpr
      have he : ((4 * (K : ℝ) + 2) / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) ^ 3 = (4 * (K : ℝ) + 2) * ((n : ℝ) + 1) := by field_simp <;> ring
      rw [he]
      nlinarith)

private theorem badCrossing_summable (a : ℝ) (K : ℕ) :
    (∑' n : ℕ, volume (badCrossing a K n)) ≠ ∞ := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs : Summable (fun n : ℕ => (4 * (K : ℝ) + 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hh := ((summable_nat_add_iff 1).mpr hp).mul_left (4 * (K : ℝ) + 2)
    simpa only [mul_one_div] using hh
  exact ((ENNReal.tsum_le_tsum fun n => badCrossing_measure a K n).trans_lt hs.tsum_ofReal_lt_top).ne

/-- Almost every crossing has eventual cubic clearance from one translated lattice. -/
theorem ae_crossing_clearance_offset_succ (a : ℝ) :
    ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      1 / ((n + 1 : ℕ) : ℝ) ^ 3 ≤ |x - ((k : ℝ) + a) / (n + 1 : ℕ)| := by
  have hb : ∀ K : ℕ, ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop, x ∉ badCrossing a K n :=
    fun K => ae_eventually_notMem (badCrossing_summable a K)
  filter_upwards [ae_all_iff.mpr hb] with x hx
  let K : ℕ := ⌈|x|⌉₊ + ⌈|a|⌉₊ + 2
  have hK : |x| + |a| + 1 ≤ (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith [Nat.le_ceil |x|, Nat.le_ceil |a|]
  refine (hx K).mono fun n hn k => ?_
  by_contra hdist
  have hd : |x - ((k : ℝ) + a) / (n + 1 : ℕ)| < 1 / ((n + 1 : ℕ) : ℝ) ^ 3 := lt_of_not_ge hdist
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hn0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hr : 1 / ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 1 := (div_le_one (pow_pos hn0 3)).mpr (one_le_pow₀ hn1)
  have hcenter : -(|x| + 1) ≤ ((k : ℝ) + a) / (n + 1 : ℕ) ∧
      ((k : ℝ) + a) / (n + 1 : ℕ) ≤ |x| + 1 := by
    have hd' := abs_lt.mp hd
    constructor <;> linarith [le_abs_self x, neg_abs_le x]
  have hlo := (le_div_iff₀ hn0).mp hcenter.1
  have hhi := (div_le_iff₀ hn0).mp hcenter.2
  have hmul := mul_le_mul_of_nonneg_left hK hn0.le
  have hna := mul_nonneg (sub_nonneg.mpr hn1) (abs_nonneg a)
  have hkR : -((n + 1 : ℕ) : ℝ) * K ≤ (k : ℝ) ∧ (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * K := by
    constructor <;> nlinarith [le_abs_self a, neg_abs_le a]
  have hk : k ∈ Finset.Icc (-(((n + 1) * K : ℕ) : ℤ)) (((n + 1) * K : ℕ) : ℤ) := by
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast hkR.1
    · exact_mod_cast hkR.2
  apply hn
  apply mem_iUnion.mpr
  refine ⟨k, mem_iUnion.mpr ⟨hk, ?_⟩⟩
  simpa only [Metric.mem_ball, Real.dist_eq] using hd

/-- Almost every real crossing is eventually at least n⁻³ from every point of one translated lattice. -/
theorem ae_crossing_clearance_offset (a : ℝ) :
    ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      (n : ℝ)⁻¹ ^ 3 ≤ |x - ((k : ℝ) + a) / n| := by
  filter_upwards [ae_crossing_clearance_offset_succ a] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  refine eventually_atTop.mpr ⟨N + 1, fun n hn k => ?_⟩
  have h := hN (n - 1) (by omega) k
  have he : n - 1 + 1 = n := by omega
  simpa only [he, one_div, inv_pow] using h

/-- A finite collection of translated lattices has eventual cubic clearance at almost every crossing. -/
theorem ae_crossing_clearance (F : Finset ℝ) :
    ∀ᵐ x ∂volume, ∀ᶠ n : ℕ in atTop, ∀ a ∈ F, ∀ k : ℤ,
      (n : ℝ)⁻¹ ^ 3 ≤ |x - ((k : ℝ) + a) / n| := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ae_of_all _ fun _ => Eventually.of_forall fun _ _ ha => by simp at ha
  | @insert a F ha ih =>
    filter_upwards [ae_crossing_clearance_offset a, ih] with x hx hF
    filter_upwards [hx, hF] with n hn hFn b hb k
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hn k
    · exact hFn b hb k

#print axioms ae_crossing_clearance


/-- The fixed crossing is eventually separated from every scaled pole of the design. -/
def GoodCrossing (D : ClassDRationalDesign) (x₀ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ j : Fin D.poleCount, ∀ k : ℤ,
    (n : ℝ)⁻¹ ^ 3 ≤ |x₀ - ((k : ℝ) - ((D.pole j).offset : ℝ)) / n|

/-- The contour predicate's clearance clause holds at almost every real crossing. -/
theorem ae_goodCrossing (D : ClassDRationalDesign) : ∀ᵐ x₀ ∂volume, GoodCrossing D x₀ := by
  classical
  let F : Finset ℝ := Finset.univ.image fun j : Fin D.poleCount => -((D.pole j).offset : ℝ)
  filter_upwards [ae_crossing_clearance F] with x₀ hx
  exact hx.mono fun n hn j k => by
    have ha : -((D.pole j).offset : ℝ) ∈ F := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    simpa only [sub_eq_add_neg] using hn _ ha k

/-- Almost every crossing supports the required carrier bound in every finite cone. -/
theorem ae_periodicWeight_cone_bound (D : ClassDRationalDesign) :
    ∀ᵐ x₀ ∂volume, ∀ B : ℝ, 0 ≤ B → ∃ C > (0 : ℝ), ∃ K : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, |z.re - x₀| ≤ B * |z.im| →
        ‖(n : ℂ) * (2 * Real.pi * Complex.I)⁻¹ * D.periodicSource ((n : ℂ) * z)‖ ≤
          C * (n : ℝ) ^ K * Real.exp (-(2 * Real.pi * n * |z.im|)) := by
  filter_upwards [ae_goodCrossing D] with x₀ hx B hB
  exact periodicWeight_cone_bound D hB hx

#print axioms ae_goodCrossing
#print axioms ae_periodicWeight_cone_bound

end CatalanCore.Uniform.Decay.Machine.Lowner
