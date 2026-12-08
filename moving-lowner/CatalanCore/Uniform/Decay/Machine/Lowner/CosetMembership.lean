module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EP
public import Mathlib.Data.List.MinMax
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner

/-- The finite enumeration in Coset.sites contains every integer-grid point
which belongs to one of its support intervals. -/
theorem coset_mem_sites (cs : Coset) (pt : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hstep : 0 < cs.step) (j : ℤ)
    (hsupport : ∃ iv ∈ cs.support, iv.1.val pt ≤ (((cs.offset + (cs.step : ℚ) * j) / n : ℚ) : ℝ) ∧
      (((cs.offset + (cs.step : ℚ) * j) / n : ℚ) : ℝ) ≤ iv.2.val pt) :
    (cs.offset + (cs.step : ℚ) * j) / n ∈ cs.sites pt n := by
  classical
  let y : ℚ := (cs.offset + (cs.step : ℚ) * j) / n
  let R : ℝ := (cs.support.map fun iv => max |iv.1.val pt| |iv.2.val pt|).foldr max 0
  let M : ℤ := ⌈(R + |(cs.offset : ℝ)|) * n⌉
  have hR : |(y : ℝ)| ≤ R := by
    obtain ⟨iv, hiv, hlo, hhi⟩ := hsupport
    have hy : |(y : ℝ)| ≤ max |iv.1.val pt| |iv.2.val pt| := by
      apply abs_le.mpr
      constructor
      · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo)
      · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))
    exact hy.trans (List.le_max_of_le' 0 (List.mem_map.mpr ⟨iv, hiv, rfl⟩) le_rfl)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd1 : (1 : ℝ) ≤ cs.step := by exact_mod_cast hstep
  have hmul : (cs.step : ℝ) * (j : ℝ) = (n : ℝ) * (y : ℝ) - (cs.offset : ℝ) := by
    dsimp [y]
    push_cast
    field_simp
    ring
  have hjR : |(j : ℝ)| ≤ (R + |(cs.offset : ℝ)|) * n := by
    calc
      _ ≤ (cs.step : ℝ) * |(j : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hd1
      _ = |(cs.step : ℝ) * (j : ℝ)| := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ cs.step)]
      _ = |(n : ℝ) * (y : ℝ) - (cs.offset : ℝ)| := by rw [hmul]
      _ ≤ |(n : ℝ) * (y : ℝ)| + |(cs.offset : ℝ)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((n : ℝ) * (y : ℝ)) (-(cs.offset : ℝ))
      _ = (n : ℝ) * |(y : ℝ)| + |(cs.offset : ℝ)| := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ n by positivity),
        mul_nonneg (sub_nonneg.mpr hnR) (abs_nonneg (cs.offset : ℝ))]
  have hjM : |j| ≤ M := by
    have hh : ((|j| : ℤ) : ℝ) ≤ (M : ℝ) := by
      simpa only [Int.cast_abs] using hjR.trans (Int.le_ceil ((R + |(cs.offset : ℝ)|) * n))
    exact Int.cast_le.mp hh
  rw [Coset.sites, if_neg (Nat.ne_of_gt hn)]
  change y ∈ ((Finset.Icc (-M) M).image fun l : ℤ => (cs.offset + (cs.step : ℚ) * l) / n).filter _
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr (abs_le.mp hjM), rfl⟩, hsupport⟩

end CatalanCore.Uniform.Decay.Machine.Lowner


