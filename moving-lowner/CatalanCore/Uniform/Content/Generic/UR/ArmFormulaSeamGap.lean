module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

theorem armFormula_rank_not_dvd (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {offset n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hbad : p ∉ armFormulaBad D M offset n) :
    ¬ p ∣ n := by
  intro h
  apply hbad
  rw [armFormulaBad, if_neg hn.ne']
  exact mem_union_left _ (hp.mem_primeFactors h hn.ne')

/-- An excluded seam dividend is the positive integer `q.den * p`. -/
theorem armFormula_seam_num_gap (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {offset n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hbad : p ∉ armFormulaBad D M offset n) {q : ℚ} (hq : q ∈ armModeSeams D M) :
    (offset : ℤ) < |(q.den : ℤ) * (p : ℤ) - q.num * (n : ℤ)| := by
  by_contra! h
  let z : ℤ := (q.den : ℤ) * p - q.num * n
  have hz : -(offset : ℤ) ≤ z ∧ z ≤ (offset : ℤ) := abs_le.mp h
  let k := (z + offset).toNat
  have hk_eq : (k : ℤ) = z + offset := Int.toNat_of_nonneg (by omega)
  have hk : k ∈ range (2 * offset + 1) := by
    apply mem_range.mpr
    omega
  have hEq : q.num * (n : ℤ) + (k : ℤ) - (offset : ℤ) = ((q.den * p : ℕ) : ℤ) := by
    rw [hk_eq, Nat.cast_mul]
    simp only [z]
    ring
  have hdp : q.den * p ≠ 0 := Nat.mul_ne_zero q.den_ne_zero hp.ne_zero
  apply hbad
  rw [armFormulaBad, if_neg hn.ne']
  apply mem_union_right
  refine mem_biUnion.mpr ⟨q, hq, mem_biUnion.mpr ⟨k, hk, ?_⟩⟩
  rw [hEq, Int.natAbs_natCast]
  exact hp.mem_primeFactors (dvd_mul_left p q.den) hdp

/-- At an admitted prime the real distance from an emitted seam, in rank units,
exceeds the fixed seam radius divided by the denominator of that seam. -/
theorem armFormula_seam_gap (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {offset n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hbad : p ∉ armFormulaBad D M offset n) {q : ℚ} (hq : q ∈ armModeSeams D M) :
    (offset : ℝ) / q.den < |(p : ℝ) - (q : ℝ) * (n : ℝ)| := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hq' : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    have hr : (q.num : ℝ) / (q.den : ℝ) = (q : ℝ) := by
      exact_mod_cast Rat.num_div_den q
    exact (div_eq_iff hd.ne').mp hr |>.symm
  have h : (offset : ℝ) < |(q.den : ℝ) * (p : ℝ) - (q.num : ℝ) * (n : ℝ)| := by
    exact_mod_cast armFormula_seam_num_gap D M hn hp hbad hq
  apply (div_lt_iff₀ hd).mpr
  rw [← abs_of_pos hd, ← abs_mul]
  have he : ((p : ℝ) - (q : ℝ) * (n : ℝ)) * (q.den : ℝ) =
      (q.den : ℝ) * (p : ℝ) - (q.num : ℝ) * (n : ℝ) := by
    rw [sub_mul, mul_comm (p : ℝ) (q.den : ℝ), mul_right_comm (q : ℝ), hq']
  rwa [he]

#print axioms armFormula_rank_not_dvd
#print axioms armFormula_seam_gap

end CatalanCore.Uniform.Content.Generic.UR
