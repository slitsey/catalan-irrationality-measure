module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The vanishing linear factor in the derivative gives a quadratic integral error. -/
theorem norm_integral_le_quadratic (f : ℝ → E) (M a b : ℝ)
    (hbound : ∀ t ∈ uIcc a b, ‖f t‖ ≤ M*|t-a|) :
    ‖∫ t in a..b, f t‖ ≤ M/2*(b-a)^2 := by
  have hi : IntervalIntegrable (fun t : ℝ => M*|t-a|) volume a b :=
    (continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable _ _
  calc
    _ = ‖∫ t in uIoc a b, f t‖ := intervalIntegral.norm_integral_eq_norm_integral_uIoc _
    _ ≤ ∫ t in uIoc a b, M*|t-a| := by
      apply MeasureTheory.norm_integral_le_of_norm_le hi.def'
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      exact hbound t (uIoc_subset_uIcc ht)
    _ = _ := by
      rw [MeasureTheory.integral_const_mul]
      have hh := integral_pow_abs_sub_uIoc (n:=1) (a:=a) (b:=b)
      simp only [pow_one,Nat.reduceAdd,Nat.cast_ofNat] at hh
      rw [hh,sq_abs]
      ring

/-- FTC with endpoint continuity, used on any subinterval of the same global interval. -/
theorem integral_eq_sub_on_Icc {F D : ℝ → E}
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) (hD : ContinuousOn D (Icc (0:ℝ) 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (D t) t)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ t in a..b, D t) = F b-F a := by
  have hsub {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      Icc x y ⊆ Icc (0:ℝ) 1 := fun t ht => ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
  have hone {x y : ℝ} (hxy : x ≤ y) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      (∫ t in x..y, D t) = F y-F x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hF.mono (hsub hx hy))
    · intro t ht
      exact hd t ⟨lt_of_le_of_lt hx.1 ht.1,lt_of_lt_of_le ht.2 hy.2⟩
    · exact (hD.mono (hsub hx hy)).intervalIntegrable_of_Icc hxy
  by_cases hab : a ≤ b
  · exact hone hab ha hb
  · rw [intervalIntegral.integral_symm,hone (le_of_not_ge hab) hb ha]
    abel

/-- A global weighted derivative estimate controls the primitive across its anchor. -/
theorem quadratic_primitive_error {F D : ℝ → E}
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) (hD : ContinuousOn D (Icc (0:ℝ) 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (D t) t)
    {M a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, ‖D t‖ ≤ M*|t-a|)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖F s-F a‖ ≤ M/2*(s-a)^2 := by
  rw [← integral_eq_sub_on_Icc hF hD hd ha hs]
  apply norm_integral_le_quadratic
  intro t ht
  apply hbound
  exact uIcc_subset_Icc ha hs ht

/-- The uniform derivative error costs at most one interval length. -/
theorem uniform_primitive_error {F D : ℝ → E}
    (hF : ContinuousOn F (Icc (0:ℝ) 1)) (hD : ContinuousOn D (Icc (0:ℝ) 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (D t) t)
    {M a : ℝ} (hM : 0 ≤ M) (ha : a ∈ Icc (0:ℝ) 1)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, ‖D t‖ ≤ M)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖F s-F a‖ ≤ M := by
  rw [← integral_eq_sub_on_Icc hF hD hd ha hs]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=s) (fun t ht => hbound t (uIcc_subset_Icc ha hs (uIoc_subset_uIcc ht)))
  have hab : |s-a| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,ha.2],by linarith [hs.2,ha.1]⟩
  exact hh.trans (by nlinarith)
#print axioms norm_integral_le_quadratic
#print axioms quadratic_primitive_error
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
