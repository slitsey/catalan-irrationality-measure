module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityWF

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

noncomputable def Affine.magnitude (a : Affine) (R : ℝ) (env : List ℤ) : ℝ :=
  |(a.intercept.eval env : ℝ)| + |(a.slope.eval env : ℝ)| * R

theorem Affine.magnitude_nonneg (a : Affine) (R : ℝ) (env : List ℤ) (hR : 0 ≤ R) :
    0 ≤ a.magnitude R env :=
  add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hR)

theorem Affine.abs_cont_le (a : Affine) (R : ℝ) (env : List ℤ) (x : ℝ)
    (hcoord : |x| ≤ R ∧ |x⁻¹| ≤ R) : |a.cont env x| ≤ a.magnitude R env := by
  have hb : ∀ y : ℝ, |y| ≤ R →
      |(a.intercept.eval env : ℝ) + (a.slope.eval env : ℝ) * y| ≤ a.magnitude R env := by
    intro y hy
    calc
      _ ≤ |(a.intercept.eval env : ℝ)| + |(a.slope.eval env : ℝ) * y| := abs_add_le _ _
      _ ≤ a.magnitude R env := by
        rw [abs_mul]
        change |(a.intercept.eval env : ℝ)| + |(a.slope.eval env : ℝ)| * |y| ≤
          |(a.intercept.eval env : ℝ)| + |(a.slope.eval env : ℝ)| * R
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  cases hc : a.coord
  · simpa only [Affine.cont, hc] using hb x hcoord.1
  · simpa only [Affine.cont, hc] using hb x⁻¹ hcoord.2

theorem abs_floor_le (v : ℝ) : |((⌊v⌋ : ℤ) : ℝ)| ≤ |v| + 1 := by
  have hlo := Int.floor_le v
  have hhi := Int.lt_floor_add_one v
  have hvlo := neg_abs_le v
  have hvhi := le_abs_self v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A syntax-derived bound for every integer expression on bounded coordinates. -/
noncomputable def IExpr.valueBound (R : ℝ) (env : List ℤ) : IExpr → ℝ
  | .coefficient c => |(c.eval env : ℝ)|
  | .floor a => a.magnitude R env + 1
  | .add a b => a.valueBound R env + b.valueBound R env
  | .neg a => a.valueBound R env
  | .mul a b => a.valueBound R env * b.valueBound R env
  | .mod a m => a.valueBound R env + m

theorem IExpr.valueBound_nonneg (a : IExpr) (R : ℝ) (env : List ℤ) (hR : 0 ≤ R) :
    0 ≤ a.valueBound R env := by
  induction a with
  | coefficient c => exact abs_nonneg _
  | floor a => exact add_nonneg (a.magnitude_nonneg R env hR) zero_le_one
  | add a b iha ihb => exact add_nonneg iha ihb
  | neg a ih => exact ih
  | mul a b iha ihb => exact mul_nonneg iha ihb
  | mod a m ih => exact add_nonneg ih (Nat.cast_nonneg m)

theorem IExpr.abs_cont_le (a : IExpr) (R : ℝ) (env : List ℤ) (x : ℝ)
    (hR : 0 ≤ R) (hcoord : |x| ≤ R ∧ |x⁻¹| ≤ R) :
    |(a.cont env x : ℝ)| ≤ a.valueBound R env := by
  induction a with
  | coefficient c => exact le_rfl
  | floor a =>
      change |((⌊a.cont env x⌋ : ℤ) : ℝ)| ≤ a.magnitude R env + 1
      exact (abs_floor_le (a.cont env x)).trans
        (add_le_add (a.abs_cont_le R env x hcoord) (le_refl (1 : ℝ)))
  | add a b iha ihb =>
      simp only [IExpr.cont, Int.cast_add]
      exact (abs_add_le _ _).trans (add_le_add iha ihb)
  | neg a ih => simpa only [IExpr.cont, Int.cast_neg, abs_neg, IExpr.valueBound] using ih
  | mul a b iha ihb =>
      simpa only [IExpr.cont, Int.cast_mul, abs_mul, IExpr.valueBound] using
        mul_le_mul iha ihb (abs_nonneg _) (a.valueBound_nonneg R env hR)
  | mod a m ih =>
      by_cases hm : m = 0
      · subst m
        simpa only [IExpr.cont, Int.natCast_zero, Int.emod_zero, IExpr.valueBound,
          Nat.cast_zero, add_zero] using ih
      · have hmZ : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
        have hz0 : (0 : ℤ) ≤ a.cont env x % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
        have hzl : a.cont env x % (m : ℤ) < m := Int.emod_lt_of_pos _ hmZ
        have hzR : (0 : ℝ) ≤ ((a.cont env x % (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz0
        have hzle : ((a.cont env x % (m : ℤ) : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzl.le
        simp only [IExpr.cont, IExpr.valueBound]
        rw [abs_of_nonneg hzR]
        exact hzle.trans (le_add_of_nonneg_left (a.valueBound_nonneg R env hR))

theorem compact_coordinate_bounds (b X x : ℝ) (hb : 0 < b) (hbx : b ≤ x) (hxX : x ≤ X) :
    |x| ≤ max |X| b⁻¹ ∧ |x⁻¹| ≤ max |X| b⁻¹ := by
  have hx : 0 < x := hb.trans_le hbx
  constructor
  · rw [abs_of_pos hx]
    exact (hxX.trans (le_abs_self X)).trans (le_max_left _ _)
  · rw [abs_of_pos (inv_pos.mpr hx)]
    exact (inv_anti₀ hb hbx).trans (le_max_right _ _)

/-- All compact integer-index bounds follow from the full syntax, with no endpoint restrictions. -/
theorem IExpr.exists_compact_bound (a : IExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ K : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X → |(a.cont env x : ℝ)| ≤ (K : ℝ) := by
  let R : ℝ := max |X| b⁻¹
  have hR : 0 ≤ R := (abs_nonneg X).trans (le_max_left _ _)
  obtain ⟨K, hK⟩ := exists_nat_gt (a.valueBound R env)
  refine ⟨K, fun x hbx hxX => ?_⟩
  exact (a.abs_cont_le R env x hR (compact_coordinate_bounds b X x hb hbx hxX)).trans hK.le

#print axioms IExpr.exists_compact_bound

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
