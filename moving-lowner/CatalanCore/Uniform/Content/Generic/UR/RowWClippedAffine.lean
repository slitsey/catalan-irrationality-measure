module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The trapezoid and crossing triangles for a line's nonnegative part. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Set MeasureTheory

theorem rowW_integral_affine_real (A B l r : ℝ) (h : l ≤ r) :
    (∫ x in l..r, A*x+B) = (r-l)*((A*l+B)+(A*r+B))/2 := by
  let F (x : ℝ) := A*x^2/2+B*x
  have hF (x : ℝ) : HasDerivAt F (A*x+B) x := by
    have hd := ((((hasDerivAt_id x).pow 2).const_mul A).div_const 2).add
      ((hasDerivAt_id x).const_mul B)
    convert hd using 1
    · funext y
      rfl
    · simp
      ring
  have hcont : Continuous (fun x : ℝ => A*x+B) :=
    (continuous_const.mul continuous_id).add continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
    (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => hF x)
    (hcont.intervalIntegrable l r)]
  dsimp [F]
  ring

theorem rowW_affine_between (A B l r : ℝ) (h : l < r) {x : ℝ} (hx : x ∈ Icc l r) :
    min (A*l+B) (A*r+B) ≤ A*x+B ∧ A*x+B ≤ max (A*l+B) (A*r+B) := by
  rcases le_total 0 A with hA | hA
  · have h₁ := add_le_add (mul_le_mul_of_nonneg_left hx.1 hA) (le_refl B)
    have h₂ := add_le_add (mul_le_mul_of_nonneg_left hx.2 hA) (le_refl B)
    exact ⟨(min_le_left ..).trans h₁,h₂.trans (le_max_right ..)⟩
  · have h₁ := add_le_add (mul_le_mul_of_nonpos_left hx.1 hA) (le_refl B)
    have h₂ := add_le_add (mul_le_mul_of_nonpos_left hx.2 hA) (le_refl B)
    exact ⟨(min_le_right ..).trans h₂,h₁.trans (le_max_left ..)⟩

theorem rowW_integral_clipped_affine (A B l r : ℝ) (h : l < r) :
    let a := A*l+B
    let b := A*r+B
    (∫ x in l..r, max 0 (A*x+B)) =
      if 0 ≤ a ∧ 0 ≤ b then (r-l)*(a+b)/2
      else if 0 < a then (r-l)*a^2/(2*(a-b))
      else if 0 < b then (r-l)*b^2/(2*(b-a))
      else 0 := by
  let a := A*l+B
  let b := A*r+B
  change _ = if 0 ≤ a ∧ 0 ≤ b then _ else if 0 < a then _ else if 0 < b then _ else _
  have hpos {u v : ℝ} (huv : u < v) (hu : 0 ≤ A*u+B) (hv : 0 ≤ A*v+B) :
      (∫ x in u..v, max 0 (A*x+B)) = (v-u)*((A*u+B)+(A*v+B))/2 := by
    rw [← rowW_integral_affine_real A B u v huv.le]
    apply intervalIntegral.integral_congr_Ioo_of_le huv.le
    intro x hx
    exact max_eq_right ((le_min hu hv).trans (rowW_affine_between A B u v huv
      (Ioo_subset_Icc_self hx)).1)
  have hneg {u v : ℝ} (huv : u < v) (hu : A*u+B ≤ 0) (hv : A*v+B ≤ 0) :
      (∫ x in u..v, max 0 (A*x+B)) = 0 := by
    calc
      _ = ∫ x in u..v, (0 : ℝ) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr_Ioo_of_le huv.le
    intro x hx
    exact max_eq_left ((rowW_affine_between A B u v huv
      (Ioo_subset_Icc_self hx)).2.trans (max_le hu hv))
  have hc : Continuous (fun x : ℝ => max 0 (A*x+B)) :=
    continuous_const.max ((continuous_const.mul continuous_id).add continuous_const)
  by_cases hp : 0 ≤ a ∧ 0 ≤ b
  · rw [if_pos hp]
    exact hpos h hp.1 hp.2
  rw [if_neg hp]
  by_cases ha : 0 < a
  · have hb : b < 0 := lt_of_not_ge fun hb => hp ⟨ha.le,hb⟩
    have hd : 0 < a-b := sub_pos.mpr (hb.trans ha)
    let z := l+(r-l)*a/(a-b)
    have hl : l < z := by
      dsimp only [z]
      exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr h) ha) hd)
    have hr : z < r := by
      dsimp only [z]
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ hd]
      exact mul_lt_mul_of_pos_left (by linarith only [hb]) (sub_pos.mpr h)
    have hz : A*z+B = 0 := by
      have hab : A*(r-l) = b-a := by dsimp [a,b]; ring
      have hE : A*z+B = a+(A*(r-l))*a/(a-b) := by dsimp [z,a]; ring
      rw [hE,hab]
      field_simp
      ring
    rw [if_pos ha, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable l z) (hc.intervalIntegrable z r),
      hpos hl ha.le hz.ge,hneg hr hz.le hb.le,hz]
    change (z-l)*(a+0)/2+0 = (r-l)*a^2/(2*(a-b))
    dsimp only [z]
    field_simp [hd.ne'] <;> ring
  have ha' : a ≤ 0 := le_of_not_gt ha
  rw [if_neg ha]
  by_cases hb : 0 < b
  · have ha'' : a < 0 := lt_of_not_ge fun hh => hp ⟨hh,hb.le⟩
    have hd : 0 < b-a := sub_pos.mpr (ha''.trans hb)
    let z := r-(r-l)*b/(b-a)
    have hr : z < r := sub_lt_self _ (div_pos (mul_pos (sub_pos.mpr h) hb) hd)
    have hl : l < z := by
      dsimp only [z]
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hd]
      exact mul_lt_mul_of_pos_left (by linarith only [ha'']) (sub_pos.mpr h)
    have hz : A*z+B = 0 := by
      have hab : A*(r-l) = b-a := by dsimp [a,b]; ring
      have hE : A*z+B = b-(A*(r-l))*b/(b-a) := by dsimp [z,b]; ring
      rw [hE,hab]
      field_simp
      ring
    rw [if_pos hb, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable l z) (hc.intervalIntegrable z r),
      hneg hl ha' hz.le,hpos hr hz.ge hb.le,hz]
    change 0+(r-z)*(0+b)/2 = (r-l)*b^2/(2*(b-a))
    dsimp only [z]
    field_simp [hd.ne'] <;> ring
  rw [if_neg hb]
  exact hneg h ha' (le_of_not_gt hb)

end CatalanCore.Uniform.Content.Generic.UR
