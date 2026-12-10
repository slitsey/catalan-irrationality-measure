module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Cubic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Complex

theorem cubicDerivative_norm_le (w : ℂ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    ‖cubicDerivative w s‖≤4*‖w‖+147/20 := by
  let a : ℂ := -8/5-(11/10:ℂ)*Complex.I
  let b : ℂ := -4*w-9/10
  let c : ℂ := (3/5:ℂ)+(22/5:ℂ)*Complex.I
  let δ : ℂ := ((s-1/2:ℝ):ℂ)
  have ha : ‖a‖≤(27/10:ℝ) := by
    have hh := Complex.norm_le_abs_re_add_abs_im a
    have he : |a.re|+|a.im|=(27/10:ℝ) := by norm_num [a]
    rwa [he] at hh
  have hc : ‖c‖≤(5:ℝ) := by
    have hh := Complex.norm_le_abs_re_add_abs_im c
    have he : |c.re|+|c.im|=(5:ℝ) := by norm_num [c]
    rwa [he] at hh
  have hb : ‖b‖≤4*‖w‖+9/10 := by
    calc
      _ ≤ ‖(-4:ℂ)*w‖+‖(9/10:ℂ)‖ := norm_sub_le _ _
      _ = _ := by norm_num [norm_mul]
  have hd : ‖δ‖≤(1/2:ℝ) := by
    have hh : |s-1/2|≤(1/2:ℝ) := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    change ‖((s-1/2:ℝ):ℂ)‖≤(1/2:ℝ)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hh
  have hdb : ‖2*δ*b‖≤4*‖w‖+9/10 := by
    have hδ : 2*‖δ‖≤1 := by linarith
    calc
      _ = 2*‖δ‖*‖b‖ := by norm_num [norm_mul]
      _ ≤ 1*‖b‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hb
  have hdc : ‖3*δ^2*c‖≤(15/4:ℝ) := by
    have hδ : 3*‖δ‖^2≤(3/4:ℝ) := by nlinarith [norm_nonneg δ]
    calc
      _ = 3*‖δ‖^2*‖c‖ := by norm_num [norm_mul,norm_pow]
      _ ≤ (3/4)*‖c‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
      _ ≤ (3/4)*5 := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = _ := by norm_num
  change ‖a+2*δ*b+3*δ^2*c‖≤_
  calc
    _ ≤ ‖a‖+‖2*δ*b‖+‖3*δ^2*c‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 27/10+(4*‖w‖+9/10)+15/4 := add_le_add (add_le_add ha hdb) hdc
    _ = _ := by ring

theorem cubicDerivative_norm_le_sixteen {w : ℂ} (hw : ‖w‖≤2) {s : ℝ}
    (hs : s∈Icc (0:ℝ) 1) : ‖cubicDerivative w s‖≤16 := by
  have hh := cubicDerivative_norm_le w hs
  linarith

#print axioms cubicDerivative_norm_le_sixteen
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
