module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowBand
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Parity
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- The left-band nominal factor retains exactly the parity character in the model. -/
theorem nominal_row_band_left {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (o : Offset P) {x : ℝ} (hx : x ∈ C.interval 1) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x)) *
      rowProduct (Beta.nominal P j) x = sign P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ := by
  have hx1 : x < -1 := hx.2
  have hx0 : x ≠ 0 := ne_of_lt (lt_trans hx1 (by norm_num))
  have hxne1 : x ≠ 1 := ne_of_lt (lt_trans hx1 (by norm_num))
  have hphase := (C.real_signs hP).1 x (Or.inl hx)
  have hs := g_im_sums C 1 x hx 0
  have ha := angle_negative_ray hx1
  have him : (C.g 0 x).im + (C.g 2 x).im = Real.pi := by
    simp [sums,Ends.sheet,Equiv.swap_apply_def,ha,coefficient] at hs
    linarith
  let u : ℂ := (-1 : ℂ)^(P.n0*j) * (-1 : ℂ)^((Beta.nominal P j).g+(Beta.nominal P j).C)
  have hu : ‖u‖ = 1 := by simp [u,norm_mul,norm_zpow]
  have hp := rowProduct_left (Beta.nominal P j) hx1
  have hz : Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 2 x)) * rowProduct (Beta.nominal P j) x =
      ((Real.exp ((P.n0*j : ℝ)*((C.g 0 x).re-(C.g 2 x).re))*‖rowProduct (Beta.nominal P j) x‖ : ℝ) : ℂ) * u := by
    rw [exp_conjugate_sub,him]
    have he : Complex.exp ((-((P.n0*j : ℝ)*Real.pi) : ℝ)*Complex.I) = (-1 : ℂ)^(P.n0*j) := by
      simpa only [Nat.cast_mul] using exp_neg_nat_pi (P.n0*j)
    rw [he]
    calc
      _ = ((Real.exp ((P.n0*j : ℝ)*((C.g 0 x).re-(C.g 2 x).re)) : ℂ) * (-1 : ℂ)^(P.n0*j)) *
          ((-1 : ℂ)^((Beta.nominal P j).g+(Beta.nominal P j).C) * (‖rowProduct (Beta.nominal P j) x‖ : ℂ)) := by conv_lhs => rw [hp]
      _ = _ := by dsimp [u]; push_cast; ring
  have hh := positive_polar_unique _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) u _ hu hz (by
    rw [normalized_row_norm hP C j hx0 hxne1,hphase,mul_zero,Real.exp_zero])
  rw [hh]
  have hn : ((Beta.nominal P j).n : ℤ) = ((P.n0*j : ℕ) : ℤ) := by simp [Beta.nominal,Parameters.n]
  rw [← nominal_sign P j o,hn,add_assoc,zpow_add₀ (by norm_num),zpow_natCast]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams



