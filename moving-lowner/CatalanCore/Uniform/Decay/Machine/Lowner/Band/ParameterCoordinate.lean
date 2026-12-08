module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.AxisTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealParameter
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteRadical
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology CoverAux LownerSheet

noncomputable def bandLeftCoordinate (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (b-a) : ℂ)*z*Complex.sqrt (3-2*z)

noncomputable def bandRightCoordinate (a b : ℝ) (z : ℂ) : ℂ :=
  I*((Real.sqrt (b-a) : ℂ)*(1-z)*Complex.sqrt (1+2*z))

theorem sqrt_linear_analytic {a b x : ℂ} (hx : a+b*x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun z => Complex.sqrt (a+b*z)) x := by
  have hf : AnalyticAt ℂ (fun z : ℂ => a+b*z) x :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  simpa only [Complex.sqrt] using hf.cpow analyticAt_const hx

theorem bandLeftCoordinate_analytic (a b : ℝ) : AnalyticAt ℂ (bandLeftCoordinate a b) 0 := by
  have hs : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (3-2*z)) 0 := by
    simpa only [neg_mul,sub_eq_add_neg] using
      (sqrt_linear_analytic (a := 3) (b := -2) (x := 0) (by norm_num [Complex.mem_slitPlane_iff]))
  exact (analyticAt_const.mul analyticAt_id).mul hs

theorem bandRightCoordinate_analytic (a b : ℝ) : AnalyticAt ℂ (bandRightCoordinate a b) 1 := by
  have hs : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt (1+2*z)) 1 :=
    sqrt_linear_analytic (by norm_num [Complex.mem_slitPlane_iff])
  exact analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).mul hs)

@[simp] theorem bandLeftCoordinate_zero (a b : ℝ) : bandLeftCoordinate a b 0 = 0 := by simp [bandLeftCoordinate]
@[simp] theorem bandRightCoordinate_one (a b : ℝ) : bandRightCoordinate a b 1 = 0 := by simp [bandRightCoordinate]

theorem bandLeftCoordinate_square (a b : ℝ) (hab : a < b) (z : ℂ) :
    realParameter a b z = (a : ℂ)+(bandLeftCoordinate a b z)^2 :=
  realParameter_left_square a b hab z

theorem bandRightCoordinate_square (a b : ℝ) (hab : a < b) (z : ℂ) :
    realParameter a b z = (b : ℂ)+(bandRightCoordinate a b z)^2 := by
  rw [realParameter_right_square a b hab z]
  simp only [bandRightCoordinate,mul_pow,I_sq]
  ring

theorem bandLeftCoordinate_real (a b t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    bandLeftCoordinate a b (t : ℂ) = ((Real.sqrt (b-a)*t*Real.sqrt (3-2*t) : ℝ) : ℂ) := by
  have ha : (3 : ℂ)-2*(t : ℂ) = ((3-2*t : ℝ) : ℂ) := by push_cast; ring
  rw [bandLeftCoordinate,ha,Integrals.sqrt_real_nonneg _ (by linarith [ht.2])]
  push_cast
  rfl

theorem bandRightCoordinate_real (a b t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    bandRightCoordinate a b (t : ℂ) = ((Real.sqrt (b-a)*(1-t)*Real.sqrt (1+2*t) : ℝ) : ℂ)*I := by
  have ha : (1 : ℂ)+2*(t : ℂ) = ((1+2*t : ℝ) : ℂ) := by push_cast; ring
  rw [bandRightCoordinate,ha,Integrals.sqrt_real_nonneg _ (by linarith [ht.1])]
  push_cast
  ring

theorem bandLeftCoordinate_axis (a b t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    bandLeftCoordinate a b (t : ℂ) ∈ closure quarter ∧
      ((bandLeftCoordinate a b (t : ℂ))^2).im = 0 := by
  rw [bandLeftCoordinate_real a b t ht]
  constructor
  · apply mem_closure_quarter_of_nonneg
    · simp only [Complex.ofReal_re]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht.1) (Real.sqrt_nonneg _)
    · simp
  · simp only [← Complex.ofReal_pow,Complex.ofReal_im]

theorem bandRightCoordinate_axis (a b t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    bandRightCoordinate a b (t : ℂ) ∈ closure quarter ∧
      ((bandRightCoordinate a b (t : ℂ))^2).im = 0 := by
  rw [bandRightCoordinate_real a b t ht]
  constructor
  · apply mem_closure_quarter_of_nonneg
    · simp
    · simp only [Complex.mul_I_im,Complex.ofReal_re]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ht.2)) (Real.sqrt_nonneg _)
  · simp only [mul_pow,I_sq,← Complex.ofReal_pow,← Complex.ofReal_neg,Complex.ofReal_im,mul_neg_one]

#print axioms bandLeftCoordinate_axis
#print axioms bandRightCoordinate_axis

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
