module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealMeasure

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

noncomputable def realParameter (a b : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ)+((b-a : ℝ) : ℂ)*(3*z^2-2*z^3)

 theorem realParameter_hasDerivAt (a b : ℝ) (z : ℂ) :
    HasDerivAt (realParameter a b) (((b-a : ℝ) : ℂ)*(6*z-6*z^2)) z := by
  have hh := (((((hasDerivAt_id z).pow 2).const_mul 3).sub
    (((hasDerivAt_id z).pow 3).const_mul 2)).const_mul (((b-a : ℝ) : ℂ))).const_add (a : ℂ)
  convert! hh using 1 <;> dsimp [realParameter] <;> ring

 theorem realParameter_ofReal (a b t : ℝ) :
    realParameter a b (t : ℂ) = ((a+(b-a)*(3*t^2-2*t^3) : ℝ) : ℂ) := by
  dsimp [realParameter]
  push_cast <;> ring

 theorem cubicClock_strictMono : StrictMonoOn (fun t : ℝ => 3*t^2-2*t^3) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have hs1 : 0 < 1-s := by linarith [ht.2]
  have ht0 : 0 < t := lt_of_le_of_lt hs.1 hst
  have hB : 0 < 3*(s+t)-2*(s^2+s*t+t^2) := by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),
      mul_nonneg ht.1 (sub_nonneg.mpr ht.2),mul_nonneg hs.1 (sub_nonneg.mpr ht.2),mul_pos ht0 hs1]
  have he : (3*t^2-2*t^3)-(3*s^2-2*s^3) =
      (t-s)*(3*(s+t)-2*(s^2+s*t+t^2)) := by ring
  exact sub_pos.mp (he ▸ mul_pos (sub_pos.mpr hst) hB)

noncomputable def realSmoothLeg (a b : ℝ) (hab : a < b) : AnalyticLeg where
  γ := realParameter a b
  W := univ
  isOpen_W := isOpen_univ
  Icc_subset := by simp
  differentiableOn := fun z _ => (realParameter_hasDerivAt a b z).differentiableAt.differentiableWithinAt
  deriv_ne_zero := by
    intro t ht
    rw [(realParameter_hasDerivAt a b (t : ℂ)).deriv]
    have hpos : 0 < (b-a)*(6*t-6*t^2) :=
      mul_pos (sub_pos.mpr hab) (by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)])
    exact_mod_cast ne_of_gt hpos
  injOn := by
    intro s hs t ht he
    change realParameter a b (s : ℂ) = realParameter a b (t : ℂ) at he
    rw [realParameter_ofReal,realParameter_ofReal,ofReal_inj] at he
    have hspan := sub_pos.mpr hab
    apply cubicClock_strictMono.injOn hs ht
    nlinarith

@[simp] theorem realSmoothLeg_start (a b : ℝ) (hab : a < b) : (realSmoothLeg a b hab).γ 0 = (a : ℂ) := by
  simp [realSmoothLeg,realParameter]
@[simp] theorem realSmoothLeg_finish (a b : ℝ) (hab : a < b) : (realSmoothLeg a b hab).γ 1 = (b : ℂ) := by
  simp [realSmoothLeg,realParameter]
  push_cast
  ring

 theorem realParameter_im (a b : ℝ) (z : ℂ) :
    (realParameter a b z).im = (b-a)*z.im*(6*z.re*(1-z.re)+2*z.im^2) := by
  simp [realParameter,pow_two,pow_succ,Complex.mul_re,Complex.mul_im]
  ring

 theorem realParameter_upper (a b : ℝ) (hab : a < b) {z : ℂ}
    (hr : z.re ∈ Ioo (0 : ℝ) 1) (hi : 0 < z.im) : 0 < (realParameter a b z).im := by
  rw [realParameter_im]
  exact mul_pos (mul_pos (sub_pos.mpr hab) hi)
    (by nlinarith [mul_pos hr.1 (sub_pos.mpr hr.2),sq_nonneg z.im])

 theorem realParameter_lower (a b : ℝ) (hab : a < b) {z : ℂ}
    (hr : z.re ∈ Ioo (0 : ℝ) 1) (hi : z.im < 0) : (realParameter a b z).im < 0 := by
  rw [realParameter_im]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hab) hi)
    (by nlinarith [mul_pos hr.1 (sub_pos.mpr hr.2),sq_nonneg z.im])

 theorem realSmoothLeg_deriv_real (a b : ℝ) (hab : a < b) (t : ℝ) :
    deriv (realSmoothLeg a b hab).γ (t : ℂ) = (((b-a)*(6*t-6*t^2) : ℝ) : ℂ) := by
  rw [show (realSmoothLeg a b hab).γ = realParameter a b from rfl,
    (realParameter_hasDerivAt a b (t : ℂ)).deriv]
  push_cast
  rfl

 theorem realSmoothLeg_deriv_pos (a b : ℝ) (hab : a < b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (deriv (realSmoothLeg a b hab).γ (t : ℂ)).re := by
  rw [realSmoothLeg_deriv_real,ofReal_re]
  exact mul_pos (sub_pos.mpr hab) (by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)])

 theorem realParameter_left_square (a b : ℝ) (hab : a < b) (z : ℂ) :
    realParameter a b z = (a : ℂ) +
      (((Real.sqrt (b-a) : ℝ) : ℂ)*z*Complex.sqrt (3-2*z))^2 := by
  rw [mul_pow,mul_pow,sqrt_square,←ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr hab.le)]
  dsimp [realParameter]
  ring

 theorem realParameter_right_square (a b : ℝ) (hab : a < b) (z : ℂ) :
    realParameter a b z = (b : ℂ) -
      (((Real.sqrt (b-a) : ℝ) : ℂ)*(1-z)*Complex.sqrt (1+2*z))^2 := by
  rw [mul_pow,mul_pow,sqrt_square,←ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr hab.le)]
  dsimp [realParameter]
  push_cast
  ring

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realSmoothLeg
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realParameter_upper
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.realParameter_left_square
