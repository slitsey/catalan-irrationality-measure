module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Geometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealLog

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex

private theorem rotated_log_lower {u : ℂ} (hu : u.im < 0) :
    Complex.log (I * u) = (Real.pi : ℂ) / 2 * I + Complex.log u := by
  have hu0 : u ≠ 0 := by intro he; simpa [he] using hu
  rw [Complex.log_mul I_ne_zero hu0, Complex.log_I]
  have harg := Complex.neg_pi_lt_arg u
  have harg0 := Complex.arg_neg_iff.mpr hu
  simp only [arg_I, mem_Ioc]
  constructor <;> linarith [Real.pi_pos]

private theorem real_log_difference_pos {d : ℝ} (hd : 0 < d) :
    Complex.log (d : ℂ) - Complex.log (I * (d : ℂ)) = -(Real.pi : ℂ) / 2 * I := by
  rw [Complex.log_mul_ofReal d hd I I_ne_zero, ← Complex.ofReal_log hd.le, Complex.log_I]
  ring

private theorem real_log_difference_neg {d : ℝ} (hd : d < 0) :
    Complex.log (d : ℂ) - Complex.log (I * (d : ℂ)) = 3 * (Real.pi : ℂ) / 2 * I := by
  have hm : 0 < -d := neg_pos.mpr hd
  have he : (-1 : ℂ) * ((-d : ℝ) : ℂ) = (d : ℂ) := by push_cast; ring
  have hi : (-I : ℂ) * ((-d : ℝ) : ℂ) = I * (d : ℂ) := by push_cast; ring
  have hld : Complex.log (d : ℂ) = (Real.log (-d) : ℂ) + (Real.pi : ℂ) * I := by
    rw [← he, Complex.log_mul_ofReal (-d) hm (-1) (by norm_num), Complex.log_neg_one]
  have hli : Complex.log (I * (d : ℂ)) = (Real.log (-d) : ℂ) - (Real.pi : ℂ) / 2 * I := by
    rw [← hi, Complex.log_mul_ofReal (-d) hm (-I) (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I]
    ring
  rw [hld, hli]
  ring

private theorem cutRoot_log_form {d ell c : ℂ} (hd : d ≠ 0)
    (he : ell = Complex.log (I * d) - Complex.log c) :
    Complex.sqrt d * Complex.exp (-ell / 2) =
      Complex.exp ((Complex.log d - Complex.log (I * d) + Complex.log c) / 2) := by
  rw [sqrt_eq_exp hd, ← Complex.exp_add, he]
  congr 1
  ring

/-- To the right of the crossing the formula selects the raw lower-tip radical. -/
theorem q_real_right (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : J < x) : q L J (x : ℂ) = Complex.sqrt ((x : ℂ) - L.γ 0) := by
  have hi : 0 < (L.γ 0).im := by simpa using hup 0 ⟨le_rfl, zero_lt_one⟩
  have hu : ((x : ℂ) - L.γ 0).im < 0 := by simpa using neg_neg_of_pos hi
  have hu0 : (x : ℂ) - L.γ 0 ≠ 0 := by intro he; simpa [he] using hu
  have hd : (x : ℂ) - (J : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx.ne'
  have he := arcLog_real L hJ hup hx.ne'
  have hc : -I * (L.γ 0 - (x : ℂ)) = I * ((x : ℂ) - L.γ 0) := by ring
  have hj : -I * ((J : ℂ) - (x : ℂ)) = I * ((x : ℂ) - (J : ℂ)) := by ring
  unfold q cutRoot
  rw [cutRoot_log_form hd (by simpa only [hj] using he), hc,
    show (x : ℂ) - (J : ℂ) = ((x-J : ℝ) : ℂ) by push_cast; rfl,
    real_log_difference_pos (sub_pos.mpr hx), rotated_log_lower hu,
    sqrt_eq_exp hu0]
  congr 1
  ring

/-- To the left the same explicit formula selects its negative, hence the deck sheet. -/
theorem q_real_left (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {x : ℝ} (hx : x < J) : q L J (x : ℂ) = -Complex.sqrt ((x : ℂ) - L.γ 0) := by
  have hi : 0 < (L.γ 0).im := by simpa using hup 0 ⟨le_rfl, zero_lt_one⟩
  have hu : ((x : ℂ) - L.γ 0).im < 0 := by simpa using neg_neg_of_pos hi
  have hu0 : (x : ℂ) - L.γ 0 ≠ 0 := by intro he; simpa [he] using hu
  have hd : (x : ℂ) - (J : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx.ne
  have he := arcLog_real L hJ hup hx.ne
  have hc : -I * (L.γ 0 - (x : ℂ)) = I * ((x : ℂ) - L.γ 0) := by ring
  have hj : -I * ((J : ℂ) - (x : ℂ)) = I * ((x : ℂ) - (J : ℂ)) := by ring
  unfold q cutRoot
  rw [cutRoot_log_form hd (by simpa only [hj] using he), hc,
    show (x : ℂ) - (J : ℂ) = ((x-J : ℝ) : ℂ) by push_cast; rfl,
    real_log_difference_neg (sub_neg.mpr hx), rotated_log_lower hu,
    sqrt_eq_exp hu0]
  have hp : (3 * (Real.pi : ℂ) / 2 * I + ((Real.pi : ℂ) / 2 * I + Complex.log ((x : ℂ) - L.γ 0))) / 2 =
      (Real.pi : ℂ) * I + Complex.log ((x : ℂ) - L.γ 0) / 2 := by ring
  rw [hp, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.q_real_right
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.q_real_left
