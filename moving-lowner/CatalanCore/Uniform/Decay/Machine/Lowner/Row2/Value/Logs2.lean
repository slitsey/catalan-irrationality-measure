module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Logs1
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value

theorem log_c32 : ((-2332599:ℝ)/6250000) ≤ Real.log ((13770332659:ℝ)/20000000000) ∧ Real.log ((13770332659:ℝ)/20000000000) ≤ ((-37321577:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((3770332659:ℝ)/23770332659)) (by norm_num) 9
  have he : (1+((3770332659:ℝ)/23770332659))/(1-((3770332659:ℝ)/23770332659)) = ((13770332659:ℝ)/10000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((13770332659:ℝ)/20000000000) = ((13770332659:ℝ)/10000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((13770332659:ℝ)/20000000000) = Real.log ((13770332659:ℝ)/10000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c33 : ((-2332599:ℝ)/6250000) ≤ Real.log ((8606457913:ℝ)/12500000000) ∧ Real.log ((8606457913:ℝ)/12500000000) ≤ ((-37321577:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((2356457913:ℝ)/14856457913)) (by norm_num) 9
  have he : (1+((2356457913:ℝ)/14856457913))/(1-((2356457913:ℝ)/14856457913)) = ((8606457913:ℝ)/6250000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((8606457913:ℝ)/12500000000) = ((8606457913:ℝ)/6250000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((8606457913:ℝ)/12500000000) = Real.log ((8606457913:ℝ)/6250000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c34 : ((-27952513:ℝ)/50000000) ≤ Real.log ((57175184123:ℝ)/100000000000) ∧ Real.log ((57175184123:ℝ)/100000000000) ≤ ((-55905019:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((7175184123:ℝ)/107175184123)) (by norm_num) 9
  have he : (1+((7175184123:ℝ)/107175184123))/(1-((7175184123:ℝ)/107175184123)) = ((57175184123:ℝ)/50000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((57175184123:ℝ)/100000000000) = ((57175184123:ℝ)/50000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((57175184123:ℝ)/100000000000) = Real.log ((57175184123:ℝ)/50000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c35 : ((-27952513:ℝ)/50000000) ≤ Real.log ((57175184129:ℝ)/100000000000) ∧ Real.log ((57175184129:ℝ)/100000000000) ≤ ((-55905019:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((7175184129:ℝ)/107175184129)) (by norm_num) 9
  have he : (1+((7175184129:ℝ)/107175184129))/(1-((7175184129:ℝ)/107175184129)) = ((57175184129:ℝ)/50000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((57175184129:ℝ)/100000000000) = ((57175184129:ℝ)/50000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((57175184129:ℝ)/100000000000) = Real.log ((57175184129:ℝ)/50000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c36 : ((-36867497:ℝ)/20000000) ≤ Real.log ((15828234999:ℝ)/100000000000) ∧ Real.log ((15828234999:ℝ)/100000000000) ≤ ((-92168739:ℝ)/50000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((3328234999:ℝ)/28328234999)) (by norm_num) 9
  have he : (1+((3328234999:ℝ)/28328234999))/(1-((3328234999:ℝ)/28328234999)) = ((15828234999:ℝ)/12500000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((15828234999:ℝ)/100000000000) = ((15828234999:ℝ)/12500000000) / (2:ℝ)^3 := by norm_num
  have heL : Real.log ((15828234999:ℝ)/100000000000) = Real.log ((15828234999:ℝ)/12500000000) - 3*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c37 : ((-36867497:ℝ)/20000000) ≤ Real.log ((15828235003:ℝ)/100000000000) ∧ Real.log ((15828235003:ℝ)/100000000000) ≤ ((-92168739:ℝ)/50000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((3328235003:ℝ)/28328235003)) (by norm_num) 9
  have he : (1+((3328235003:ℝ)/28328235003))/(1-((3328235003:ℝ)/28328235003)) = ((15828235003:ℝ)/12500000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((15828235003:ℝ)/100000000000) = ((15828235003:ℝ)/12500000000) / (2:ℝ)^3 := by norm_num
  have heL : Real.log ((15828235003:ℝ)/100000000000) = Real.log ((15828235003:ℝ)/12500000000) - 3*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c38 : ((-113925773:ℝ)/100000000) ≤ Real.log ((4000706423:ℝ)/12500000000) ∧ Real.log ((4000706423:ℝ)/12500000000) ≤ ((-56962883:ℝ)/50000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((875706423:ℝ)/7125706423)) (by norm_num) 9
  have he : (1+((875706423:ℝ)/7125706423))/(1-((875706423:ℝ)/7125706423)) = ((4000706423:ℝ)/3125000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((4000706423:ℝ)/12500000000) = ((4000706423:ℝ)/3125000000) / (2:ℝ)^2 := by norm_num
  have heL : Real.log ((4000706423:ℝ)/12500000000) = Real.log ((4000706423:ℝ)/3125000000) - 2*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c39 : ((-113925773:ℝ)/100000000) ≤ Real.log ((8001412847:ℝ)/25000000000) ∧ Real.log ((8001412847:ℝ)/25000000000) ≤ ((-56962883:ℝ)/50000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((1751412847:ℝ)/14251412847)) (by norm_num) 9
  have he : (1+((1751412847:ℝ)/14251412847))/(1-((1751412847:ℝ)/14251412847)) = ((8001412847:ℝ)/6250000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((8001412847:ℝ)/25000000000) = ((8001412847:ℝ)/6250000000) / (2:ℝ)^2 := by norm_num
  have heL : Real.log ((8001412847:ℝ)/25000000000) = Real.log ((8001412847:ℝ)/6250000000) - 2*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
