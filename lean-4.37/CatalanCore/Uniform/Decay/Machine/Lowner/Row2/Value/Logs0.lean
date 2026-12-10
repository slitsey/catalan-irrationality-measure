module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Helpers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value

theorem log_c0 : ((126979:ℝ)/400000) ≤ Real.log ((34340429559:ℝ)/25000000000) ∧ Real.log ((34340429559:ℝ)/25000000000) ≤ ((31744757:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((9340429559:ℝ)/59340429559)) (by norm_num) 9
  have he : (1+((9340429559:ℝ)/59340429559))/(1-((9340429559:ℝ)/59340429559)) = ((34340429559:ℝ)/25000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  constructor <;> linarith [hh.1,hh.2]
theorem log_c1 : ((126979:ℝ)/400000) ≤ Real.log ((68680859121:ℝ)/50000000000) ∧ Real.log ((68680859121:ℝ)/50000000000) ≤ ((31744757:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((18680859121:ℝ)/118680859121)) (by norm_num) 9
  have he : (1+((18680859121:ℝ)/118680859121))/(1-((18680859121:ℝ)/118680859121)) = ((68680859121:ℝ)/50000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  constructor <;> linarith [hh.1,hh.2]
theorem log_c2 : ((84696923:ℝ)/100000000) ≤ Real.log ((9330266933:ℝ)/4000000000) ∧ Real.log ((9330266933:ℝ)/4000000000) ≤ ((8469693:ℝ)/10000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((1330266933:ℝ)/17330266933)) (by norm_num) 9
  have he : (1+((1330266933:ℝ)/17330266933))/(1-((1330266933:ℝ)/17330266933)) = ((9330266933:ℝ)/8000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((9330266933:ℝ)/4000000000) = ((9330266933:ℝ)/8000000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((9330266933:ℝ)/4000000000) = Real.log ((9330266933:ℝ)/8000000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c3 : ((84696923:ℝ)/100000000) ≤ Real.log ((233256673331:ℝ)/100000000000) ∧ Real.log ((233256673331:ℝ)/100000000000) ≤ ((8469693:ℝ)/10000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((33256673331:ℝ)/433256673331)) (by norm_num) 9
  have he : (1+((33256673331:ℝ)/433256673331))/(1-((33256673331:ℝ)/433256673331)) = ((233256673331:ℝ)/200000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((233256673331:ℝ)/100000000000) = ((233256673331:ℝ)/200000000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((233256673331:ℝ)/100000000000) = Real.log ((233256673331:ℝ)/200000000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c4 : ((2431403:ℝ)/1250000) ≤ Real.log ((699448819239:ℝ)/100000000000) ∧ Real.log ((699448819239:ℝ)/100000000000) ≤ ((194512247:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((299448819239:ℝ)/1099448819239)) (by norm_num) 9
  have he : (1+((299448819239:ℝ)/1099448819239))/(1-((299448819239:ℝ)/1099448819239)) = ((699448819239:ℝ)/400000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((699448819239:ℝ)/100000000000) = ((699448819239:ℝ)/400000000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((699448819239:ℝ)/100000000000) = Real.log ((699448819239:ℝ)/400000000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c5 : ((2431403:ℝ)/1250000) ≤ Real.log ((349724409623:ℝ)/50000000000) ∧ Real.log ((349724409623:ℝ)/50000000000) ≤ ((194512247:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((149724409623:ℝ)/549724409623)) (by norm_num) 9
  have he : (1+((149724409623:ℝ)/549724409623))/(1-((149724409623:ℝ)/549724409623)) = ((349724409623:ℝ)/200000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((349724409623:ℝ)/50000000000) = ((349724409623:ℝ)/200000000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((349724409623:ℝ)/50000000000) = Real.log ((349724409623:ℝ)/200000000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c6 : ((103882483:ℝ)/50000000) ≤ Real.log ((399283903237:ℝ)/50000000000) ∧ Real.log ((399283903237:ℝ)/50000000000) ≤ ((207764973:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((199283903237:ℝ)/599283903237)) (by norm_num) 9
  have he : (1+((199283903237:ℝ)/599283903237))/(1-((199283903237:ℝ)/599283903237)) = ((399283903237:ℝ)/200000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((399283903237:ℝ)/50000000000) = ((399283903237:ℝ)/200000000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((399283903237:ℝ)/50000000000) = Real.log ((399283903237:ℝ)/200000000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c7 : ((103882483:ℝ)/50000000) ≤ Real.log ((399283903241:ℝ)/50000000000) ∧ Real.log ((399283903241:ℝ)/50000000000) ≤ ((207764973:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((199283903241:ℝ)/599283903241)) (by norm_num) 9
  have he : (1+((199283903241:ℝ)/599283903241))/(1-((199283903241:ℝ)/599283903241)) = ((399283903241:ℝ)/200000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((399283903241:ℝ)/50000000000) = ((399283903241:ℝ)/200000000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((399283903241:ℝ)/50000000000) = Real.log ((399283903241:ℝ)/200000000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c8 : ((-31549841:ℝ)/50000000) ≤ Real.log ((53206118601:ℝ)/100000000000) ∧ Real.log ((53206118601:ℝ)/100000000000) ≤ ((-2523987:ℝ)/4000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((3206118601:ℝ)/103206118601)) (by norm_num) 9
  have he : (1+((3206118601:ℝ)/103206118601))/(1-((3206118601:ℝ)/103206118601)) = ((53206118601:ℝ)/50000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((53206118601:ℝ)/100000000000) = ((53206118601:ℝ)/50000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((53206118601:ℝ)/100000000000) = Real.log ((53206118601:ℝ)/50000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c9 : ((-31549841:ℝ)/50000000) ≤ Real.log ((53206118613:ℝ)/100000000000) ∧ Real.log ((53206118613:ℝ)/100000000000) ≤ ((-2523987:ℝ)/4000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((3206118613:ℝ)/103206118613)) (by norm_num) 9
  have he : (1+((3206118613:ℝ)/103206118613))/(1-((3206118613:ℝ)/103206118613)) = ((53206118613:ℝ)/50000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((53206118613:ℝ)/100000000000) = ((53206118613:ℝ)/50000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((53206118613:ℝ)/100000000000) = Real.log ((53206118613:ℝ)/50000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c10 : ((5240097:ℝ)/4000000) ≤ Real.log ((37062637233:ℝ)/10000000000) ∧ Real.log ((37062637233:ℝ)/10000000000) ≤ ((2046913:ℝ)/1562500) := by
  have h := Real.sum_range_sub_log_div_le (x := ((17062637233:ℝ)/57062637233)) (by norm_num) 9
  have he : (1+((17062637233:ℝ)/57062637233))/(1-((17062637233:ℝ)/57062637233)) = ((37062637233:ℝ)/20000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((37062637233:ℝ)/10000000000) = ((37062637233:ℝ)/20000000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((37062637233:ℝ)/10000000000) = Real.log ((37062637233:ℝ)/20000000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c11 : ((5240097:ℝ)/4000000) ≤ Real.log ((370626372361:ℝ)/100000000000) ∧ Real.log ((370626372361:ℝ)/100000000000) ≤ ((2046913:ℝ)/1562500) := by
  have h := Real.sum_range_sub_log_div_le (x := ((170626372361:ℝ)/570626372361)) (by norm_num) 9
  have he : (1+((170626372361:ℝ)/570626372361))/(1-((170626372361:ℝ)/570626372361)) = ((370626372361:ℝ)/200000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((370626372361:ℝ)/100000000000) = ((370626372361:ℝ)/200000000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((370626372361:ℝ)/100000000000) = Real.log ((370626372361:ℝ)/200000000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c12 : ((148420297:ℝ)/100000000) ≤ Real.log ((55143101207:ℝ)/12500000000) ∧ Real.log ((55143101207:ℝ)/12500000000) ≤ ((9276269:ℝ)/6250000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((5143101207:ℝ)/105143101207)) (by norm_num) 9
  have he : (1+((5143101207:ℝ)/105143101207))/(1-((5143101207:ℝ)/105143101207)) = ((55143101207:ℝ)/50000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((55143101207:ℝ)/12500000000) = ((55143101207:ℝ)/50000000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((55143101207:ℝ)/12500000000) = Real.log ((55143101207:ℝ)/50000000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c13 : ((148420297:ℝ)/100000000) ≤ Real.log ((110286202423:ℝ)/25000000000) ∧ Real.log ((110286202423:ℝ)/25000000000) ≤ ((9276269:ℝ)/6250000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((10286202423:ℝ)/210286202423)) (by norm_num) 9
  have he : (1+((10286202423:ℝ)/210286202423))/(1-((10286202423:ℝ)/210286202423)) = ((110286202423:ℝ)/100000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((110286202423:ℝ)/25000000000) = ((110286202423:ℝ)/100000000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((110286202423:ℝ)/25000000000) = Real.log ((110286202423:ℝ)/100000000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c14 : ((-58025927:ℝ)/50000000) ≤ Real.log ((31332367763:ℝ)/100000000000) ∧ Real.log ((31332367763:ℝ)/100000000000) ≤ ((-116051847:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((6332367763:ℝ)/56332367763)) (by norm_num) 9
  have he : (1+((6332367763:ℝ)/56332367763))/(1-((6332367763:ℝ)/56332367763)) = ((31332367763:ℝ)/25000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((31332367763:ℝ)/100000000000) = ((31332367763:ℝ)/25000000000) / (2:ℝ)^2 := by norm_num
  have heL : Real.log ((31332367763:ℝ)/100000000000) = Real.log ((31332367763:ℝ)/25000000000) - 2*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c15 : ((-58025927:ℝ)/50000000) ≤ Real.log ((31332367771:ℝ)/100000000000) ∧ Real.log ((31332367771:ℝ)/100000000000) ≤ ((-116051847:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((6332367771:ℝ)/56332367771)) (by norm_num) 9
  have he : (1+((6332367771:ℝ)/56332367771))/(1-((6332367771:ℝ)/56332367771)) = ((31332367771:ℝ)/25000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((31332367771:ℝ)/100000000000) = ((31332367771:ℝ)/25000000000) / (2:ℝ)^2 := by norm_num
  have heL : Real.log ((31332367771:ℝ)/100000000000) = Real.log ((31332367771:ℝ)/25000000000) - 2*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
