module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Logs0
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value

theorem log_c16 : ((31648527:ℝ)/50000000) ≤ Real.log ((47079911283:ℝ)/25000000000) ∧ Real.log ((47079911283:ℝ)/25000000000) ≤ ((63297061:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((22079911283:ℝ)/72079911283)) (by norm_num) 9
  have he : (1+((22079911283:ℝ)/72079911283))/(1-((22079911283:ℝ)/72079911283)) = ((47079911283:ℝ)/25000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  constructor <;> linarith [hh.1,hh.2]
theorem log_c17 : ((31648527:ℝ)/50000000) ≤ Real.log ((94159822573:ℝ)/50000000000) ∧ Real.log ((94159822573:ℝ)/50000000000) ≤ ((63297061:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((44159822573:ℝ)/144159822573)) (by norm_num) 9
  have he : (1+((44159822573:ℝ)/144159822573))/(1-((44159822573:ℝ)/144159822573)) = ((94159822573:ℝ)/50000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  constructor <;> linarith [hh.1,hh.2]
theorem log_c18 : ((83294309:ℝ)/100000000) ≤ Real.log ((115003910567:ℝ)/50000000000) ∧ Real.log ((115003910567:ℝ)/50000000000) ≤ ((20823579:ℝ)/25000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((15003910567:ℝ)/215003910567)) (by norm_num) 9
  have he : (1+((15003910567:ℝ)/215003910567))/(1-((15003910567:ℝ)/215003910567)) = ((115003910567:ℝ)/100000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((115003910567:ℝ)/50000000000) = ((115003910567:ℝ)/100000000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((115003910567:ℝ)/50000000000) = Real.log ((115003910567:ℝ)/100000000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c19 : ((83294309:ℝ)/100000000) ≤ Real.log ((230007821151:ℝ)/100000000000) ∧ Real.log ((230007821151:ℝ)/100000000000) ≤ ((20823579:ℝ)/25000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((30007821151:ℝ)/430007821151)) (by norm_num) 9
  have he : (1+((30007821151:ℝ)/430007821151))/(1-((30007821151:ℝ)/430007821151)) = ((230007821151:ℝ)/200000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((230007821151:ℝ)/100000000000) = ((230007821151:ℝ)/200000000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((230007821151:ℝ)/100000000000) = Real.log ((230007821151:ℝ)/200000000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c20 : ((-6353013:ℝ)/20000000) ≤ Real.log ((72785704867:ℝ)/100000000000) ∧ Real.log ((72785704867:ℝ)/100000000000) ≤ ((-15882529:ℝ)/50000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((22785704867:ℝ)/122785704867)) (by norm_num) 9
  have he : (1+((22785704867:ℝ)/122785704867))/(1-((22785704867:ℝ)/122785704867)) = ((72785704867:ℝ)/50000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((72785704867:ℝ)/100000000000) = ((72785704867:ℝ)/50000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((72785704867:ℝ)/100000000000) = Real.log ((72785704867:ℝ)/50000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c21 : ((-6353013:ℝ)/20000000) ≤ Real.log ((18196426219:ℝ)/25000000000) ∧ Real.log ((18196426219:ℝ)/25000000000) ≤ ((-15882529:ℝ)/50000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((5696426219:ℝ)/30696426219)) (by norm_num) 9
  have he : (1+((5696426219:ℝ)/30696426219))/(1-((5696426219:ℝ)/30696426219)) = ((18196426219:ℝ)/12500000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((18196426219:ℝ)/25000000000) = ((18196426219:ℝ)/12500000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((18196426219:ℝ)/25000000000) = Real.log ((18196426219:ℝ)/12500000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c22 : ((-5814783:ℝ)/12500000) ≤ Real.log ((31401020873:ℝ)/50000000000) ∧ Real.log ((31401020873:ℝ)/50000000000) ≤ ((-46518257:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((6401020873:ℝ)/56401020873)) (by norm_num) 9
  have he : (1+((6401020873:ℝ)/56401020873))/(1-((6401020873:ℝ)/56401020873)) = ((31401020873:ℝ)/25000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((31401020873:ℝ)/50000000000) = ((31401020873:ℝ)/25000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((31401020873:ℝ)/50000000000) = Real.log ((31401020873:ℝ)/25000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c23 : ((-5814783:ℝ)/12500000) ≤ Real.log ((7850255219:ℝ)/12500000000) ∧ Real.log ((7850255219:ℝ)/12500000000) ≤ ((-46518257:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((1600255219:ℝ)/14100255219)) (by norm_num) 9
  have he : (1+((1600255219:ℝ)/14100255219))/(1-((1600255219:ℝ)/14100255219)) = ((7850255219:ℝ)/6250000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((7850255219:ℝ)/12500000000) = ((7850255219:ℝ)/6250000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((7850255219:ℝ)/12500000000) = Real.log ((7850255219:ℝ)/6250000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c24 : ((-197171653:ℝ)/100000000) ≤ Real.log ((13921768467:ℝ)/100000000000) ∧ Real.log ((13921768467:ℝ)/100000000000) ≤ ((-98585823:ℝ)/50000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((1421768467:ℝ)/26421768467)) (by norm_num) 9
  have he : (1+((1421768467:ℝ)/26421768467))/(1-((1421768467:ℝ)/26421768467)) = ((13921768467:ℝ)/12500000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((13921768467:ℝ)/100000000000) = ((13921768467:ℝ)/12500000000) / (2:ℝ)^3 := by norm_num
  have heL : Real.log ((13921768467:ℝ)/100000000000) = Real.log ((13921768467:ℝ)/12500000000) - 3*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c25 : ((-197171653:ℝ)/100000000) ≤ Real.log ((13921768471:ℝ)/100000000000) ∧ Real.log ((13921768471:ℝ)/100000000000) ≤ ((-98585823:ℝ)/50000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((1421768471:ℝ)/26421768471)) (by norm_num) 9
  have he : (1+((1421768471:ℝ)/26421768471))/(1-((1421768471:ℝ)/26421768471)) = ((13921768471:ℝ)/12500000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((13921768471:ℝ)/100000000000) = ((13921768471:ℝ)/12500000000) / (2:ℝ)^3 := by norm_num
  have heL : Real.log ((13921768471:ℝ)/100000000000) = Real.log ((13921768471:ℝ)/12500000000) - 3*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c26 : ((-27599919:ℝ)/100000000) ≤ Real.log ((18970339323:ℝ)/25000000000) ∧ Real.log ((18970339323:ℝ)/25000000000) ≤ ((-3449989:ℝ)/12500000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((6470339323:ℝ)/31470339323)) (by norm_num) 9
  have he : (1+((6470339323:ℝ)/31470339323))/(1-((6470339323:ℝ)/31470339323)) = ((18970339323:ℝ)/12500000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((18970339323:ℝ)/25000000000) = ((18970339323:ℝ)/12500000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((18970339323:ℝ)/25000000000) = Real.log ((18970339323:ℝ)/12500000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c27 : ((-27599919:ℝ)/100000000) ≤ Real.log ((37940678651:ℝ)/50000000000) ∧ Real.log ((37940678651:ℝ)/50000000000) ≤ ((-3449989:ℝ)/12500000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((12940678651:ℝ)/62940678651)) (by norm_num) 9
  have he : (1+((12940678651:ℝ)/62940678651))/(1-((12940678651:ℝ)/62940678651)) = ((37940678651:ℝ)/25000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((37940678651:ℝ)/50000000000) = ((37940678651:ℝ)/25000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((37940678651:ℝ)/50000000000) = Real.log ((37940678651:ℝ)/25000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c28 : ((-19886867:ℝ)/50000000) ≤ Real.log ((33591924669:ℝ)/50000000000) ∧ Real.log ((33591924669:ℝ)/50000000000) ≤ ((-39773727:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((8591924669:ℝ)/58591924669)) (by norm_num) 9
  have he : (1+((8591924669:ℝ)/58591924669))/(1-((8591924669:ℝ)/58591924669)) = ((33591924669:ℝ)/25000000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((33591924669:ℝ)/50000000000) = ((33591924669:ℝ)/25000000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((33591924669:ℝ)/50000000000) = Real.log ((33591924669:ℝ)/25000000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c29 : ((-19886867:ℝ)/50000000) ≤ Real.log ((524873823:ℝ)/781250000) ∧ Real.log ((524873823:ℝ)/781250000) ≤ ((-39773727:ℝ)/100000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((134248823:ℝ)/915498823)) (by norm_num) 9
  have he : (1+((134248823:ℝ)/915498823))/(1-((134248823:ℝ)/915498823)) = ((524873823:ℝ)/390625000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((524873823:ℝ)/781250000) = ((524873823:ℝ)/390625000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((524873823:ℝ)/781250000) = Real.log ((524873823:ℝ)/390625000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c30 : ((-210424379:ℝ)/100000000) ≤ Real.log ((12193785471:ℝ)/100000000000) ∧ Real.log ((12193785471:ℝ)/100000000000) ≤ ((-52606093:ℝ)/25000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((5943785471:ℝ)/18443785471)) (by norm_num) 9
  have he : (1+((5943785471:ℝ)/18443785471))/(1-((5943785471:ℝ)/18443785471)) = ((12193785471:ℝ)/6250000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((12193785471:ℝ)/100000000000) = ((12193785471:ℝ)/6250000000) / (2:ℝ)^4 := by norm_num
  have heL : Real.log ((12193785471:ℝ)/100000000000) = Real.log ((12193785471:ℝ)/6250000000) - 4*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]
theorem log_c31 : ((-210424379:ℝ)/100000000) ≤ Real.log ((6096892737:ℝ)/50000000000) ∧ Real.log ((6096892737:ℝ)/50000000000) ≤ ((-52606093:ℝ)/25000000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((2971892737:ℝ)/9221892737)) (by norm_num) 9
  have he : (1+((2971892737:ℝ)/9221892737))/(1-((2971892737:ℝ)/9221892737)) = ((6096892737:ℝ)/3125000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((6096892737:ℝ)/50000000000) = ((6096892737:ℝ)/3125000000) / (2:ℝ)^4 := by norm_num
  have heL : Real.log ((6096892737:ℝ)/50000000000) = Real.log ((6096892737:ℝ)/3125000000) - 4*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,Energy.log_two_bounds.1,Energy.log_two_bounds.2]

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
