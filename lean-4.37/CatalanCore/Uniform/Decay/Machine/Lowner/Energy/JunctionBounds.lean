module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Junction
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.LogBounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open Set
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers

theorem mul_box {x y l u p q : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p)
    (hx : l ≤ x ∧ x ≤ u) (hy : p ≤ y ∧ y ≤ q) : l*p ≤ x*y ∧ x*y ≤ u*q := by
  have hx0 : 0 ≤ x := hl.trans hx.1
  have hy0 : 0 ≤ y := hp.trans hy.1
  constructor
  · exact mul_le_mul hx.1 hy.1 hp hx0
  · exact mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)

theorem coordinate_w_box (ξ η t xl xu el eu rl ru wl wu : ℝ)
    (hx : xl ≤ ξ ∧ ξ ≤ xu) (hy : el ≤ η ∧ η ≤ eu)
    (he : 0 < el) (ht : 0 ≤ t-xu) (hr : 0 ≤ rl) (hu : 0 ≤ ru)
    (hwl0 : 0 ≤ wl) (hwu0 : 0 ≤ wu)
    (hlo : rl^2 ≤ (t-xu)^2+el^2) (hhi : (t-xl)^2+eu^2 ≤ ru^2)
    (hwl : wl*eu ≤ t-xu+rl) (hwu : t-xl+ru ≤ wu*el) :
    wl ≤ Primitive.w ξ η t ∧ Primitive.w ξ η t ≤ wu := by
  have hy0 : 0 < η := he.trans_le hy.1
  have hb1 := mul_box ht ht (show t-xu ≤ t-ξ ∧ t-ξ ≤ t-xl by constructor <;> linarith)
    (show t-xu ≤ t-ξ ∧ t-ξ ≤ t-xl by constructor <;> linarith)
  have hb2 := mul_box he.le he.le hy hy
  have hs : (Primitive.R ξ η t)^2 = (t-ξ)^2+η^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ Primitive.R ξ η t := Real.sqrt_nonneg _
  have hrb : rl ≤ Primitive.R ξ η t ∧ Primitive.R ξ η t ≤ ru := by
    constructor <;> nlinarith [hb1.1,hb1.2,hb2.1,hb2.2]
  unfold Primitive.w
  constructor
  · apply (le_div_iff₀ hy0).mpr
    nlinarith [mul_nonneg hwl0 (sub_nonneg.mpr hy.2)]
  · apply (div_le_iff₀ hy0).mpr
    nlinarith [mul_nonneg hwu0 (sub_nonneg.mpr hy.1)]

theorem ratio_box {a b al au bl bu lo hi : ℝ}
    (ha : al ≤ a ∧ a ≤ au) (hb : bl ≤ b ∧ b ≤ bu)
    (hal : 0 < al) (hbl : 0 < bl) (hsep : au < bl)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo*(au*bu+1) ≤ (bl-au)*bl)
    (hhi : (bu-al)*bu ≤ hi*(al*bl+1)) :
    lo ≤ |(a-b)/(a+1/b)| ∧ |(a-b)/(a+1/b)| ≤ hi := by
  have ha0 : 0 < a := hal.trans_le ha.1
  have hb0 : 0 < b := hbl.trans_le hb.1
  have hab : a < b := ha.2.trans_lt (hsep.trans_le hb.1)
  have he : |(a-b)/(a+1/b)| = (b-a)*b/(a*b+1) := by
    rw [abs_div,abs_of_neg (sub_neg.mpr hab),abs_of_pos (by positivity)]
    field_simp
    <;> ring
  rw [he]
  have hn := mul_box (sub_pos.mpr hsep).le hbl.le
    (show bl-au ≤ b-a ∧ b-a ≤ bu-al by constructor <;> linarith) hb
  have hd := mul_box hal.le hbl.le ha hb
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < a*b+1)).mpr
    nlinarith [hn.1,hd.2,mul_nonneg hlo0 (sub_nonneg.mpr hd.2)]
  · apply (div_le_iff₀ (by positivity : 0 < a*b+1)).mpr
    nlinarith [hn.2,hd.1,mul_nonneg hhi0 (sub_nonneg.mpr hd.1)]

private theorem log_const_0 : ((15871:ℝ)/50000) ≤ Real.log ((1373617:ℝ)/1000000) ∧ Real.log ((1373617:ℝ)/1000000) ≤ ((31747:ℝ)/100000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((373617:ℝ)/2373617)) (by norm_num) 6
  have he : (1+((373617:ℝ)/2373617))/(1-((373617:ℝ)/2373617)) = ((1373617:ℝ)/1000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  constructor <;> linarith [hh.1,hh.2]
private theorem log_const_1 : ((15871:ℝ)/50000) ≤ Real.log ((13736173:ℝ)/10000000) ∧ Real.log ((13736173:ℝ)/10000000) ≤ ((31747:ℝ)/100000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((3736173:ℝ)/23736173)) (by norm_num) 6
  have he : (1+((3736173:ℝ)/23736173))/(1-((3736173:ℝ)/23736173)) = ((13736173:ℝ)/10000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  constructor <;> linarith [hh.1,hh.2]
private theorem log_const_2 : ((19451:ℝ)/10000) ≤ Real.log ((874311:ℝ)/125000) ∧ Real.log ((874311:ℝ)/125000) ≤ ((38903:ℝ)/20000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((374311:ℝ)/1374311)) (by norm_num) 6
  have he : (1+((374311:ℝ)/1374311))/(1-((374311:ℝ)/1374311)) = ((874311:ℝ)/500000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((874311:ℝ)/125000) = ((874311:ℝ)/500000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((874311:ℝ)/125000) = Real.log ((874311:ℝ)/500000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_3 : ((19451:ℝ)/10000) ≤ Real.log ((69944883:ℝ)/10000000) ∧ Real.log ((69944883:ℝ)/10000000) ≤ ((38903:ℝ)/20000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((29944883:ℝ)/109944883)) (by norm_num) 6
  have he : (1+((29944883:ℝ)/109944883))/(1-((29944883:ℝ)/109944883)) = ((69944883:ℝ)/40000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((69944883:ℝ)/10000000) = ((69944883:ℝ)/40000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((69944883:ℝ)/10000000) = Real.log ((69944883:ℝ)/40000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_4 : ((103881:ℝ)/50000) ≤ Real.log ((79856779:ℝ)/10000000) ∧ Real.log ((79856779:ℝ)/10000000) ≤ ((207767:ℝ)/100000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((39856779:ℝ)/119856779)) (by norm_num) 6
  have he : (1+((39856779:ℝ)/119856779))/(1-((39856779:ℝ)/119856779)) = ((79856779:ℝ)/40000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((79856779:ℝ)/10000000) = ((79856779:ℝ)/40000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((79856779:ℝ)/10000000) = Real.log ((79856779:ℝ)/40000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_5 : ((103881:ℝ)/50000) ≤ Real.log ((39928391:ℝ)/5000000) ∧ Real.log ((39928391:ℝ)/5000000) ≤ ((207767:ℝ)/100000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((19928391:ℝ)/59928391)) (by norm_num) 6
  have he : (1+((19928391:ℝ)/59928391))/(1-((19928391:ℝ)/59928391)) = ((39928391:ℝ)/20000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((39928391:ℝ)/5000000) = ((39928391:ℝ)/20000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((39928391:ℝ)/5000000) = Real.log ((39928391:ℝ)/20000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_6 : ((-14851:ℝ)/4000) ≤ Real.log ((24411:ℝ)/1000000) ∧ Real.log ((24411:ℝ)/1000000) ≤ ((-37127:ℝ)/10000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((4393:ℝ)/20018)) (by norm_num) 6
  have he : (1+((4393:ℝ)/20018))/(1-((4393:ℝ)/20018)) = ((24411:ℝ)/15625) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((24411:ℝ)/1000000) = ((24411:ℝ)/15625) / (2:ℝ)^6 := by norm_num
  have heL : Real.log ((24411:ℝ)/1000000) = Real.log ((24411:ℝ)/15625) - 6*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_7 : ((-371273:ℝ)/100000) ≤ Real.log ((122057:ℝ)/5000000) ∧ Real.log ((122057:ℝ)/5000000) ≤ ((-92817:ℝ)/25000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((21966:ℝ)/100091)) (by norm_num) 6
  have he : (1+((21966:ℝ)/100091))/(1-((21966:ℝ)/100091)) = ((122057:ℝ)/78125) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((122057:ℝ)/5000000) = ((122057:ℝ)/78125) / (2:ℝ)^6 := by norm_num
  have heL : Real.log ((122057:ℝ)/5000000) = Real.log ((122057:ℝ)/78125) - 6*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_8 : ((-27597:ℝ)/50000) ≤ Real.log ((5758483:ℝ)/10000000) ∧ Real.log ((5758483:ℝ)/10000000) ≤ ((-55189:ℝ)/100000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((758483:ℝ)/10758483)) (by norm_num) 6
  have he : (1+((758483:ℝ)/10758483))/(1-((758483:ℝ)/10758483)) = ((5758483:ℝ)/5000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((5758483:ℝ)/10000000) = ((5758483:ℝ)/5000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((5758483:ℝ)/10000000) = Real.log ((5758483:ℝ)/5000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_9 : ((-55193:ℝ)/100000) ≤ Real.log ((5758489:ℝ)/10000000) ∧ Real.log ((5758489:ℝ)/10000000) ≤ ((-13797:ℝ)/25000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((758489:ℝ)/10758489)) (by norm_num) 6
  have he : (1+((758489:ℝ)/10758489))/(1-((758489:ℝ)/10758489)) = ((5758489:ℝ)/5000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((5758489:ℝ)/10000000) = ((5758489:ℝ)/5000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((5758489:ℝ)/10000000) = Real.log ((5758489:ℝ)/5000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_10 : ((27049:ℝ)/20000) ≤ Real.log ((38669797:ℝ)/10000000) ∧ Real.log ((38669797:ℝ)/10000000) ≤ ((541:ℝ)/400) := by
  have h := Real.sum_range_sub_log_div_le (x := ((18669797:ℝ)/58669797)) (by norm_num) 6
  have he : (1+((18669797:ℝ)/58669797))/(1-((18669797:ℝ)/58669797)) = ((38669797:ℝ)/20000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((38669797:ℝ)/10000000) = ((38669797:ℝ)/20000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((38669797:ℝ)/10000000) = Real.log ((38669797:ℝ)/20000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_11 : ((27049:ℝ)/20000) ≤ Real.log ((38669813:ℝ)/10000000) ∧ Real.log ((38669813:ℝ)/10000000) ≤ ((541:ℝ)/400) := by
  have h := Real.sum_range_sub_log_div_le (x := ((18669813:ℝ)/58669813)) (by norm_num) 6
  have he : (1+((18669813:ℝ)/58669813))/(1-((18669813:ℝ)/58669813)) = ((38669813:ℝ)/20000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((38669813:ℝ)/10000000) = ((38669813:ℝ)/20000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((38669813:ℝ)/10000000) = Real.log ((38669813:ℝ)/20000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_12 : ((152571:ℝ)/100000) ≤ Real.log ((45985093:ℝ)/10000000) ∧ Real.log ((45985093:ℝ)/10000000) ≤ ((4768:ℝ)/3125) := by
  have h := Real.sum_range_sub_log_div_le (x := ((5985093:ℝ)/85985093)) (by norm_num) 6
  have he : (1+((5985093:ℝ)/85985093))/(1-((5985093:ℝ)/85985093)) = ((45985093:ℝ)/40000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((45985093:ℝ)/10000000) = ((45985093:ℝ)/40000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((45985093:ℝ)/10000000) = Real.log ((45985093:ℝ)/40000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_13 : ((152571:ℝ)/100000) ≤ Real.log ((45985111:ℝ)/10000000) ∧ Real.log ((45985111:ℝ)/10000000) ≤ ((4768:ℝ)/3125) := by
  have h := Real.sum_range_sub_log_div_le (x := ((5985111:ℝ)/85985111)) (by norm_num) 6
  have he : (1+((5985111:ℝ)/85985111))/(1-((5985111:ℝ)/85985111)) = ((45985111:ℝ)/40000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((45985111:ℝ)/10000000) = ((45985111:ℝ)/40000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((45985111:ℝ)/10000000) = Real.log ((45985111:ℝ)/40000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_14 : ((-473413:ℝ)/100000) ≤ Real.log ((87903:ℝ)/10000000) ∧ Real.log ((87903:ℝ)/10000000) ≤ ((-14794:ℝ)/3125) := by
  have h := Real.sum_range_sub_log_div_le (x := ((4889:ℝ)/83014)) (by norm_num) 6
  have he : (1+((4889:ℝ)/83014))/(1-((4889:ℝ)/83014)) = ((87903:ℝ)/78125) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((87903:ℝ)/10000000) = ((87903:ℝ)/78125) / (2:ℝ)^7 := by norm_num
  have heL : Real.log ((87903:ℝ)/10000000) = Real.log ((87903:ℝ)/78125) - 7*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_15 : ((-473409:ℝ)/100000) ≤ Real.log ((87907:ℝ)/10000000) ∧ Real.log ((87907:ℝ)/10000000) ≤ ((-118351:ℝ)/25000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((4891:ℝ)/83016)) (by norm_num) 6
  have he : (1+((4891:ℝ)/83016))/(1-((4891:ℝ)/83016)) = ((87907:ℝ)/78125) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((87907:ℝ)/10000000) = ((87907:ℝ)/78125) / (2:ℝ)^7 := by norm_num
  have heL : Real.log ((87907:ℝ)/10000000) = Real.log ((87907:ℝ)/78125) - 7*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_16 : ((-60189:ℝ)/100000) ≤ Real.log ((5477879:ℝ)/10000000) ∧ Real.log ((5477879:ℝ)/10000000) ≤ ((-7523:ℝ)/12500) := by
  have h := Real.sum_range_sub_log_div_le (x := ((477879:ℝ)/10477879)) (by norm_num) 6
  have he : (1+((477879:ℝ)/10477879))/(1-((477879:ℝ)/10477879)) = ((5477879:ℝ)/5000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((5477879:ℝ)/10000000) = ((5477879:ℝ)/5000000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((5477879:ℝ)/10000000) = Real.log ((5477879:ℝ)/5000000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_17 : ((-60189:ℝ)/100000) ≤ Real.log ((2738943:ℝ)/5000000) ∧ Real.log ((2738943:ℝ)/5000000) ≤ ((-7523:ℝ)/12500) := by
  have h := Real.sum_range_sub_log_div_le (x := ((238943:ℝ)/5238943)) (by norm_num) 6
  have he : (1+((238943:ℝ)/5238943))/(1-((238943:ℝ)/5238943)) = ((2738943:ℝ)/2500000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((2738943:ℝ)/5000000) = ((2738943:ℝ)/2500000) / (2:ℝ)^1 := by norm_num
  have heL : Real.log ((2738943:ℝ)/5000000) = Real.log ((2738943:ℝ)/2500000) - 1*Real.log 2 := by
    rw [heq,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_18 : ((6627:ℝ)/5000) ≤ Real.log ((37637877:ℝ)/10000000) ∧ Real.log ((37637877:ℝ)/10000000) ≤ ((26509:ℝ)/20000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((17637877:ℝ)/57637877)) (by norm_num) 6
  have he : (1+((17637877:ℝ)/57637877))/(1-((17637877:ℝ)/57637877)) = ((37637877:ℝ)/20000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((37637877:ℝ)/10000000) = ((37637877:ℝ)/20000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((37637877:ℝ)/10000000) = Real.log ((37637877:ℝ)/20000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_19 : ((6627:ℝ)/5000) ≤ Real.log ((9409473:ℝ)/2500000) ∧ Real.log ((9409473:ℝ)/2500000) ≤ ((26509:ℝ)/20000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((4409473:ℝ)/14409473)) (by norm_num) 6
  have he : (1+((4409473:ℝ)/14409473))/(1-((4409473:ℝ)/14409473)) = ((9409473:ℝ)/5000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((9409473:ℝ)/2500000) = ((9409473:ℝ)/5000000) * (2:ℝ)^1 := by norm_num
  have heL : Real.log ((9409473:ℝ)/2500000) = Real.log ((9409473:ℝ)/5000000) + 1*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_20 : ((37481:ℝ)/25000) ≤ Real.log ((44783843:ℝ)/10000000) ∧ Real.log ((44783843:ℝ)/10000000) ≤ ((149929:ℝ)/100000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((4783843:ℝ)/84783843)) (by norm_num) 6
  have he : (1+((4783843:ℝ)/84783843))/(1-((4783843:ℝ)/84783843)) = ((44783843:ℝ)/40000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((44783843:ℝ)/10000000) = ((44783843:ℝ)/40000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((44783843:ℝ)/10000000) = Real.log ((44783843:ℝ)/40000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]
private theorem log_const_21 : ((37481:ℝ)/25000) ≤ Real.log ((2239193:ℝ)/500000) ∧ Real.log ((2239193:ℝ)/500000) ≤ ((149929:ℝ)/100000) := by
  have h := Real.sum_range_sub_log_div_le (x := ((239193:ℝ)/4239193)) (by norm_num) 6
  have he : (1+((239193:ℝ)/4239193))/(1-((239193:ℝ)/4239193)) = ((2239193:ℝ)/2000000) := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  have heq : ((2239193:ℝ)/500000) = ((2239193:ℝ)/2000000) * (2:ℝ)^2 := by norm_num
  have heL : Real.log ((2239193:ℝ)/500000) = Real.log ((2239193:ℝ)/2000000) + 2*Real.log 2 := by
    rw [heq,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [heL]
  constructor <;> linarith [hh.1,hh.2,log_two_bounds.1,log_two_bounds.2]


private theorem w_all (v : Values) (hb : Box v) :
    (((1373617:ℝ)/1000000) ≤ Primitive.w v.xi v.eta ((-59:ℝ)/232) ∧ Primitive.w v.xi v.eta ((-59:ℝ)/232) ≤ ((13736173:ℝ)/10000000)) ∧
    (((11662833:ℝ)/5000000) ≤ Primitive.w v.xi v.eta (0:ℝ) ∧ Primitive.w v.xi v.eta (0:ℝ) ≤ ((23325669:ℝ)/10000000)) ∧
    (((874311:ℝ)/125000) ≤ Primitive.w v.xi v.eta (1:ℝ) ∧ Primitive.w v.xi v.eta (1:ℝ) ≤ ((69944883:ℝ)/10000000)) ∧
    (((79856779:ℝ)/10000000) ≤ Primitive.w v.xi v.eta ((307:ℝ)/255) ∧ Primitive.w v.xi v.eta ((307:ℝ)/255) ≤ ((39928391:ℝ)/5000000)) ∧
    (((2647073:ℝ)/2000000) ≤ Primitive.w v.xi v.eta ((-27:ℝ)/100) ∧ Primitive.w v.xi v.eta ((-27:ℝ)/100) ≤ ((1654421:ℝ)/1250000)) ∧
    (((3388259:ℝ)/2500000) ≤ Primitive.w v.xi v.eta ((-13:ℝ)/50) ∧ Primitive.w v.xi v.eta ((-13:ℝ)/50) ≤ ((13553039:ℝ)/10000000)) := by
  rcases hb with ⟨_,_,_,hx,hy⟩
  have hx' : ((-24049915859:ℝ)/62500000000) ≤ v.xi ∧ v.xi ≤ ((-384798653743:ℝ)/1000000000000) := by
    norm_num [xiLo,xiHi] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hy' : ((202115583397:ℝ)/500000000000) ≤ v.eta ∧ v.eta ≤ ((80846233359:ℝ)/200000000000) := by
    norm_num [etaLo,etaHi] at hy
    constructor <;> linarith [hy.1,hy.2]
  have h0 := coordinate_w_box v.xi v.eta ((-59:ℝ)/232) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((4247705673:ℝ)/10000000000) ((1061926419:ℝ)/2500000000) ((1373617:ℝ)/1000000) ((13736173:ℝ)/10000000) hx' hy'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := coordinate_w_box v.xi v.eta (0:ℝ) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((5580975183:ℝ)/10000000000) ((2790487593:ℝ)/5000000000) ((11662833:ℝ)/5000000) ((23325669:ℝ)/10000000) hx' hy'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := coordinate_w_box v.xi v.eta (1:ℝ) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((14425914693:ℝ)/10000000000) ((1803239337:ℝ)/1250000000) ((874311:ℝ)/125000) ((69944883:ℝ)/10000000) hx' hy'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := coordinate_w_box v.xi v.eta ((307:ℝ)/255) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((16393397393:ℝ)/10000000000) ((4098349349:ℝ)/2500000000) ((79856779:ℝ)/10000000) ((39928391:ℝ)/5000000) hx' hy'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := coordinate_w_box v.xi v.eta ((-27:ℝ)/100) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((1050540239:ℝ)/2500000000) ((4202160959:ℝ)/10000000000) ((2647073:ℝ)/2000000) ((1654421:ℝ)/1250000) hx' hy'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := coordinate_w_box v.xi v.eta ((-13:ℝ)/50) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((4230573721:ℝ)/10000000000) ((1057643431:ℝ)/2500000000) ((3388259:ℝ)/2500000) ((13553039:ℝ)/10000000) hx' hy'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem row2U_sign_4 (v : Values) (hb : Box v) : row2U v ((-27:ℝ)/100) < 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := w_all v hb
  have hr0 := ratio_box h4 h0 (by norm_num) (by norm_num) (by norm_num) (lo := ((24411:ℝ)/1000000)) (hi := ((122057:ℝ)/5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 := ratio_box h4 h1 (by norm_num) (by norm_num) (by norm_num) (lo := ((5758483:ℝ)/10000000)) (hi := ((5758489:ℝ)/10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr2 := ratio_box h4 h2 (by norm_num) (by norm_num) (by norm_num) (lo := ((38669797:ℝ)/10000000)) (hi := ((38669813:ℝ)/10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr3 := ratio_box h4 h3 (by norm_num) (by norm_num) (by norm_num) (lo := ((45985093:ℝ)/10000000)) (hi := ((45985111:ℝ)/10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have wlog0 : ((15871:ℝ)/50000) ≤ Real.log (Primitive.w v.xi v.eta ((-59:ℝ)/232)) ∧ Real.log (Primitive.w v.xi v.eta ((-59:ℝ)/232)) ≤ ((31747:ℝ)/100000) := by
    exact ⟨log_const_0.1.trans (Real.log_le_log (by norm_num) h0.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) h0.1) h0.2).trans log_const_1.2⟩
  have wlog2 : ((19451:ℝ)/10000) ≤ Real.log (Primitive.w v.xi v.eta (1:ℝ)) ∧ Real.log (Primitive.w v.xi v.eta (1:ℝ)) ≤ ((38903:ℝ)/20000) := by
    exact ⟨log_const_2.1.trans (Real.log_le_log (by norm_num) h2.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) h2.1) h2.2).trans log_const_3.2⟩
  have wlog3 : ((103881:ℝ)/50000) ≤ Real.log (Primitive.w v.xi v.eta ((307:ℝ)/255)) ∧ Real.log (Primitive.w v.xi v.eta ((307:ℝ)/255)) ≤ ((207767:ℝ)/100000) := by
    exact ⟨log_const_4.1.trans (Real.log_le_log (by norm_num) h3.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) h3.1) h3.2).trans log_const_5.2⟩
  have elog4_0 : ((-14851:ℝ)/4000) ≤ Real.log (|(Primitive.w v.xi v.eta ((-27:ℝ)/100)-Primitive.w v.xi v.eta ((-59:ℝ)/232))/(Primitive.w v.xi v.eta ((-27:ℝ)/100)+1/Primitive.w v.xi v.eta ((-59:ℝ)/232))|) ∧ Real.log (|(Primitive.w v.xi v.eta ((-27:ℝ)/100)-Primitive.w v.xi v.eta ((-59:ℝ)/232))/(Primitive.w v.xi v.eta ((-27:ℝ)/100)+1/Primitive.w v.xi v.eta ((-59:ℝ)/232))|) ≤ ((-92817:ℝ)/25000) := by
    exact ⟨log_const_6.1.trans (Real.log_le_log (by norm_num) hr0.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hr0.1) hr0.2).trans log_const_7.2⟩
  have elog4_1 : ((-27597:ℝ)/50000) ≤ Real.log (|(Primitive.w v.xi v.eta ((-27:ℝ)/100)-Primitive.w v.xi v.eta (0:ℝ))/(Primitive.w v.xi v.eta ((-27:ℝ)/100)+1/Primitive.w v.xi v.eta (0:ℝ))|) ∧ Real.log (|(Primitive.w v.xi v.eta ((-27:ℝ)/100)-Primitive.w v.xi v.eta (0:ℝ))/(Primitive.w v.xi v.eta ((-27:ℝ)/100)+1/Primitive.w v.xi v.eta (0:ℝ))|) ≤ ((-13797:ℝ)/25000) := by
    exact ⟨log_const_8.1.trans (Real.log_le_log (by norm_num) hr1.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hr1.1) hr1.2).trans log_const_9.2⟩
  have elog4_2 : ((27049:ℝ)/20000) ≤ Real.log (|(Primitive.w v.xi v.eta ((-27:ℝ)/100)-Primitive.w v.xi v.eta (1:ℝ))/(Primitive.w v.xi v.eta ((-27:ℝ)/100)+1/Primitive.w v.xi v.eta (1:ℝ))|) ∧ Real.log (|(Primitive.w v.xi v.eta ((-27:ℝ)/100)-Primitive.w v.xi v.eta (1:ℝ))/(Primitive.w v.xi v.eta ((-27:ℝ)/100)+1/Primitive.w v.xi v.eta (1:ℝ))|) ≤ ((541:ℝ)/400) := by
    exact ⟨log_const_10.1.trans (Real.log_le_log (by norm_num) hr2.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hr2.1) hr2.2).trans log_const_11.2⟩
  have elog4_3 : ((152571:ℝ)/100000) ≤ Real.log (|(Primitive.w v.xi v.eta ((-27:ℝ)/100)-Primitive.w v.xi v.eta ((307:ℝ)/255))/(Primitive.w v.xi v.eta ((-27:ℝ)/100)+1/Primitive.w v.xi v.eta ((307:ℝ)/255))|) ∧ Real.log (|(Primitive.w v.xi v.eta ((-27:ℝ)/100)-Primitive.w v.xi v.eta ((307:ℝ)/255))/(Primitive.w v.xi v.eta ((-27:ℝ)/100)+1/Primitive.w v.xi v.eta ((307:ℝ)/255))|) ≤ ((4768:ℝ)/3125) := by
    exact ⟨log_const_12.1.trans (Real.log_le_log (by norm_num) hr3.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hr3.1) hr3.2).trans log_const_13.2⟩
  unfold row2U Primitive.U Primitive.L row2Charges Primitive.term Primitive.ell
  norm_num only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,g,e,c,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_mul,Rat.cast_one] at *
  linarith only [wlog0.1,wlog0.2, wlog2.1,wlog2.2, wlog3.1,wlog3.2, elog4_0.1,elog4_0.2, elog4_1.1,elog4_1.2, elog4_2.1,elog4_2.2, elog4_3.1,elog4_3.2]

theorem row2U_sign_5 (v : Values) (hb : Box v) : row2U v ((-13:ℝ)/50) > 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := w_all v hb
  have hr0 := ratio_box h5 h0 (by norm_num) (by norm_num) (by norm_num) (lo := ((87903:ℝ)/10000000)) (hi := ((87907:ℝ)/10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 := ratio_box h5 h1 (by norm_num) (by norm_num) (by norm_num) (lo := ((5477879:ℝ)/10000000)) (hi := ((2738943:ℝ)/5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr2 := ratio_box h5 h2 (by norm_num) (by norm_num) (by norm_num) (lo := ((37637877:ℝ)/10000000)) (hi := ((9409473:ℝ)/2500000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr3 := ratio_box h5 h3 (by norm_num) (by norm_num) (by norm_num) (lo := ((44783843:ℝ)/10000000)) (hi := ((2239193:ℝ)/500000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have wlog0 : ((15871:ℝ)/50000) ≤ Real.log (Primitive.w v.xi v.eta ((-59:ℝ)/232)) ∧ Real.log (Primitive.w v.xi v.eta ((-59:ℝ)/232)) ≤ ((31747:ℝ)/100000) := by
    exact ⟨log_const_0.1.trans (Real.log_le_log (by norm_num) h0.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) h0.1) h0.2).trans log_const_1.2⟩
  have wlog2 : ((19451:ℝ)/10000) ≤ Real.log (Primitive.w v.xi v.eta (1:ℝ)) ∧ Real.log (Primitive.w v.xi v.eta (1:ℝ)) ≤ ((38903:ℝ)/20000) := by
    exact ⟨log_const_2.1.trans (Real.log_le_log (by norm_num) h2.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) h2.1) h2.2).trans log_const_3.2⟩
  have wlog3 : ((103881:ℝ)/50000) ≤ Real.log (Primitive.w v.xi v.eta ((307:ℝ)/255)) ∧ Real.log (Primitive.w v.xi v.eta ((307:ℝ)/255)) ≤ ((207767:ℝ)/100000) := by
    exact ⟨log_const_4.1.trans (Real.log_le_log (by norm_num) h3.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) h3.1) h3.2).trans log_const_5.2⟩
  have elog5_0 : ((-473413:ℝ)/100000) ≤ Real.log (|(Primitive.w v.xi v.eta ((-13:ℝ)/50)-Primitive.w v.xi v.eta ((-59:ℝ)/232))/(Primitive.w v.xi v.eta ((-13:ℝ)/50)+1/Primitive.w v.xi v.eta ((-59:ℝ)/232))|) ∧ Real.log (|(Primitive.w v.xi v.eta ((-13:ℝ)/50)-Primitive.w v.xi v.eta ((-59:ℝ)/232))/(Primitive.w v.xi v.eta ((-13:ℝ)/50)+1/Primitive.w v.xi v.eta ((-59:ℝ)/232))|) ≤ ((-118351:ℝ)/25000) := by
    exact ⟨log_const_14.1.trans (Real.log_le_log (by norm_num) hr0.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hr0.1) hr0.2).trans log_const_15.2⟩
  have elog5_1 : ((-60189:ℝ)/100000) ≤ Real.log (|(Primitive.w v.xi v.eta ((-13:ℝ)/50)-Primitive.w v.xi v.eta (0:ℝ))/(Primitive.w v.xi v.eta ((-13:ℝ)/50)+1/Primitive.w v.xi v.eta (0:ℝ))|) ∧ Real.log (|(Primitive.w v.xi v.eta ((-13:ℝ)/50)-Primitive.w v.xi v.eta (0:ℝ))/(Primitive.w v.xi v.eta ((-13:ℝ)/50)+1/Primitive.w v.xi v.eta (0:ℝ))|) ≤ ((-7523:ℝ)/12500) := by
    exact ⟨log_const_16.1.trans (Real.log_le_log (by norm_num) hr1.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hr1.1) hr1.2).trans log_const_17.2⟩
  have elog5_2 : ((6627:ℝ)/5000) ≤ Real.log (|(Primitive.w v.xi v.eta ((-13:ℝ)/50)-Primitive.w v.xi v.eta (1:ℝ))/(Primitive.w v.xi v.eta ((-13:ℝ)/50)+1/Primitive.w v.xi v.eta (1:ℝ))|) ∧ Real.log (|(Primitive.w v.xi v.eta ((-13:ℝ)/50)-Primitive.w v.xi v.eta (1:ℝ))/(Primitive.w v.xi v.eta ((-13:ℝ)/50)+1/Primitive.w v.xi v.eta (1:ℝ))|) ≤ ((26509:ℝ)/20000) := by
    exact ⟨log_const_18.1.trans (Real.log_le_log (by norm_num) hr2.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hr2.1) hr2.2).trans log_const_19.2⟩
  have elog5_3 : ((37481:ℝ)/25000) ≤ Real.log (|(Primitive.w v.xi v.eta ((-13:ℝ)/50)-Primitive.w v.xi v.eta ((307:ℝ)/255))/(Primitive.w v.xi v.eta ((-13:ℝ)/50)+1/Primitive.w v.xi v.eta ((307:ℝ)/255))|) ∧ Real.log (|(Primitive.w v.xi v.eta ((-13:ℝ)/50)-Primitive.w v.xi v.eta ((307:ℝ)/255))/(Primitive.w v.xi v.eta ((-13:ℝ)/50)+1/Primitive.w v.xi v.eta ((307:ℝ)/255))|) ≤ ((149929:ℝ)/100000) := by
    exact ⟨log_const_20.1.trans (Real.log_le_log (by norm_num) hr3.1),
      (Real.log_le_log (lt_of_lt_of_le (by norm_num) hr3.1) hr3.2).trans log_const_21.2⟩
  unfold row2U Primitive.U Primitive.L row2Charges Primitive.term Primitive.ell
  norm_num only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,g,e,c,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_mul,Rat.cast_one] at *
  linarith only [wlog0.1,wlog0.2, wlog2.1,wlog2.2, wlog3.1,wlog3.2, elog5_0.1,elog5_0.2, elog5_1.1,elog5_1.2, elog5_2.1,elog5_2.2, elog5_3.1,elog5_3.2]

#print axioms row2U_sign_4
#print axioms row2U_sign_5
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy

