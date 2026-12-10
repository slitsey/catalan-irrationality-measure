module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.RootAnalytic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

open Filter Topology Set CatalanMeasure.Parametric

theorem analytic_ne_const (c x : ℂ) (hc : c ≠ 0) :
    AnalyticAt ℂ (fun _ : ℂ => c) x ∧ c ≠ 0 := ⟨analyticAt_const, hc⟩

theorem analytic_ne_mul {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x ∧ f x ≠ 0) (hg : AnalyticAt ℂ g x ∧ g x ≠ 0) :
    AnalyticAt ℂ (fun z => f z * g z) x ∧ f x * g x ≠ 0 :=
  ⟨hf.1.mul hg.1, mul_ne_zero hf.2 hg.2⟩

theorem analytic_ne_neg {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x ∧ f x ≠ 0) :
    AnalyticAt ℂ (fun z => -f z) x ∧ -f x ≠ 0 := ⟨hf.1.neg, neg_ne_zero.mpr hf.2⟩

theorem analytic_ne_inv {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x ∧ f x ≠ 0) :
    AnalyticAt ℂ (fun z => (f z)⁻¹) x ∧ (f x)⁻¹ ≠ 0 := ⟨hf.1.inv hf.2, inv_ne_zero hf.2⟩

theorem analytic_ne_div {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x ∧ f x ≠ 0) (hg : AnalyticAt ℂ g x ∧ g x ≠ 0) :
    AnalyticAt ℂ (fun z => f z / g z) x ∧ f x / g x ≠ 0 :=
  ⟨hf.1.div hg.1 hg.2, div_ne_zero hf.2 hg.2⟩

theorem analytic_ne_zpow {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x ∧ f x ≠ 0) (n : ℤ) :
    AnalyticAt ℂ (fun z => f z ^ n) x ∧ f x ^ n ≠ 0 :=
  ⟨hf.1.zpow hf.2, zpow_ne_zero _ hf.2⟩

/-- The rational integer-power factors are analytic away from zero and one. -/
theorem rowFactor_analytic_ne (s : ℂ → ℂ) (g h n : ℤ) {x : ℂ}
    (hs : AnalyticAt ℂ s x ∧ s x ≠ 0) (hx : x ≠ 0) (hx1 : x ≠ 1) :
    AnalyticAt ℂ (fun z => s z ^ (-g) * (1 - 1 / z) ^ h * z ^ (-n)) x ∧
      s x ^ (-g) * (1 - 1 / x) ^ h * x ^ (-n) ≠ 0 := by
  have hi : AnalyticAt ℂ (fun z : ℂ => z) x ∧ x ≠ 0 := ⟨analyticAt_id, hx⟩
  have h1 : AnalyticAt ℂ (fun z : ℂ => 1 - 1 / z) x ∧ 1 - 1 / x ≠ 0 :=
    ⟨analyticAt_const.sub (analyticAt_const.div analyticAt_id hx), one_sub_inv_ne_zero hx hx1⟩
  exact analytic_ne_mul (analytic_ne_mul (analytic_ne_zpow hs (-g)) (analytic_ne_zpow h1 h))
    (analytic_ne_zpow hi (-n))

/-- The exterior offset rows are analytic and nonzero on both real rays. -/
theorem offsetRow_analytic_ne (P : Parameters) (o : Offset P) (a : Fin 2) (x : ℝ)
    (hxext : x < -1 ∨ 1 < x) (hx : (x : ℂ) ≠ 0) (hx1 : (x : ℂ) ≠ 1) :
    AnalyticAt ℂ (offsetRow P o a) x ∧ offsetRow P o a x ≠ 0 := by
  have hS := sq_analyticAt_real x hxext
  have hs : AnalyticAt ℂ (fun z => if a = 0 then Beta.z₂ z else Beta.z₁ z) (x : ℂ) ∧
      (if a = 0 then Beta.z₂ (x : ℂ) else Beta.z₁ (x : ℂ)) ≠ 0 := by
    constructor
    · by_cases ha : a = 0
      · simpa only [if_pos ha, Beta.z₂, Pi.add_def, id_eq] using analyticAt_id.add hS
      · simpa only [if_neg ha, Beta.z₁, Pi.sub_def, id_eq] using analyticAt_id.sub hS
    · split_ifs
      · exact Beta.z₂_ne_zero _
      · exact Beta.z₁_ne_zero _
  unfold offsetRow
  simpa only [ite_apply] using rowFactor_analytic_ne _ (offset P o).g (offset P o).h (offset P o).C hs hx hx1

/-- The interior continuation used on interval 2 is analytic. -/
theorem intervalSq_two_analytic (x : ℝ) (hx : -1 < x) (hx1 : x < 1) :
    AnalyticAt ℂ (intervalSq 2) (x : ℂ) := by
  have h0 : AnalyticAt ℂ (fun z : ℂ => (1 - z) ^ (1 / 2 : ℂ)) (x : ℂ) :=
    (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (Or.inl (by simp; linarith))
  have h1 : AnalyticAt ℂ (fun z : ℂ => (1 + z) ^ (1 / 2 : ℂ)) (x : ℂ) :=
    (analyticAt_const.add analyticAt_id).cpow analyticAt_const (Or.inl (by simp; linarith))
  unfold intervalSq
  simp only [eq_self, true_or, ite_true]
  simpa only [Pi.mul_def] using ((analyticAt_const (v := Complex.I)).mul h0).mul h1

/-- The two interval-2 offset rows have no branch cut in that interval. -/
theorem intervalOffsetRow_two_analytic_ne (P : Parameters) (o : Offset P) (a : Fin 2) (x : ℝ)
    (hx : -1 < x) (hx1 : x < 1) (hx0 : (x : ℂ) ≠ 0) (hxne1 : (x : ℂ) ≠ 1) :
    AnalyticAt ℂ (intervalOffsetRow P o 2 a) (x : ℂ) ∧ intervalOffsetRow P o 2 a x ≠ 0 := by
  have hS := intervalSq_two_analytic x hx hx1
  have hs : AnalyticAt ℂ (fun z => if a = 0 then z + intervalSq 2 z else z - intervalSq 2 z) (x : ℂ) ∧
      (if a = 0 then (x : ℂ) + intervalSq 2 x else (x : ℂ) - intervalSq 2 x) ≠ 0 := by
    constructor
    · by_cases ha : a = 0
      · simpa only [if_pos ha, Pi.add_def, id_eq] using analyticAt_id.add hS
      · simpa only [if_neg ha, Pi.sub_def, id_eq] using analyticAt_id.sub hS
    · split_ifs
      · exact left_ne_zero_of_mul_eq_one (interval_roots_mul 2 x)
      · exact right_ne_zero_of_mul_eq_one (interval_roots_mul 2 x)
  unfold intervalOffsetRow
  exact rowFactor_analytic_ne _ (offset P o).g (offset P o).h (offset P o).C hs hx0 hxne1

theorem offsetColumn_analytic_ne (P : Parameters) (o : Offset P) {x : ℂ}
    (hx : x ≠ 0) (hx1 : x ≠ 1) : AnalyticAt ℂ (offsetColumn P o) x ∧ offsetColumn P o x ≠ 0 := by
  exact analytic_ne_mul (analytic_ne_zpow ⟨analyticAt_id, hx⟩ (offset P o).b)
    (analytic_ne_zpow ⟨analyticAt_const.sub analyticAt_id, sub_ne_zero.mpr hx1.symm⟩ (offset P o).q)

/-- The two exterior row-band factors are analytic and nonzero. -/
theorem rowBand_analytic_ne (P : Parameters) (o : Offset P) (parity : Fin 2) (t : ℂ) (ht : t ≠ 0)
    (x : ℝ) (hxext : x < -1 ∨ 1 < x) (hx : (x : ℂ) ≠ 0)
    (hx1 : (x : ℂ) ≠ 1) (hxn : (x : ℂ) ≠ -1) :
    (AnalyticAt ℂ (fun z => offsetRow P o 0 z * leftWeight P o parity z) x ∧
      offsetRow P o 0 x * leftWeight P o parity x ≠ 0) ∧
    (AnalyticAt ℂ (fun z => offsetRow P o 0 z * rightWeight t z) x ∧
      offsetRow P o 0 x * rightWeight t x ≠ 0) := by
  have hrow := offsetRow_analytic_ne P o 0 x hxext hx hx1
  have hS : AnalyticAt ℂ Beta.sq (x : ℂ) ∧ Beta.sq x ≠ 0 :=
    ⟨sq_analyticAt_real x hxext, sq_ne_zero hx1 hxn⟩
  have hπ : -(Real.pi * Complex.I : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
  constructor
  · exact analytic_ne_mul hrow (analytic_ne_div
      (analytic_ne_const _ x (mul_ne_zero hπ (sign_ne_zero P o parity))) hS)
  · exact analytic_ne_mul hrow (analytic_ne_div
      (analytic_ne_const _ x (mul_ne_zero hπ ht))
      (analytic_ne_mul (analytic_ne_const 2 x (by norm_num)) hS))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights



