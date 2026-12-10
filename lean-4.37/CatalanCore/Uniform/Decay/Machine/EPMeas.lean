module

public import CatalanCore.Uniform.Decay.Machine.EP

@[expose] public section

/-!# DF08 (trial): measurability of the fields of an EP (`V_meas`)

`EPField.potential` (double primitive of a rational function, a linear term and a strip term) and
`PiecewiseMeasure.potential` (a logarithmic potential, a parametric integral) are Borel measurable.
-/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory

theorem measurable_zpow_complex (n : ℤ) : Measurable (fun w : ℂ => w ^ n) := by
  cases n with
  | ofNat k => simpa using (measurable_id.pow_const k)
  | negSucc k =>
    have : (fun w : ℂ => w ^ Int.negSucc k) = fun w => (w ^ (k + 1))⁻¹ := by
      funext w; rw [zpow_negSucc]
    rw [this]
    exact (measurable_id.pow_const (k + 1)).inv

theorem Gterm_measurable (m : ℕ) : Measurable (Gterm m) := by
  unfold Gterm
  by_cases h1 : m = 1
  · simp only [h1, if_true]
    exact (measurable_id.mul Complex.measurable_log).sub measurable_id
  · by_cases h2 : m = 2
    · simp only [h1, h2, if_false, if_true]
      exact Complex.measurable_log.neg
    · simp only [h1, h2, if_false]
      exact (measurable_zpow_complex _).div_const _

theorem polyDP_measurable (q : Polynomial ℂ) : Measurable (polyDP q) := by
  unfold polyDP
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((measurable_id.pow_const (k + 2)).const_mul _).div_const _

theorem RatFun.doublePrimitive_measurable (f : RatFun) : Measurable f.doublePrimitive := by
  unfold RatFun.doublePrimitive
  refine (polyDP_measurable _).add (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun j _ => ?_)
  exact ((Gterm_measurable _).comp (measurable_id.sub_const a)).const_mul _

theorem EPField.potential_measurable (f : EPField) : Measurable f.potential := by
  unfold EPField.potential
  refine (((RatFun.doublePrimitive_measurable _).add measurable_const).add
    (measurable_id.const_mul _)).add ?_
  exact measurable_const.mul
    (Complex.measurable_ofReal.comp (continuous_abs.measurable.comp Complex.measurable_im))

theorem PiecewiseMeasure.potential_measurable (ν : PiecewiseMeasure) (pt : ℕ → ℝ) :
    Measurable (ν.potential pt) := by
  unfold PiecewiseMeasure.potential
  induction ν with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Measurable.add ?_ ih
    refine measurable_const.mul ?_
    show Measurable (fun z : ℂ => (∫ x in Set.Ioc (p.lo.val pt) (p.hi.val pt), -Real.log ‖z - (x : ℂ)‖) -
      ∫ x in Set.Ioc (p.hi.val pt) (p.lo.val pt), -Real.log ‖z - (x : ℂ)‖)
    have hm : ∀ (s : Set ℝ), Measurable (fun z : ℂ => ∫ x in s, -Real.log ‖z - (x : ℂ)‖) := fun s => by
      have hf : Measurable (fun q : ℂ × ℝ => -Real.log ‖q.1 - (q.2 : ℂ)‖) :=
        (Real.measurable_log.comp (measurable_norm.comp
          (measurable_fst.sub (Complex.measurable_ofReal.comp measurable_snd)))).neg
      exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict s)).measurable
    exact (hm _).sub (hm _)

end CatalanCore.Uniform.Decay.Machine
