module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.MappedProgram
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.DirectionalDifferential
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Majorant

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals.Coefficients CatalanCore.Uniform.Decay.CurveSign Set Filter MeasureTheory
open scoped Topology BigOperators

namespace CoefficientSlot

theorem bounded_norm_le_one {n : ℕ} (S : CoefficientSlot n) {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hb : S.descriptor.Bounded (S.map x) y) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    ‖S.descriptor.integrand (S.map x) y t‖≤1 := by
  have h := hb.2 t ht
  simpa only [CoefficientSlot.descriptor,Lowner.Integrals.Coefficients.descriptor,
    Rat.cast_one,Rat.cast_zero,neg_zero,Real.rpow_zero,mul_one] using h

 theorem coarse_contains {n : ℕ} (S : CoefficientSlot n) (Y : (Fin n → ℝ) → ℝ → ℂ)
    {x : Fin n → ℝ} (hb : S.descriptor.Bounded (S.map x) (Y x)) :
    S.coarse.Contains (S.value Y x) := by
  have hn : ‖∫ t in Ioo (0 : ℝ) 1,S.descriptor.integrand (S.map x) (Y x) t‖≤1 := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
      (by simp) (fun t ht => S.bounded_norm_le_one hb ht)
    simpa using h
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
  have hK : (0 : ℝ)≤S.amplitude := by exact_mod_cast S.amplitude_pos.le
  change ((-S.amplitude : ℚ) : ℝ)≤S.value Y x ∧ S.value Y x≤(S.amplitude : ℝ)
  simp only [value,Rat.cast_neg]
  constructor <;> nlinarith [mul_nonneg hK (sub_nonneg.mpr hr.2),mul_nonneg hK (sub_nonneg.mpr hr.1)]

 theorem zeroDirection_spec {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (j : Fin n)
    (hz : S.zeroDirection lo hi j=true) {x : Fin n → ℝ} (hx : InBox lo hi x) :
    ∀ k,S.direction x j k=0 := by
  have h : ∀ k,(S.directionBox lo hi j k).lo=0 ∧ (S.directionBox lo hi j k).hi=0 := by
    simpa [zeroDirection,List.all_eq_true,directionArray_get_eq] using hz
  intro k
  have hk := S.directionBox_contains lo hi hx k j
  simp only [RatInterval.Contains,(h k).1,(h k).2,Rat.cast_zero] at hk
  exact le_antisymm hk.2 hk.1

 theorem blockDirection_eq {n : ℕ} (S : CoefficientSlot n) (b : Block)
    (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    S.blockDirection b x j t=blockValue S.layout b (S.direction x j) t := by
  unfold blockDirection CoefficientPolynomial.derivative polynomial
  rw [List.map_ofFn,CoefficientPolynomial.eval_ofFn]
  unfold blockValue
  rw [← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Function.comp_apply,coefficient,direction,ComplexScalar.derivative,ComplexScalar.eval]

 theorem directional_value_zero {n : ℕ} (S : CoefficientSlot n) (j : Fin n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) (hz : ∀ k,S.direction x j k=0) :
    (S.directional j).value Y x=0 := by
  have hdir : ∀ b t,S.blockDirection b x j t=0 := by
    intro b t
    rw [blockDirection_eq]
    simp [blockValue,coefficient,hz]
  have hnum : ∀ t,(S.directional j).block .numerator x t=0 := by
    intro t
    rw [directional_numerator,hdir .numerator t,hdir .denominator t,hdir .radicand t]
    ring
  unfold value
  have he : (S.directional j).descriptor.integrand ((S.directional j).map x) (Y x)=fun _ => (0 : ℂ) := by
    funext t
    rw [CoefficientSlot.descriptor,descriptor_integrand]
    change (S.directional j).block .numerator x t/_=0
    rw [hnum t,zero_div]
  rw [he]
  simp

 theorem sampleDirection_sound {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ)
    (j : Fin n) (p : Params) {I : RatInterval} (h : S.sampleDirection lo hi j p=some I)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (Y : (Fin n → ℝ) → ℝ → ℂ)
    (hy : S.descriptor.IsBranch (S.map x) (Y x))
    (hb : (S.directional j).descriptor.Bounded ((S.directional j).map x) (Y x)) :
    I.Contains ((S.directional j).value Y x) := by
  cases hz : S.zeroDirection lo hi j with
  | false =>
    simp only [sampleDirection,hz,Bool.false_eq_true,ite_false] at h
    exact S.sampleDirectionData_sound lo hi j p h hx (Y x) hy hb
  | true =>
    simp only [sampleDirection,hz,ite_true,Option.some.injEq] at h
    subst I
    rw [S.directional_value_zero j Y x (S.zeroDirection_spec lo hi j hz hx)]
    simpa only [Rat.cast_zero] using RatInterval.contains_point 0

end CoefficientSlot

#print axioms CoefficientSlot.coarse_contains
#print axioms CoefficientSlot.sampleDirection_sound

end CatalanCore.Uniform.Decay.Machine.SolveAux
