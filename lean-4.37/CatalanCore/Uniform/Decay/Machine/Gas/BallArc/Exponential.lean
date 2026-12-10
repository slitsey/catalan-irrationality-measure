module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.BallArcAux

open MeasureTheory Set Real

/-- Exponential decay dominates every nonnegative real power on both real tails. -/
theorem integrable_exponential_weight {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    Integrable (fun t : ℝ => Real.exp (-c * |t|) * (1 + |t|)^d) := by
  let F : ℝ → ℝ := fun t => Real.exp (-c * |t|) * (1 + |t|)^d
  have hF : Continuous F := by
    unfold F
    have he : Continuous (fun t : ℝ => Real.exp (-c * |t|)) := by fun_prop
    have hb : Continuous (fun t : ℝ => 1 + |t|) := by fun_prop
    exact he.mul (hb.rpow_const (fun t => Or.inl (by positivity : (1 + |t| : ℝ) ≠ 0)))
  have hcompact : IntegrableOn F (Icc 0 1) := hF.integrableOn_Icc
  have hgamma : IntegrableOn (fun t : ℝ => t^d * Real.exp (-c*t)) (Ici 1) := by
    have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := d) (b := c)
      (by linarith) (by norm_num) hc
    simpa only [Real.rpow_one] using hh.mono_set (fun t ht => zero_lt_one.trans_le ht)
  have htail : IntegrableOn F (Ici 1) := by
    refine (hgamma.const_mul (2^d)).mono' hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    have ht1 : 1 ≤ t := ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have hp : (1+t)^d ≤ 2^d * t^d := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0]
      exact Real.rpow_le_rpow (by positivity) (by linarith [ht1]) hd
    dsimp only [F]
    rw [abs_of_nonneg ht0, Real.norm_of_nonneg (by positivity)]
    calc
      Real.exp (-c*t) * (1+t)^d ≤ Real.exp (-c*t) * (2^d * t^d) :=
        mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _ = 2^d * (t^d * Real.exp (-c*t)) := by ring
  have hpos : IntegrableOn F (Ici 0) := by
    have hh := hcompact.union htail
    have he : Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := by
      ext t
      simp only [mem_union, mem_Icc, mem_Ici]
      constructor
      · rintro (⟨h0,h1⟩ | h1) <;> linarith
      · intro ht
        rcases le_total t 1 with ht1 | h1t
        · exact Or.inl ⟨ht, ht1⟩
        · exact Or.inr h1t
    rwa [he] at hh
  have hneg : IntegrableOn F (Iic 0) := by
    have hpos' : IntegrableOn F (Ici (-(0 : ℝ))) := by simpa only [neg_zero] using hpos
    have hh := hpos'.comp_neg_Iic (c := (0 : ℝ))
    simpa only [neg_zero, F, abs_neg] using hh
  have hh := hneg.union hpos
  have he : Iic (0 : ℝ) ∪ Ici 0 = univ := by
    ext t
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    exact le_total t 0
  rw [he] at hh
  exact integrableOn_univ.mp hh

#print axioms integrable_exponential_weight

end CatalanCore.Uniform.Decay.Machine.BallArcAux

