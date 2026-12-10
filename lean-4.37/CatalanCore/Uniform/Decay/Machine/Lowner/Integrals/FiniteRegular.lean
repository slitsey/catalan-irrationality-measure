module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBounded

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set
namespace FiniteFactors

 theorem Valid.tip_sub_q_ne {g : FiniteFactors} (h : g.Valid) : upperTip g.ξ g.η-(g.q : ℂ)≠0 := by
  intro he
  have hi := congrArg Complex.im he
  simp [upperTip] at hi
  exact (ne_of_gt h.eta_pos) hi

 theorem Valid.q_sub_tip_ne {g : FiniteFactors} (h : g.Valid) : (g.q : ℂ)-upperTip g.ξ g.η≠0 := by
  intro he
  apply h.tip_sub_q_ne
  linear_combination -he

 theorem endpointFactor_ne (m : ℕ) {t : ℝ} (ht : 0≤t) : endpointFactor m t≠0 := by
  intro he
  have hp := endpointFactor_pos m ht
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp

 theorem Valid.radicand_ne {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : g.radicand m t≠0 := by
  have hA : (g.A : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h.A_pos)
  have hC : (if g.atRoot then upperTip g.ξ g.η-(g.q : ℂ) else 1)≠0 := by
    split
    · exact h.tip_sub_q_ne
    · exact one_ne_zero
  have hT : (betaTipFactor m t : ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (betaTipFactor_pos m hm ht))
  have hL : (if g.atRoot then endpointFactor m t else 1)≠0 := by
    split
    · exact endpointFactor_ne m ht.1
    · exact one_ne_zero
  have hU : g.path m t-lowerTip g.ξ g.η≠0 := by
    intro he
    have hi := h.path_sub_lower_im m hm ht
    rw [he,Complex.zero_im] at hi
    exact lt_irrefl _ hi
  have hP := linearProduct_ne_zero g.roots (g.path m t)
    (fun r hr=>h.path_ne_real m hm ht (h.roots_separated r hr))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA h.q_sub_tip_ne) hC) hT) hL) hU) hP

 theorem Valid.denominator_ne {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : g.denominator m t≠0 := by
  have hC : (if g.atPole then upperTip g.ξ g.η-(g.q : ℂ) else 1)≠0 := by
    split
    · exact h.tip_sub_q_ne
    · exact one_ne_zero
  have hL : (if g.atPole then endpointFactor m t else 1)≠0 := by
    split
    · exact endpointFactor_ne m ht.1
    · exact one_ne_zero
  have hP := linearProduct_ne_zero g.poles (g.path m t)
    (fun r hr=>h.path_ne_real m hm ht (h.poles_separated r hr))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hC) hL) hP

 theorem Valid.radical_ne {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : g.radical m t≠0 := by
  intro he
  have hs := g.radical_square m t
  rw [he,zero_pow (by decide : (2 : ℕ)≠0)] at hs
  exact h.radicand_ne m hm ht hs.symm

 theorem Valid.radical_continuousOn {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m) :
    ContinuousOn (g.radical m) (Icc (0 : ℝ) 1) := by
  have hB : ContinuousOn (fun t : ℝ=>Complex.sqrt (betaTipFactor m t : ℂ)) (Icc 0 1) :=
    sqrt_comp_continuousOn (Complex.continuous_ofReal.comp (betaTipFactor_continuous m)).continuousOn
      (by intro t ht; simp)
  have hE : ContinuousOn (fun t : ℝ=>Complex.sqrt (endpointFactor m t)) (Icc 0 1) :=
    sqrt_comp_continuousOn (endpointFactor_continuous m).continuousOn
      (by intro t ht; simp [endpointFactor])
  have hL : ContinuousOn (fun t : ℝ=>if g.atRoot then Complex.sqrt (endpointFactor m t) else 1) (Icc 0 1) := by
    by_cases hr : g.atRoot=true
    · simpa only [hr,ite_true] using hE
    · simpa [hr] using (continuousOn_const : ContinuousOn (fun _ : ℝ=>(1 : ℂ)) (Icc 0 1))
  have hU : ContinuousOn (fun t=>Complex.sqrt (g.path m t-lowerTip g.ξ g.η)) (Icc 0 1) :=
    sqrt_comp_continuousOn ((path_continuous g m).sub continuous_const).continuousOn
      (fun t ht=>(h.path_sub_lower_im m hm ht).le)
  have hP := realRootProduct_continuousOn g.roots (path_continuous g m).continuousOn (fun t ht=>h.path_im_nonneg m hm ht)
  change ContinuousOn (fun t=>(Complex.sqrt (g.A : ℂ)*Complex.sqrt ((g.q : ℂ)-upperTip g.ξ g.η)*
    (if g.atRoot then Complex.sqrt (upperTip g.ξ g.η-(g.q : ℂ)) else 1))*
    Complex.sqrt (betaTipFactor m t : ℂ)*(if g.atRoot then Complex.sqrt (endpointFactor m t) else 1)*
    Complex.sqrt (g.path m t-lowerTip g.ξ g.η)*realRootProduct g.roots (g.path m t)) (Icc 0 1)
  exact (((continuousOn_const.fun_mul hB).fun_mul hL).fun_mul hU).fun_mul hP

 theorem regular_of_block_values (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (x : Fin L.parameterCount→ℝ)
    (hM : Coefficients.normalizer M≠0)
    (hR : ∀t : ℝ,Coefficients.blockValue L .radicand x t=g.radicand m t)
    (hD : ∀t : ℝ,Coefficients.blockValue L .denominator x t=g.denominator m t)
    (hsheet : 0<(g.radical m (1/2)/Coefficients.normalizer M).re) :
    Coefficients.Regular L M x (fun t=>g.radical m t/Coefficients.normalizer M) := by
  refine ⟨hM,(h.radical_continuousOn m hm).div_const _,?_,?_,?_,hsheet⟩
  · intro t ht
    rw [hR]
    calc
      Coefficients.normalizer M^2*(g.radical m t/Coefficients.normalizer M)^2 = g.radical m t^2 := by field_simp [hM]
      _ = _ := g.radical_square m t
  · intro t ht
    exact div_ne_zero (h.radical_ne m hm ht) hM
  · intro t ht
    rw [hD]
    exact h.denominator_ne m hm ht

end FiniteFactors
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
