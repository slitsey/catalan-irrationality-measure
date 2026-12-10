module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityRadical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Homogeneous

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
open Complex Set Polynomial

noncomputable def rawRadical (g : InfinityFactors) (m p : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)*g.radical m t/(compactDen m t : ℂ)^p
noncomputable def rawDenominator (g : InfinityFactors) (m : ℕ) (t : ℝ) : ℂ :=
  g.denominator m t/(compactDen m t : ℂ)^g.poles.length

 theorem compactDen_factor (m : ℕ) (t : ℝ) :
    (compactDen m t : ℂ)=(1-(t : ℂ))^m*FiniteFactors.endpointFactor m t := by
  simp only [compactDen,betaTime,sub_sub_cancel,FiniteFactors.endpointFactor]
  push_cast
  rfl

 theorem homogeneousNumerator_identity (g : InfinityFactors) (m d : ℕ) (K : Polynomial ℂ)
    (hdeg : K.natDegree≤d) {t : ℝ} (hD : compactDen m t≠0) :
    (g.homogeneousNumerator m d K).eval (t : ℂ)=(compactDen m t : ℂ)^d*K.eval (g.path m t) := by
  have hd : (compactDenPolynomial m).eval (t : ℂ)≠0 := by
    rw [compactDenPolynomial_eval]
    exact Complex.ofReal_ne_zero.mpr hD
  simpa only [homogeneousNumerator,compactDenPolynomial_eval,compactNumPolynomial_eval,path] using
    homogeneousAlong_identity K d (g.compactNumPolynomial m) (compactDenPolynomial m) hdeg hd

 theorem phaseNumerator_clear (g : InfinityFactors) (m d : ℕ) (hm : 0<m) (K : Polynomial ℂ)
    (hdeg : K.natDegree≤d) {t : ℝ} (hD : compactDen m t≠0) :
    (g.phaseNumerator m d K).eval (t : ℂ)=(compactDen m t : ℂ)^(d+1)*K.eval (g.path m t)*
      ((m : ℂ)*(m+1)*(1-(t : ℂ))^(m-1)) := by
  have hp : (1-(t : ℂ))^(2*m-1)=(1-(t : ℂ))^(m-1)*(1-(t : ℂ))^m := by
    rw [←pow_add]
    congr 1
    omega
  rw [phaseNumerator_eval,homogeneousNumerator_identity g m d K hdeg hD,hp,pow_succ,compactDen_factor]
  ring

 theorem raw_product (g : InfinityFactors) (m d p : ℕ)
    (hdegree : d+3=g.poles.length+p) (t : ℝ) :
    g.rawDenominator m t*g.rawRadical m p t=
      g.denominator m t*(t : ℂ)*g.radical m t/(compactDen m t : ℂ)^(d+3) := by
  unfold rawDenominator rawRadical
  rw [div_mul_div_comm,←pow_add,←hdegree]
  ring

 theorem phase_kernel (g : InfinityFactors) (h : g.Valid) (m d p : ℕ) (hm : 0<m)
    (hdegree : d+3=g.poles.length+p) (K : Polynomial ℂ) (hdeg : K.natDegree≤d)
    {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    (g.phaseNumerator m d K).eval (t : ℂ)/(g.denominator m t*g.radical m t)=
      K.eval (g.path m t)*deriv (g.path m) t/(g.rawDenominator m t*g.rawRadical m p t) := by
  have hD := compactDen_pos m (Ioo_subset_Icc_self ht) ht.2.ne
  have hDc := Complex.ofReal_ne_zero.mpr (ne_of_gt hD)
  have ht0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
  have hden := h.denominator_ne m hm (Ioo_subset_Icc_self ht)
  have hrad := h.radical_ne m hm (Ioo_subset_Icc_self ht)
  rw [phaseNumerator_clear g m d hm K hdeg (ne_of_gt hD),
    (path_hasDerivAt g m hm (ne_of_gt hD)).deriv,raw_product g m d p hdegree]
  rw [show d+3=(d+1)+2 by omega,pow_add]
  push_cast
  field_simp [hDc,ht0,hden,hrad]
  <;> ring

 theorem levelNumerator_eq_phase (g : InfinityFactors) (m d : ℕ) (hm : 0<m) (K : Polynomial ℂ)
    (hdeg : K.natDegree≤d) {t : ℝ} (hD : compactDen m t≠0) :
    (g.levelNumerator m d K).eval (t : ℂ)=(g.phaseNumerator m d K).eval (t : ℂ)*g.path m t := by
  rw [levelNumerator_eval,homogeneousNumerator_identity g m d K hdeg hD,
    phaseNumerator_clear g m d hm K hdeg hD,path,pow_succ]
  field_simp [Complex.ofReal_ne_zero.mpr hD]
  <;> ring

 theorem level_kernel (g : InfinityFactors) (h : g.Valid) (m d p : ℕ) (hm : 0<m)
    (hdegree : d+3=g.poles.length+p) (K : Polynomial ℂ) (hdeg : K.natDegree≤d)
    {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    (g.levelNumerator m d K).eval (t : ℂ)/(g.denominator m t*g.radical m t)=
      g.path m t*K.eval (g.path m t)*deriv (g.path m) t/(g.rawDenominator m t*g.rawRadical m p t) := by
  have hD := compactDen_pos m (Ioo_subset_Icc_self ht) ht.2.ne
  rw [levelNumerator_eq_phase g m d hm K hdeg (ne_of_gt hD)]
  calc
    _ = g.path m t*((g.phaseNumerator m d K).eval (t : ℂ)/(g.denominator m t*g.radical m t)) := by ring
    _ = _ := by rw [phase_kernel g h m d p hm hdegree K hdeg ht]; ring

#print axioms phase_kernel
#print axioms level_kernel
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
