module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FactorDistances
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityCertificates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBox

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
open Complex Set Polynomial

def radicandLower (g : InfinityFactors) (Alo ρ : ℚ) : ℚ := Alo*ρ^(g.roots.length+1)
def denominatorLower (g : InfinityFactors) (ρ : ℚ) : ℚ := 2*ρ^g.poles.length

def factorCheck (g : InfinityFactors) (Alo ηlo Qhi ρ a d : ℚ) : Bool :=
  decide (0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<ρ ∧ ρ*Qhi≤ηlo ∧
    4*a^2≤g.radicandLower Alo ρ ∧ 2*d≤g.denominatorLower ρ)

structure FactorBox (g : InfinityFactors) (Alo ηlo Qhi : ℚ) : Prop where
  amplitude : (Alo : ℝ)≤g.A
  height : (ηlo : ℝ)≤g.η
  real_spans : ∀c∈g.roots++g.poles,|g.ξ-c-1|+g.η≤(Qhi : ℝ)
  lower_span : 1+2*g.η≤(Qhi : ℝ)

 theorem rational_factor_bounds (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (Alo ηlo Qhi ρ : ℚ) (hA : 0<Alo) (hη : 0<ηlo) (hQ : 0<Qhi) (hρ : 0<ρ)
    (hc : ρ*Qhi≤ηlo) (hb : g.FactorBox Alo ηlo Qhi)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    (g.radicandLower Alo ρ : ℝ)≤‖g.radicand m t‖ ∧
      (g.denominatorLower ρ : ℝ)≤‖g.denominator m t‖ := by
  have hAr : 0<(Alo : ℝ) := by exact_mod_cast hA
  have hρr : 0<(ρ : ℝ) := by exact_mod_cast hρ
  have hAl : (Alo : ℝ)≤‖(g.A : ℂ)‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.A_pos] using hb.amplitude
  have hbeta : (1 : ℝ)≤‖(betaTipFactor m t : ℂ)‖ := by
    have hp : 1≤betaTipFactor m t := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      exact betaTipFactor_ge_one n t ht
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤betaTipFactor m t)]
    exact hp
  have hreal (c : ℝ) (hr : c∈g.roots++g.poles) : (ρ : ℝ)≤‖g.factor m (c : ℂ) t‖ := by
    apply homogeneous_factor_lower g m (c : ℂ) t ηlo Qhi ρ hQ
    · simpa only [Complex.ofReal_im,sub_zero,abs_of_pos h.eta_pos] using hb.height
    · simpa only [Complex.ofReal_re,Complex.ofReal_im,sub_zero,abs_of_pos h.eta_pos] using hb.real_spans c hr
    · exact hc
  have hlow : (ρ : ℝ)≤‖g.factor m (lowerTip g.ξ g.η) t‖ := by
    apply homogeneous_factor_lower g m (lowerTip g.ξ g.η) t ηlo Qhi ρ hQ
    · have he : |g.η-(lowerTip g.ξ g.η).im|=2*g.η := by
        have hi : (lowerTip g.ξ g.η).im= -g.η := by simp [lowerTip]
        rw [hi,sub_neg_eq_add,←two_mul,abs_of_pos (mul_pos (by norm_num : (0 : ℝ)<2) h.eta_pos)]
      rw [he]
      linarith [hb.height,h.eta_pos]
    · have he : |g.ξ-(lowerTip g.ξ g.η).re-1|+|g.η-(lowerTip g.ξ g.η).im|=1+2*g.η := by
        have hi : (lowerTip g.ξ g.η).im= -g.η := by simp [lowerTip]
        have hre : (lowerTip g.ξ g.η).re=g.ξ := by simp [lowerTip]
        rw [hi,hre,sub_self,zero_sub,abs_neg,abs_one,sub_neg_eq_add,←two_mul,
          abs_of_pos (mul_pos (by norm_num : (0 : ℝ)<2) h.eta_pos)]
      rw [he]
      exact hb.lower_span
    · exact hc
  have hroots : (ρ : ℝ)^g.roots.length≤‖g.product m g.roots t‖ :=
    norm_prod_map_lower g.roots (fun r : ℝ=>g.factor m (r : ℂ) t) _ hρr.le
      (fun r hr=>hreal r (List.mem_append_left _ hr))
  have hpoles : (ρ : ℝ)^g.poles.length≤‖g.product m g.poles t‖ :=
    norm_prod_map_lower g.poles (fun r : ℝ=>g.factor m (r : ℂ) t) _ hρr.le
      (fun r hr=>hreal r (List.mem_append_right _ hr))
  constructor
  · calc
      (g.radicandLower Alo ρ : ℝ)=(Alo : ℝ)*1*(ρ : ℝ)*(ρ : ℝ)^g.roots.length := by
        unfold radicandLower
        push_cast
        rw [pow_succ]
        ring
      _ ≤ ‖(g.A : ℂ)‖*‖(betaTipFactor m t : ℂ)‖*‖g.factor m (lowerTip g.ξ g.η) t‖*‖g.product m g.roots t‖ := by
        gcongr <;> assumption
      _ = _ := by simp only [radicand,norm_mul]
  · calc
      (g.denominatorLower ρ : ℝ)=2*(ρ : ℝ)^g.poles.length := by unfold denominatorLower; push_cast; rfl
      _ ≤ 2*‖g.product m g.poles t‖ := mul_le_mul_of_nonneg_left hpoles (by norm_num)
      _ = _ := by simp only [denominator,norm_mul]; norm_num

 theorem encoded_regular_layout (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re) :
    Coefficients.Regular L M (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m))
      (fun t=>g.radical m t/Coefficients.normalizer M) := by
  refine ⟨hM,(h.radical_continuousOn m hm).div_const _,?_,?_,?_,hs⟩
  · intro t ht
    rw [Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .radicand hR]
    change _=(g.radicandPolynomial m).eval (t : ℂ)
    rw [radicandPolynomial_eval]
    calc
      Coefficients.normalizer M^2*(g.radical m t/Coefficients.normalizer M)^2=g.radical m t^2 := by field_simp [hM]
      _ = _ := g.radical_square m t
  · intro t ht
    exact div_ne_zero (h.radical_ne m hm ht) hM
  · intro t ht
    rw [Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .denominator hD]
    change (g.denominatorPolynomial m).eval (t : ℂ)≠0
    rw [denominatorPolynomial_eval]
    exact h.denominator_ne m hm ht

 theorem chosen_scale_certificate (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (lo hi : Fin L.parameterCount→ℚ)
    (hx : ∀i,(lo i : ℝ)≤Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) i ∧
      Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) i≤(hi i : ℝ))
    (hf : g.factorCheck Alo ηlo Qhi ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi)
    (hc : Coefficients.chosenBoxCheck L lo hi a d K=true) :
    let x := Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)
    (Coefficients.descriptor L M K).IsBranch x (fun t=>g.radical m t/Coefficients.normalizer M) ∧
    (Coefficients.descriptor L M K).Bounded x (fun t=>g.radical m t/Coefficients.normalizer M) ∧
    (Coefficients.descriptor L M K).BoundedNear x := by
  dsimp only
  have hf' : 0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<ρ ∧ ρ*Qhi≤ηlo ∧
      4*a^2≤g.radicandLower Alo ρ ∧ 2*d≤g.denominatorLower ρ := by simpa [factorCheck] using hf
  obtain ⟨hA,hη,hQ,hρ,hprod,hr,hd⟩ := hf'
  have hreg := encoded_regular_layout g h m hm L B M hR hD hM hs
  have hr' : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand
      (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) t‖ := by
    intro t ht
    rw [Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .radicand hR]
    change _≤‖(g.radicandPolynomial m).eval (t : ℂ)‖
    rw [radicandPolynomial_eval]
    have hrr : 4*(a : ℝ)^2≤(g.radicandLower Alo ρ : ℝ) := by exact_mod_cast hr
    exact hrr.trans (rational_factor_bounds g h m hm Alo ηlo Qhi ρ hA hη hQ hρ hprod hb ht).1
  have hd' : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator
      (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)) t‖ := by
    intro t ht
    rw [Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .denominator hD]
    change _≤‖(g.denominatorPolynomial m).eval (t : ℂ)‖
    rw [denominatorPolynomial_eval]
    have hdd : 2*(d : ℝ)≤(g.denominatorLower ρ : ℝ) := by exact_mod_cast hd
    exact hdd.trans (rational_factor_bounds g h m hm Alo ηlo Qhi ρ hA hη hQ hρ hprod hb ht).2
  have hK : 0<K := (Coefficients.amplitudeCheck_sound _ _ _ _ hc).2.2.1
  exact ⟨hreg.isBranch K (ne_of_gt hK),hreg.bounded_chosenBox lo hi a d K hc hx hr' hd'⟩

#print axioms chosen_scale_certificate
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
