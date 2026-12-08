module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FactorDistances
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteCertificates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBox

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
open Complex Set Polynomial

def radicandLower (g : FiniteFactors) (Alo ηlo ρ : ℚ) : ℚ :=
  Alo*ηlo^(2+endpointMultiplicity g.atRoot)*ρ^g.roots.length
def denominatorLower (g : FiniteFactors) (ηlo ρ : ℚ) : ℚ :=
  2*ηlo^(endpointMultiplicity g.atPole)*ρ^g.poles.length

def factorCheck (g : FiniteFactors) (Alo ηlo Qhi gap ρ a d : ℚ) : Bool :=
  decide (0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<gap ∧ 0<ρ ∧ ρ*Qhi≤ηlo*gap ∧
    4*a^2≤g.radicandLower Alo ηlo ρ ∧ 2*d≤g.denominatorLower ηlo ρ)

/-- Only finitely many coordinate inequalities from the geometric root box. -/
structure FactorBox (g : FiniteFactors) (Alo ηlo Qhi gap : ℚ) : Prop where
  amplitude : (Alo : ℝ)≤g.A
  height : (ηlo : ℝ)≤g.η
  span : |g.q-g.ξ|+g.η≤(Qhi : ℝ)
  gaps : ∀c∈g.roots++g.poles,(gap : ℝ)≤|g.q-c|

 theorem rational_factor_bounds (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (Alo ηlo Qhi gap ρ : ℚ) (hA : 0<Alo) (hη : 0<ηlo) (hQ : 0<Qhi) (hρ : 0<ρ)
    (hc : ρ*Qhi≤ηlo*gap) (hb : g.FactorBox Alo ηlo Qhi gap)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    (g.radicandLower Alo ηlo ρ : ℝ)≤‖g.radicand m t‖ ∧
      (g.denominatorLower ηlo ρ : ℝ)≤‖g.denominator m t‖ := by
  have hηr : 0<(ηlo : ℝ) := by exact_mod_cast hη
  have hρr : 0<(ρ : ℝ) := by exact_mod_cast hρ
  have hAr : 0<(Alo : ℝ) := by exact_mod_cast hA
  have hAl : (Alo : ℝ)≤‖(g.A : ℂ)‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.A_pos] using hb.amplitude
  have htip : (ηlo : ℝ)≤‖upperTip g.ξ g.η-(g.q : ℂ)‖ := by
    have he := Complex.im_le_norm (upperTip g.ξ g.η-(g.q : ℂ))
    simp [upperTip] at he
    exact hb.height.trans he
  have htip' : (ηlo : ℝ)≤‖(g.q : ℂ)-upperTip g.ξ g.η‖ := by
    rw [norm_sub_rev]
    exact htip
  have hlower : (ηlo : ℝ)≤‖g.path m t-lowerTip g.ξ g.η‖ := by
    have he := Complex.im_le_norm (g.path m t-lowerTip g.ξ g.η)
    have hp := h.path_im_nonneg m hm ht
    have hi : (g.path m t-lowerTip g.ξ g.η).im=(g.path m t).im+g.η := by simp [lowerTip]
    rw [hi] at he
    linarith [hb.height]
  have hbeta : (1 : ℝ)≤‖(betaTipFactor m t : ℂ)‖ := by
    have hp : 1≤betaTipFactor m t := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      exact betaTipFactor_ge_one n t ht
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤betaTipFactor m t)]
    exact hp
  have hend : (1 : ℝ)≤‖endpointFactor m t‖ := by
    have he := Complex.re_le_norm (endpointFactor m t)
    have hp := mul_nonneg (Nat.cast_nonneg m) ht.1
    have hi : (endpointFactor m t).re=1+(m : ℝ)*t := by simp [endpointFactor]
    rw [hi] at he
    linarith
  have hC (b : Bool) : (ηlo : ℝ)^(endpointMultiplicity b)≤‖(if b then upperTip g.ξ g.η-(g.q : ℂ) else 1)‖ := by
    cases b <;> simp [endpointMultiplicity,htip]
  have hL (b : Bool) : (1 : ℝ)≤‖(if b then endpointFactor m t else 1)‖ := by
    cases b <;> simp [hend]
  have hreal (c : ℝ) (hr : c∈g.roots++g.poles) : (ρ : ℝ)≤‖g.path m t-(c : ℂ)‖ :=
    real_factor_lower g h m c t ηlo Qhi gap ρ hη hQ hb.height hb.span (hb.gaps c hr) hc
  have hroots : (ρ : ℝ)^g.roots.length≤‖linearProduct g.roots (g.path m t)‖ :=
    norm_prod_map_lower g.roots (fun r : ℝ=>g.path m t-(r : ℂ)) _ hρr.le
      (fun r hr=>hreal r (List.mem_append_left _ hr))
  have hpoles : (ρ : ℝ)^g.poles.length≤‖linearProduct g.poles (g.path m t)‖ :=
    norm_prod_map_lower g.poles (fun r : ℝ=>g.path m t-(r : ℂ)) _ hρr.le
      (fun r hr=>hreal r (List.mem_append_right _ hr))
  constructor
  · calc
      (g.radicandLower Alo ηlo ρ : ℝ)=
        (Alo : ℝ)*(ηlo : ℝ)*(ηlo : ℝ)^(endpointMultiplicity g.atRoot)*1*1*(ηlo : ℝ)*(ρ : ℝ)^g.roots.length := by
          unfold radicandLower
          push_cast
          rw [pow_add,pow_two]
          ring
      _ ≤ ‖(g.A : ℂ)‖*‖(g.q : ℂ)-upperTip g.ξ g.η‖*
          ‖(if g.atRoot then upperTip g.ξ g.η-(g.q : ℂ) else 1)‖*‖(betaTipFactor m t : ℂ)‖*
          ‖(if g.atRoot then endpointFactor m t else 1)‖*‖g.path m t-lowerTip g.ξ g.η‖*
          ‖linearProduct g.roots (g.path m t)‖ := by gcongr <;> first | exact hC _ | exact hL _ | assumption
      _ = _ := by simp only [radicand,norm_mul]
  · calc
      (g.denominatorLower ηlo ρ : ℝ)=2*(ηlo : ℝ)^(endpointMultiplicity g.atPole)*1*(ρ : ℝ)^g.poles.length := by
        unfold denominatorLower
        push_cast
        ring
      _ ≤ 2*‖(if g.atPole then upperTip g.ξ g.η-(g.q : ℂ) else 1)‖*
          ‖(if g.atPole then endpointFactor m t else 1)‖*‖linearProduct g.poles (g.path m t)‖ := by
        gcongr <;> first | exact hC _ | exact hL _ | assumption
      _ = _ := by simp only [denominator,norm_mul]; norm_num

 theorem chosen_scale_certificate (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (K Alo ηlo Qhi gap ρ a d : ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (lo hi : Fin L.parameterCount→ℚ)
    (hx : ∀i,(lo i : ℝ)≤g.encoded m L B i ∧ g.encoded m L B i≤(hi i : ℝ))
    (hf : g.factorCheck Alo ηlo Qhi gap ρ a d=true) (hb : g.FactorBox Alo ηlo Qhi gap)
    (hc : Coefficients.chosenBoxCheck L lo hi a d K=true) :
    (Coefficients.descriptor L M K).IsBranch (g.encoded m L B) (fun t=>g.radical m t/Coefficients.normalizer M) ∧
    (Coefficients.descriptor L M K).Bounded (g.encoded m L B) (fun t=>g.radical m t/Coefficients.normalizer M) ∧
    (Coefficients.descriptor L M K).BoundedNear (g.encoded m L B) := by
  have hf' : 0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<gap ∧ 0<ρ ∧ ρ*Qhi≤ηlo*gap ∧
      4*a^2≤g.radicandLower Alo ηlo ρ ∧ 2*d≤g.denominatorLower ηlo ρ := by simpa [factorCheck] using hf
  obtain ⟨hA,hη,hQ,hgap,hρ,hprod,hr,hd⟩ := hf'
  have hreg := encoded_regular g h m hm L B M hR hD hM hs
  have hr' : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖Coefficients.blockValue L .radicand (g.encoded m L B) t‖ := by
    intro t ht
    rw [encoded,Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .radicand hR]
    change _≤‖(g.radicandPolynomial m).eval (t : ℂ)‖
    rw [radicandPolynomial_eval]
    have hrr : 4*(a : ℝ)^2≤(g.radicandLower Alo ηlo ρ : ℝ) := by exact_mod_cast hr
    exact hrr.trans (rational_factor_bounds g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).1
  have hd' : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖Coefficients.blockValue L .denominator (g.encoded m L B) t‖ := by
    intro t ht
    rw [encoded,Coefficients.blockValue_encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m) .denominator hD]
    change _≤‖(g.denominatorPolynomial m).eval (t : ℂ)‖
    rw [denominatorPolynomial_eval]
    have hdd : 2*(d : ℝ)≤(g.denominatorLower ηlo ρ : ℝ) := by exact_mod_cast hd
    exact hdd.trans (rational_factor_bounds g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).2
  have hK : 0<K := (Coefficients.amplitudeCheck_sound _ _ _ _ hc).2.2.1
  exact ⟨hreg.isBranch K (ne_of_gt hK),hreg.bounded_chosenBox lo hi a d K hc hx hr' hd'⟩

#print axioms chosen_scale_certificate
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
