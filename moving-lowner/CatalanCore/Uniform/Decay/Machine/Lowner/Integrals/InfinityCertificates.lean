module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityValues

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
open Complex Set Filter Topology Polynomial CoverAux MeasureTheory

 theorem descriptor_integral_scale (g : InfinityFactors) (m : ℕ) (B : Polynomial ℂ)
    (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0) (K : ℚ) (hK : K≠0) :
    (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
      (Coefficients.descriptor (g.layout m B) M K).integrand (g.encoded m B)
        (fun t=>g.radical m t/Coefficients.normalizer M) t)=
      ∫t in Ioo (0 : ℝ) 1,B.eval (t : ℂ)/(g.denominator m t*g.radical m t) := by
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [descriptor_integrand g m B M hM K t]
  have hk : (K : ℂ)≠0 := by exact_mod_cast hK
  rw [←mul_div_assoc]
  simpa only [mul_assoc] using mul_div_mul_left (B.eval (t : ℂ)) (g.denominator m t*g.radical m t) hk

 theorem phaseDescriptor_value (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1) (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2)
    (hr : Even d.roots.length) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (m : ℕ) (hm : 0<m)
    (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0) (K : ℚ) (hK : K≠0) :
    let g := fromData d
    let B := phasePolynomial d m
    Tendsto (fun t=>Θ (g.liftedPath m t)) (𝓝[<] (1 : ℝ))
      (𝓝 ((K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
        (Coefficients.descriptor (g.layout m B) M K).integrand (g.encoded m B)
          (fun t=>g.radical m t/Coefficients.normalizer M) t))) := by
  dsimp only
  rw [descriptor_integral_scale (fromData d) m _ M hM K hK]
  exact phase_value d h hN hΔ hr hΘ hΘ0 hexp m hm

 theorem levelDescriptor_value (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1) (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2)
    (hr : Even d.roots.length) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (m : ℕ) (hm : 0<m)
    (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0) (K : ℚ) (hK : K≠0) :
    let g := fromData d
    let B := levelPolynomial d m
    Tendsto (fun t=>momentPrimitive d Θ (g.liftedPath m t)) (𝓝[<] (1 : ℝ))
      (𝓝 ((K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
        (Coefficients.descriptor (g.layout m B) M K).integrand (g.encoded m B)
          (fun t=>g.radical m t/Coefficients.normalizer M) t))) := by
  dsimp only
  rw [descriptor_integral_scale (fromData d) m _ M hM K hK]
  exact level_value d h hN hΔ hr hΘ hΘ0 hexp m hm

 theorem certified_descriptor (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m) (B : Polynomial ℂ) :
    ∃(M : ℚ×ℚ) (K : ℚ), Coefficients.normalizer M≠0 ∧ 0<K ∧
      (Coefficients.descriptor (g.layout m B) M K).IsBranch (g.encoded m B)
        (fun t=>g.radical m t/Coefficients.normalizer M) ∧
      (Coefficients.descriptor (g.layout m B) M K).BoundedNear (g.encoded m B) ∧
      (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
        (Coefficients.descriptor (g.layout m B) M K).integrand (g.encoded m B)
          (fun t=>g.radical m t/Coefficients.normalizer M) t)=
        ∫t in Ioo (0 : ℝ) 1,B.eval (t : ℂ)/(g.denominator m t*g.radical m t) := by
  have ht : (1/2 : ℝ)∈Icc 0 1 := by constructor <;> norm_num
  obtain ⟨M,hM,hs⟩ := Coefficients.exists_normalizer (h.radical_ne m hm ht)
  have hr := encoded_regular g h m hm B M hM hs
  obtain ⟨K,hK,hb⟩ := hr.exists_scale_boundedNear
  exact ⟨M,K,hM,hK,hr.isBranch K (ne_of_gt hK),hb,descriptor_integral_scale g m B M hM K (ne_of_gt hK)⟩

#print axioms phaseDescriptor_value
#print axioms levelDescriptor_value
#print axioms certified_descriptor
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
