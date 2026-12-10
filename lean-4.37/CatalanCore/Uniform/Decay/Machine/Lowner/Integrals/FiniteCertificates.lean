module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteValues

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
open Complex Set Filter Topology Polynomial CoverAux Band MeasureTheory

 theorem descriptor_integral_scale (g : FiniteFactors) (m : ℕ) (B : Polynomial ℂ)
    (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0) (K : ℚ) (hK : K≠0) :
    (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
      (Coefficients.descriptor (g.layout m B) M K).integrand (g.encoded m (g.layout m B) B)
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

 theorem firstDescriptor_value {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (ha : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (k : ℕ) (hk : 0<k)
    (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0) (K : ℚ) (hK : K≠0) :
    let B := g.momentNumerator k 1 1 ((canceledCritical d).map (algebraMap ℝ ℂ))
    (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
      (Coefficients.descriptor (g.layout (2*k) B) M K).integrand (g.encoded (2*k) (g.layout (2*k) B) B)
        (fun t=>g.radical (2*k) t/Coefficients.normalizer M) t)=boundaryTrace (d.potential Θ) g.liftedEndpoint := by
  dsimp only
  rw [descriptor_integral_scale g (2*k) _ M hM K hK]
  exact firstMoment_value hd h ha hu hΘ hΘ0 hexp k hk

 theorem secondDescriptor_value {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (ha : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (k : ℕ) (hk : 0<k)
    (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0) (K : ℚ) (hK : K≠0) :
    let B := g.momentNumerator k 2 (1/2) ((canceledCritical d).map (algebraMap ℝ ℂ))
    (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
      (Coefficients.descriptor (g.layout (2*k) B) M K).integrand (g.encoded (2*k) (g.layout (2*k) B) B)
        (fun t=>g.radical (2*k) t/Coefficients.normalizer M) t)=boundaryTrace (coverSecond d Θ) g.liftedEndpoint := by
  dsimp only
  rw [descriptor_integral_scale g (2*k) _ M hM K hK]
  exact secondMoment_value hd h ha hu hΘ hΘ0 hexp k hk

/-- One general certificate constructor for either moment, and all endpoint
formats. The algebraic numerator is supplied by momentNumerator. -/
theorem certified_descriptor (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m) (B : Polynomial ℂ) :
    ∃(M : ℚ×ℚ) (K : ℚ), Coefficients.normalizer M≠0 ∧ 0<K ∧
      (Coefficients.descriptor (g.layout m B) M K).IsBranch (g.encoded m (g.layout m B) B)
        (fun t=>g.radical m t/Coefficients.normalizer M) ∧
      (Coefficients.descriptor (g.layout m B) M K).BoundedNear (g.encoded m (g.layout m B) B) ∧
      (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
        (Coefficients.descriptor (g.layout m B) M K).integrand (g.encoded m (g.layout m B) B)
          (fun t=>g.radical m t/Coefficients.normalizer M) t)=
        ∫t in Ioo (0 : ℝ) 1,B.eval (t : ℂ)/(g.denominator m t*g.radical m t) := by
  have ht : (1/2 : ℝ)∈Icc 0 1 := by constructor <;> norm_num
  obtain ⟨M,hM,hs⟩ := Coefficients.exists_normalizer (h.radical_ne m hm ht)
  have hr := encoded_regular g h m hm (g.layout m B) B M (Nat.lt_succ_self _) (Nat.lt_succ_self _) hM hs
  obtain ⟨K,hK,hb⟩ := hr.exists_scale_boundedNear
  exact ⟨M,K,hM,hK,hr.isBranch K (ne_of_gt hK),hb,descriptor_integral_scale g m B M hM K (ne_of_gt hK)⟩

#print axioms firstDescriptor_value
#print axioms secondDescriptor_value
#print axioms certified_descriptor
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
