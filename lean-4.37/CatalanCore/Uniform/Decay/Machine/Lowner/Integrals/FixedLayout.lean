module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteCertificates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityCertificates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.DescriptorValue

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set Filter Topology Polynomial CoverAux Band MeasureTheory

namespace FiniteFactors
/-- The value theorem at a fixed evaluator dimension; geometric unknowns only
enter through the R/B/D coefficient map, as required by the composed solver. -/
theorem firstDescriptor_fixedLayout {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (ha : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (k : ℕ) (hk : 0<k)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hR : (g.radicandPolynomial (2*k)).natDegree<L.radCount)
    (hB : (g.momentNumerator k 1 1 ((canceledCritical d).map (algebraMap ℝ ℂ))).natDegree<L.numCount)
    (hD : (g.denominatorPolynomial (2*k)).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    let B := g.momentNumerator k 1 1 ((canceledCritical d).map (algebraMap ℝ ℂ))
    (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,(Coefficients.descriptor L M K).integrand
      (g.encoded (2*k) L B) (fun t=>g.radical (2*k) t/Coefficients.normalizer M) t)=
      boundaryTrace (d.potential Θ) g.liftedEndpoint := by
  dsimp only
  rw [encoded,Coefficients.scaled_integral L M K _ _ _ hR hB hD _ hM hK]
  simp_rw [denominatorPolynomial_eval]
  exact firstMoment_value hd h ha hu hΘ hΘ0 hexp k hk

 theorem secondDescriptor_fixedLayout {g : FiniteFactors} {d : Data} (hd : g.Matches d)
    (h : g.Valid) (ha : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (k : ℕ) (hk : 0<k)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hR : (g.radicandPolynomial (2*k)).natDegree<L.radCount)
    (hB : (g.momentNumerator k 2 (1/2) ((canceledCritical d).map (algebraMap ℝ ℂ))).natDegree<L.numCount)
    (hD : (g.denominatorPolynomial (2*k)).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    let B := g.momentNumerator k 2 (1/2) ((canceledCritical d).map (algebraMap ℝ ℂ))
    (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,(Coefficients.descriptor L M K).integrand
      (g.encoded (2*k) L B) (fun t=>g.radical (2*k) t/Coefficients.normalizer M) t)=
      boundaryTrace (coverSecond d Θ) g.liftedEndpoint := by
  dsimp only
  rw [encoded,Coefficients.scaled_integral L M K _ _ _ hR hB hD _ hM hK]
  simp_rw [denominatorPolynomial_eval]
  exact secondMoment_value hd h ha hu hΘ hΘ0 hexp k hk
end FiniteFactors

namespace InfinityFactors
 theorem phaseDescriptor_fixedLayout (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1) (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2)
    (hr : Even d.roots.length) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hR : ((fromData d).radicandPolynomial m).natDegree<L.radCount)
    (hB : (phasePolynomial d m).natDegree<L.numCount)
    (hD : ((fromData d).denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    Tendsto (fun t=>Θ ((fromData d).liftedPath m t)) (𝓝[<] (1 : ℝ))
      (𝓝 ((K : ℂ)*(∫t in Ioo (0 : ℝ) 1,(Coefficients.descriptor L M K).integrand
        (Coefficients.encode L ((fromData d).radicandPolynomial m) (phasePolynomial d m)
          ((fromData d).denominatorPolynomial m)) (fun t=>(fromData d).radical m t/Coefficients.normalizer M) t))) := by
  rw [Coefficients.scaled_integral L M K _ _ _ hR hB hD _ hM hK]
  simp_rw [denominatorPolynomial_eval]
  exact phase_value d h hN hΔ hr hΘ hΘ0 hexp m hm

 theorem levelDescriptor_fixedLayout (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1) (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2)
    (hr : Even d.roots.length) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hR : ((fromData d).radicandPolynomial m).natDegree<L.radCount)
    (hB : (levelPolynomial d m).natDegree<L.numCount)
    (hD : ((fromData d).denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    Tendsto (fun t=>momentPrimitive d Θ ((fromData d).liftedPath m t)) (𝓝[<] (1 : ℝ))
      (𝓝 ((K : ℂ)*(∫t in Ioo (0 : ℝ) 1,(Coefficients.descriptor L M K).integrand
        (Coefficients.encode L ((fromData d).radicandPolynomial m) (levelPolynomial d m)
          ((fromData d).denominatorPolynomial m)) (fun t=>(fromData d).radical m t/Coefficients.normalizer M) t))) := by
  rw [Coefficients.scaled_integral L M K _ _ _ hR hB hD _ hM hK]
  simp_rw [denominatorPolynomial_eval]
  exact level_value d h hN hΔ hr hΘ hΘ0 hexp m hm
end InfinityFactors

#print axioms FiniteFactors.firstDescriptor_fixedLayout
#print axioms FiniteFactors.secondDescriptor_fixedLayout
#print axioms InfinityFactors.phaseDescriptor_fixedLayout
#print axioms InfinityFactors.levelDescriptor_fixedLayout
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
