module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteRegular
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientEncode

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set Polynomial

noncomputable def betaTimePolynomial (m : ℕ) : Polynomial ℂ :=
  1-(1-X)^m*(1+C (m : ℂ)*X)
noncomputable def betaTipPolynomial : ℕ→Polynomial ℂ
  | 0 => 0
  | m+1 => betaTipPolynomial m+C ((m+1 : ℕ) : ℂ)*(1-X)^m

 theorem betaTimePolynomial_eval (m : ℕ) (t : ℝ) :
    (betaTimePolynomial m).eval (t : ℂ)=(betaTime m t : ℂ) := by
  simp [betaTimePolynomial,betaTime]

 theorem betaTipPolynomial_eval (m : ℕ) (t : ℝ) :
    (betaTipPolynomial m).eval (t : ℂ)=(betaTipFactor m t : ℂ) := by
  induction m with
  | zero => simp [betaTipPolynomial,betaTipFactor]
  | succ m ih => simp [betaTipPolynomial,betaTipFactor,ih]

namespace FiniteFactors
noncomputable def pathPolynomial (g : FiniteFactors) (m : ℕ) : Polynomial ℂ :=
  C (upperTip g.ξ g.η)+betaTimePolynomial m*C ((g.q : ℂ)-upperTip g.ξ g.η)
noncomputable def endpointPolynomial (m : ℕ) : Polynomial ℂ := 1+C (m : ℂ)*X
noncomputable def linearProductPolynomial (rs : List ℝ) (z : Polynomial ℂ) : Polynomial ℂ :=
  (rs.map fun r : ℝ=>z-C (r : ℂ)).prod
noncomputable def radicandPolynomial (g : FiniteFactors) (m : ℕ) : Polynomial ℂ :=
  C ((g.A : ℂ)*((g.q : ℂ)-upperTip g.ξ g.η)*
    (if g.atRoot then upperTip g.ξ g.η-(g.q : ℂ) else 1))*
  betaTipPolynomial m*(if g.atRoot then endpointPolynomial m else 1)*
  (g.pathPolynomial m-C (lowerTip g.ξ g.η))*linearProductPolynomial g.roots (g.pathPolynomial m)
noncomputable def denominatorPolynomial (g : FiniteFactors) (m : ℕ) : Polynomial ℂ :=
  C (2*(if g.atPole then upperTip g.ξ g.η-(g.q : ℂ) else 1))*
  (if g.atPole then endpointPolynomial m else 1)*linearProductPolynomial g.poles (g.pathPolynomial m)

 theorem pathPolynomial_eval (g : FiniteFactors) (m : ℕ) (t : ℝ) :
    (g.pathPolynomial m).eval (t : ℂ)=g.path m t := by
  simp [pathPolynomial,path,betaTimePolynomial_eval]

 theorem endpointPolynomial_eval (m : ℕ) (t : ℝ) :
    (endpointPolynomial m).eval (t : ℂ)=endpointFactor m t := by
  simp [endpointPolynomial,endpointFactor]

 theorem linearProductPolynomial_eval (rs : List ℝ) (z : Polynomial ℂ) (t : ℂ) :
    (linearProductPolynomial rs z).eval t=linearProduct rs (z.eval t) := by
  induction rs with
  | nil => simp [linearProductPolynomial,linearProduct]
  | cons r rs ih => simpa [linearProductPolynomial,linearProduct] using congrArg (fun v : ℂ=>(z.eval t-(r : ℂ))*v) ih

 theorem radicandPolynomial_eval (g : FiniteFactors) (m : ℕ) (t : ℝ) :
    (g.radicandPolynomial m).eval (t : ℂ)=g.radicand m t := by
  simp only [radicandPolynomial,eval_mul,eval_C,eval_sub,betaTipPolynomial_eval,
    pathPolynomial_eval,linearProductPolynomial_eval,radicand]
  split <;> simp [endpointPolynomial_eval]

 theorem denominatorPolynomial_eval (g : FiniteFactors) (m : ℕ) (t : ℝ) :
    (g.denominatorPolynomial m).eval (t : ℂ)=g.denominator m t := by
  simp only [denominatorPolynomial,eval_mul,eval_C,linearProductPolynomial_eval,
    pathPolynomial_eval,denominator]
  split <;> simp [endpointPolynomial_eval]

/-- The geometric coefficient map has no expanded multivariate term lists. -/
noncomputable def encoded (g : FiniteFactors) (m : ℕ) (L : Coefficients.Layout)
    (B : Polynomial ℂ) : Fin L.parameterCount→ℝ :=
  Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m)

 theorem encoded_regular (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0)
    (hsheet : 0<(g.radical m (1/2)/Coefficients.normalizer M).re) :
    Coefficients.Regular L M (g.encoded m L B) (fun t=>g.radical m t/Coefficients.normalizer M) := by
  apply regular_of_block_values g h m hm L M _ hM
  · intro t
    rw [encoded,Coefficients.blockValue_encode]
    · exact g.radicandPolynomial_eval m t
    · exact hR
  · intro t
    rw [encoded,Coefficients.blockValue_encode]
    · exact g.denominatorPolynomial_eval m t
    · exact hD
  · exact hsheet

 theorem encoded_branch_bounded (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0)
    (hsheet : 0<(g.radical m (1/2)/Coefficients.normalizer M).re) :
    ∃K : ℚ,0<K ∧
      (Coefficients.descriptor L M K).IsBranch (g.encoded m L B) (fun t=>g.radical m t/Coefficients.normalizer M) ∧
      (Coefficients.descriptor L M K).BoundedNear (g.encoded m L B) := by
  have hr := encoded_regular g h m hm L B M hR hD hM hsheet
  obtain ⟨K,hK,hb⟩ := hr.exists_scale_boundedNear
  exact ⟨K,hK,hr.isBranch K (ne_of_gt hK),hb⟩

#print axioms encoded_branch_bounded
end FiniteFactors
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
