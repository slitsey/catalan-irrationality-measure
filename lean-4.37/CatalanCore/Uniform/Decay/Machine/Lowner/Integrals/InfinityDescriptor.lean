module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.RationalReference

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
open Complex Set Polynomial
noncomputable def compactDenPolynomial (m : ℕ) : Polynomial ℂ := 1-betaTimePolynomial m
noncomputable def compactNumPolynomial (g : InfinityFactors) (m : ℕ) : Polynomial ℂ :=
  C (upperTip g.ξ g.η)*compactDenPolynomial m+betaTimePolynomial m
noncomputable def factorPolynomial (g : InfinityFactors) (m : ℕ) (r : ℂ) : Polynomial ℂ :=
  g.compactNumPolynomial m-C r*compactDenPolynomial m
noncomputable def productPolynomial (g : InfinityFactors) (m : ℕ) (rs : List ℝ) : Polynomial ℂ :=
  (rs.map fun r : ℝ=>g.factorPolynomial m (r : ℂ)).prod
noncomputable def radicandPolynomial (g : InfinityFactors) (m : ℕ) : Polynomial ℂ :=
  C (g.A : ℂ)*betaTipPolynomial m*g.factorPolynomial m (lowerTip g.ξ g.η)*g.productPolynomial m g.roots
noncomputable def denominatorPolynomial (g : InfinityFactors) (m : ℕ) : Polynomial ℂ :=
  C 2*g.productPolynomial m g.poles

 theorem compactDenPolynomial_eval (m : ℕ) (t : ℝ) :
    (compactDenPolynomial m).eval (t : ℂ)=(compactDen m t : ℂ) := by
  simp [compactDenPolynomial,compactDen,betaTimePolynomial_eval]
 theorem compactNumPolynomial_eval (g : InfinityFactors) (m : ℕ) (t : ℝ) :
    (g.compactNumPolynomial m).eval (t : ℂ)=g.compactNum m t := by
  simp [compactNumPolynomial,compactNum,compactDenPolynomial_eval,betaTimePolynomial_eval]
 theorem factorPolynomial_eval (g : InfinityFactors) (m : ℕ) (r : ℂ) (t : ℝ) :
    (g.factorPolynomial m r).eval (t : ℂ)=g.factor m r t := by
  simp [factorPolynomial,factor,compactNumPolynomial_eval,compactDenPolynomial_eval]
 theorem productPolynomial_eval (g : InfinityFactors) (m : ℕ) (rs : List ℝ) (t : ℝ) :
    (g.productPolynomial m rs).eval (t : ℂ)=g.product m rs t := by
  induction rs with
  | nil => simp [productPolynomial,product]
  | cons r rs ih => simpa [productPolynomial,product,factorPolynomial_eval] using congrArg (fun z : ℂ=>g.factor m (r : ℂ) t*z) ih
 theorem radicandPolynomial_eval (g : InfinityFactors) (m : ℕ) (t : ℝ) :
    (g.radicandPolynomial m).eval (t : ℂ)=g.radicand m t := by
  simp [radicandPolynomial,radicand,betaTipPolynomial_eval,factorPolynomial_eval,productPolynomial_eval]
 theorem denominatorPolynomial_eval (g : InfinityFactors) (m : ℕ) (t : ℝ) :
    (g.denominatorPolynomial m).eval (t : ℂ)=g.denominator m t := by
  simp [denominatorPolynomial,denominator,productPolynomial_eval]

noncomputable def layout (g : InfinityFactors) (m : ℕ) (B : Polynomial ℂ) : Coefficients.Layout :=
  ⟨(g.radicandPolynomial m).natDegree+1,B.natDegree+1,(g.denominatorPolynomial m).natDegree+1⟩
noncomputable def encoded (g : InfinityFactors) (m : ℕ) (B : Polynomial ℂ) : Fin (g.layout m B).parameterCount→ℝ :=
  Coefficients.encode (g.layout m B) (g.radicandPolynomial m) B (g.denominatorPolynomial m)

 theorem encoded_regular (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (B : Polynomial ℂ) (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0)
    (hsheet : 0<(g.radical m (1/2)/Coefficients.normalizer M).re) :
    Coefficients.Regular (g.layout m B) M (g.encoded m B) (fun t=>g.radical m t/Coefficients.normalizer M) := by
  refine ⟨hM,(h.radical_continuousOn m hm).div_const _,?_,?_,?_,hsheet⟩
  · intro t ht
    rw [encoded,Coefficients.blockValue_encode _ _ _ _ .radicand (Nat.lt_succ_self _)]
    change _= (g.radicandPolynomial m).eval (t : ℂ)
    rw [radicandPolynomial_eval]
    calc
      Coefficients.normalizer M^2*(g.radical m t/Coefficients.normalizer M)^2=g.radical m t^2 := by field_simp [hM]
      _ = _ := g.radical_square m t
  · intro t ht
    exact div_ne_zero (h.radical_ne m hm ht) hM
  · intro t ht
    rw [encoded,Coefficients.blockValue_encode _ _ _ _ .denominator (Nat.lt_succ_self _)]
    change (g.denominatorPolynomial m).eval (t : ℂ)≠0
    rw [denominatorPolynomial_eval]
    exact h.denominator_ne m hm ht

 theorem exists_descriptor (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (B : Polynomial ℂ) :
    ∃(M : ℚ×ℚ) (K : ℚ), 0<K ∧
      (Coefficients.descriptor (g.layout m B) M K).IsBranch (g.encoded m B)
        (fun t=>g.radical m t/Coefficients.normalizer M) ∧
      (Coefficients.descriptor (g.layout m B) M K).BoundedNear (g.encoded m B) := by
  have ht : (1/2 : ℝ)∈Icc 0 1 := by constructor <;> norm_num
  obtain ⟨M,hM,hs⟩ := Coefficients.exists_normalizer (h.radical_ne m hm ht)
  have hr := encoded_regular g h m hm B M hM hs
  obtain ⟨K,hK,hb⟩ := hr.exists_scale_boundedNear
  exact ⟨M,K,hK,hr.isBranch K (ne_of_gt hK),hb⟩

 theorem descriptor_integrand (g : InfinityFactors) (m : ℕ) (B : Polynomial ℂ)
    (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0) (K : ℚ) (t : ℝ) :
    (Coefficients.descriptor (g.layout m B) M K).integrand (g.encoded m B)
      (fun u=>g.radical m u/Coefficients.normalizer M) t =
      B.eval (t : ℂ)/((K : ℂ)*g.denominator m t*g.radical m t) := by
  rw [encoded,Coefficients.encoded_integrand (g.layout m B) M K _ _ _
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _),denominatorPolynomial_eval]
  congr 1
  field_simp [hM]

#print axioms exists_descriptor
#print axioms descriptor_integrand
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
