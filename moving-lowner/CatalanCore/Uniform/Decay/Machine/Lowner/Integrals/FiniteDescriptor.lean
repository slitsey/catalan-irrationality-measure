module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FinitePolynomials
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.RationalReference

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
open Complex Set

noncomputable def layout (g : FiniteFactors) (m : ℕ) (B : Polynomial ℂ) : Coefficients.Layout :=
  ⟨(g.radicandPolynomial m).natDegree+1,B.natDegree+1,(g.denominatorPolynomial m).natDegree+1⟩

/-- General finite-path descriptors exist for any rational numerator polynomial.
All endpoint exceptional factors are removed structurally, so s=0 on a whole
coefficient neighborhood. There are no additional analytic data conditions. -/
theorem exists_descriptor (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (B : Polynomial ℂ) :
    ∃(M : ℚ×ℚ) (K : ℚ), 0<K ∧
      (Coefficients.descriptor (g.layout m B) M K).IsBranch (g.encoded m (g.layout m B) B)
        (fun t=>g.radical m t/Coefficients.normalizer M) ∧
      (Coefficients.descriptor (g.layout m B) M K).BoundedNear (g.encoded m (g.layout m B) B) := by
  have ht : (1/2 : ℝ)∈Icc 0 1 := by constructor <;> norm_num
  obtain ⟨M,hM,hs⟩ := Coefficients.exists_normalizer (h.radical_ne m hm ht)
  obtain ⟨K,hK,hb⟩ := encoded_branch_bounded g h m hm (g.layout m B) B M
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) hM hs
  exact ⟨M,K,hK,hb⟩

 theorem descriptor_integrand (g : FiniteFactors) (m : ℕ) (B : Polynomial ℂ)
    (M : ℚ×ℚ) (hM : Coefficients.normalizer M≠0) (K : ℚ) (t : ℝ) :
    (Coefficients.descriptor (g.layout m B) M K).integrand (g.encoded m (g.layout m B) B)
      (fun u=>g.radical m u/Coefficients.normalizer M) t =
      B.eval (t : ℂ)/((K : ℂ)*g.denominator m t*g.radical m t) := by
  rw [encoded,Coefficients.encoded_integrand (g.layout m B) M K _ _ _
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _),denominatorPolynomial_eval]
  congr 1
  field_simp [hM]

#print axioms exists_descriptor
#print axioms descriptor_integrand
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors

