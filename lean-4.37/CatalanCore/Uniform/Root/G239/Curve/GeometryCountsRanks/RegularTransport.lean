module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryEnds
public import CatalanCore.Uniform.Root.G239.Curve.BranchExhaustion
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalCommonRoot
public import CatalanCore.Uniform.Root.G239.Curve.RealRootCount
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDegree

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
open Set Polynomial
open CatalanCore.Uniform.Root.G239.Curve

 theorem regular_real_quartic (t : NodeParameter) (x : ℝ)
    (h0 : x≠0) (h1 : x≠1) (hm : x≠-1) (hca : x≠(familyData t).ca)
    (hb : ∀ i : Fin 6, x≠branchRoot t i) :
    ((familyData t).GPolynomial x).natDegree=4 ∧ ((familyData t).GPolynomial x).Separable := by
  have hc0 : (x:ℂ)≠0 := by exact_mod_cast h0
  have hc1 : (x:ℂ)≠1 := by exact_mod_cast h1
  have hcm : (x:ℂ)≠-1 := by exact_mod_cast hm
  refine ⟨(familyData t).GPolynomial_degree x hc0 hc1 hcm,?_⟩
  rw [Polynomial.separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=ℂ) (K:=ℂ) _ _).mpr
  intro y
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hy : (familyData t).G y x=0
  · right
    intro hdy
    have hbranch : IsBranchValue (familyData t) x := ⟨y,hy,hdy⟩
    have hz := ((familyData t).branchPolynomial_zero_iff_branch x hc0 hc1 hcm).mpr hbranch
    obtain ⟨i,hi⟩ := (family_branch_zero_iff t x).mp hz
    cases i with
    | inl i =>
      change (branchRoot t i:ℂ)=(x:ℂ) at hi
      exact hb i (Complex.ofReal_injective hi.symm)
    | inr i =>
      fin_cases i
      · change ((familyData t).ca:ℂ)=(x:ℂ) at hi
        exact hca (Complex.ofReal_injective hi.symm)
      · change (familyData t).w=(x:ℂ) at hi
        have him := congrArg Complex.im hi
        simp only [Complex.ofReal_im] at him
        linarith [familyData_im t]
      · change star (familyData t).w=(x:ℂ) at hi
        have him := congrArg Complex.im hi
        simp only [Complex.ofReal_im,Complex.star_def,Complex.conj_im] at him
        linarith [familyData_im t]
  · left
    exact hy

 theorem real_count_transport (t : NodeParameter) {J : Set ℝ} (hJ : Convex ℝ J)
    (h0 : ∀ x∈J, x≠0) (h1 : ∀ x∈J, x≠1) (hm : ∀ x∈J, x≠-1)
    (hca : ∀ x∈J, x≠(familyData t).ca)
    (hb : ∀ x∈J, ∀ i : Fin 6, x≠branchRoot t i)
    {x y : ℝ} (hx : x∈J) (hy : y∈J) :
    Set.ncard {r : ℝ | (familyData t).G r x=0}=
      Set.ncard {r : ℝ | (familyData t).G r y=0} := by
  exact RealRootRankCore.real_root_count_constant (familyData t) hJ
    (fun z hz => (regular_real_quartic t z (h0 z hz) (h1 z hz) (hm z hz) (hca z hz) (hb z hz)).1)
    (fun z hz => (regular_real_quartic t z (h0 z hz) (h1 z hz) (hm z hz) (hca z hz) (hb z hz)).2) hx hy

#print axioms regular_real_quartic
#print axioms real_count_transport
end CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof

