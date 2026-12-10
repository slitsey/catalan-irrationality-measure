module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfDefs
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDegree
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open Polynomial Complex
open scoped BigOperators

theorem complete_three_in_four (R : Finset ℂ) (hR : R.card=4) (r : Fin 3 → ℂ)
    (hi : Function.Injective r) (hr : ∀ i, r i∈R) :
    (∑ y∈R, y)-(∑ i, r i)∈R ∧
      (∀ i, (∑ y∈R, y)-(∑ i, r i)≠r i) ∧
      ∀ y∈R, y=(∑ y∈R, y)-(∑ i, r i) ∨ ∃ i, y=r i := by
  classical
  let A := Finset.univ.image r
  have hA : A.card=3 := by rw [Finset.card_image_of_injective _ hi]; simp
  have hsub : A⊆R := by intro y hy; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy; exact hr i
  have hdiff : (R\A).card=1 := by rw [Finset.card_sdiff_of_subset hsub,hR,hA]
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hdiff
  have humem : u∈R\A := by rw [hu]; simp
  have huR := (Finset.mem_sdiff.mp humem).1
  have huA := (Finset.mem_sdiff.mp humem).2
  have hsplit : R=insert u A := by
    have hh := Finset.sdiff_union_of_subset hsub
    rw [hu] at hh
    simpa using hh.symm
  have hsumA : (∑ y∈A, y)=∑ i, r i := by
    dsimp only [A]
    rw [Finset.sum_image]
    exact fun i _ j _ he => hi he
  have hsum : (∑ y∈R, y)-(∑ i, r i)=u := by
    rw [hsplit,Finset.sum_insert huA,hsumA]
    ring
  rw [hsum]
  refine ⟨huR,?_,?_⟩
  · intro i he
    apply huA
    rw [he]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro y hy
    rw [hsplit] at hy
    rcases Finset.mem_insert.mp hy with he | he
    · exact Or.inl he
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
      exact Or.inr ⟨i,hi.symm⟩

theorem rootSum_eq_sum_roots (d : AlgebraicData CatalanCore.GNV.g239) (z : ℂ)
    (h0 : z≠0) (h1 : z≠1) (hm : z≠-1) : rootSum z=(d.GPolynomial z).roots.sum := by
  have hd := d.GPolynomial_degree z h0 h1 hm
  let A := z^3*(z-1)^3*(z+1)
  have hA : A≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1)))
    (by intro he; exact hm (by linear_combination he))
  have hl : (d.GPolynomial z).leadingCoeff=A := by
    rw [Polynomial.leadingCoeff,hd]
    norm_num only [AlgebraicData.GPolynomial,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    simp only [ite_true,ite_false,sub_zero,add_zero]
    rfl
  have hn : (d.GPolynomial z).nextCoeff= -A*rootSum z := by
    simp only [Polynomial.nextCoeff,hd]
    norm_num only [AlgebraicData.GPolynomial,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    simp only [ite_true,ite_false,sub_zero,add_zero,zero_sub]
    dsimp only [rootSum,A]
    field_simp [h0,sub_ne_zero.mpr h1]
    <;> ring
  have ht := (IsAlgClosed.splits (d.GPolynomial z)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hl,hn] at ht
  exact mul_left_cancel₀ hA (by linear_combination -ht)

theorem quartic_three_completion (d : AlgebraicData CatalanCore.GNV.g239) (z : ℂ)
    (h0 : z≠0) (h1 : z≠1) (hm : z≠-1) (hsep : (d.GPolynomial z).Separable)
    (r : Fin 3 → ℂ) (hi : Function.Injective r) (hr : ∀ i, d.G (r i) z=0) :
    d.G (rootSum z-∑ i, r i) z=0 ∧ (∀ i, rootSum z-∑ i, r i≠r i) ∧
      ∀ y, d.G y z=0 → y=rootSum z-∑ i, r i ∨ ∃ i, y=r i := by
  classical
  let R := (d.GPolynomial z).roots.toFinset
  have hR : R.card=4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),IsAlgClosed.card_roots_eq_natDegree]
    exact d.GPolynomial_degree z h0 h1 hm
  have hmem (y : ℂ) : y∈R ↔ d.G y z=0 := by
    simp only [R,Multiset.mem_toFinset,Polynomial.mem_roots hsep.ne_zero,AlgebraicData.G,Polynomial.IsRoot]
  have hs : (∑ y∈R, y)=rootSum z := by
    rw [rootSum_eq_sum_roots d z h0 h1 hm]
    have he : R.val=(d.GPolynomial z).roots := by
      change (d.GPolynomial z).roots.dedup=(d.GPolynomial z).roots
      exact Multiset.dedup_eq_self.mpr (nodup_roots hsep)
    change (R.val.map id).sum=(d.GPolynomial z).roots.sum
    rw [Multiset.map_id,he]
  obtain ⟨hroot,hne,hcover⟩ := complete_three_in_four R hR r hi (fun i => (hmem _).mpr (hr i))
  rw [hs] at hroot hne hcover
  exact ⟨(hmem _).mp hroot,hne,fun y hy => hcover y ((hmem _).mpr hy)⟩

#print axioms quartic_three_completion
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
