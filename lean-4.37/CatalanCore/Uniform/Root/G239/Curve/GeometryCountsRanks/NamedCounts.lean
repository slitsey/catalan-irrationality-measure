module

public import CatalanCore.Uniform.Root.G239.Curve.RealQuartic
public import CatalanCore.Uniform.Root.G239.Curve.FamilyNamedCounts

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
open Set Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData

 theorem physical_monic_eval {P : Parameters} (d : AlgebraicData P) (x y : ℝ)
    (h0 : x≠0) (h1 : x≠1) (hm : x≠-1) :
    d.G y x=(((x^3*(x-1)^3*(x+1))*(d.monicPolynomial x).eval y:ℝ):ℂ) := by
  have hc0 : (x:ℂ)≠0 := by exact_mod_cast h0
  have hc1 : (x:ℂ)-1≠0 := by exact_mod_cast sub_ne_zero.mpr h1
  have hcp : (x:ℂ)+1≠0 := by exact_mod_cast (show x+1≠0 by intro h; apply hm; linarith)
  simp only [G,GPolynomial,monicPolynomial,monicB,monicC,monicD,monicE,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,N2Real,N3Real,N4Real,N2,N3,N4]
  push_cast
  field_simp [hc0,hc1,hcp]
  <;> ring

 theorem physical_monic_zero_iff {P : Parameters} (d : AlgebraicData P) (x y : ℝ)
    (h0 : x≠0) (h1 : x≠1) (hm : x≠-1) :
    d.G y x=0 ↔ (d.monicPolynomial x).eval y=0 := by
  rw [physical_monic_eval d x y h0 h1 hm,Complex.ofReal_eq_zero]
  have hlead : x^3*(x-1)^3*(x+1)≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 3 (sub_ne_zero.mpr h1)))
      (by intro h; apply hm; linarith)
  exact mul_eq_zero.trans (or_iff_right hlead)

 theorem monic_count_eq {P : Parameters} (d : AlgebraicData P) (x : ℝ)
    (h0 : x≠0) (h1 : x≠1) (hm : x≠-1) :
    Set.ncard {r : ℝ | d.G r x=0}=(d.monicPolynomial x).roots.toFinset.card := by
  classical
  have hne : d.monicPolynomial x≠0 := by
    have hd : (d.monicPolynomial x).natDegree=4 := by unfold monicPolynomial; compute_degree!
    intro h
    rw [h] at hd
    simp at hd
  have he : {r : ℝ | d.G r x=0}=↑(d.monicPolynomial x).roots.toFinset := by
    ext r
    simp only [Set.mem_setOf_eq,Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hne,
      Polynomial.IsRoot.def]
    exact physical_monic_zero_iff d x r h0 h1 hm
  rw [he,Set.ncard_coe_finset]

 theorem named_physical_count (t : NodeParameter) (i : Fin 11) :
    Set.ncard {r : ℝ | (familyData t).G r (familyNamedTau i)=0}=familyNamedCount i := by
  have h0 : familyNamedTau i≠0 := by fin_cases i <;> norm_num [familyNamedTau]
  have h1 : familyNamedTau i≠1 := by fin_cases i <;> norm_num [familyNamedTau]
  have hm : familyNamedTau i≠-1 := by fin_cases i <;> norm_num [familyNamedTau]
  rw [monic_count_eq _ _ h0 h1 hm]
  exact family_named_root_count t i

#print axioms physical_monic_eval
#print axioms named_physical_count
end CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
