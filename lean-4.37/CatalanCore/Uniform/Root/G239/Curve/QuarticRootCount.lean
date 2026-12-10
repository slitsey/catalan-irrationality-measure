module

public import CatalanCore.Uniform.Root.G239.Curve.QuarticSturmChain
public import CatalanCore.Uniform.Root.G239.Curve.SturmInfinity

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial

theorem quartic_real_root_count (b c d e : ℝ)
    (hA : quarticSturmA b c≠0) (hD : quarticSturmD b c d e≠0)
    (hΔ : quarticDiscriminant 1 b c d e≠0) :
    ((quarticP b c d e).roots.toFinset.card : ℤ)=
      (List.signVariations ([1,-1,quarticSturmA b c,-quarticSturmD b c d e,
        quarticDiscriminant 1 b c d e] : List ℝ) : ℤ)-
      List.signVariations ([1,1,quarticSturmA b c,quarticSturmD b c d e,
        quarticDiscriminant 1 b c d e] : List ℝ) := by
  have d0 : (quarticP b c d e).natDegree=4 := by unfold quarticP; compute_degree!
  have d1 : (quarticP₁ b c d).natDegree=3 := by unfold quarticP₁; compute_degree!
  have d2 : (quarticP₂ b c d e).natDegree=2 := by unfold quarticP₂; compute_degree! <;> exact hA
  have d3 : (quarticP₃ b c d e).natDegree=1 := by unfold quarticP₃; compute_degree! <;> exact hD
  have l0 : (quarticP b c d e).leadingCoeff=1 := by
    change (quarticP b c d e).coeff (quarticP b c d e).natDegree=1
    rw [d0]
    unfold quarticP
    compute_degree!
  have l1 : (quarticP₁ b c d).leadingCoeff=4 := by
    change (quarticP₁ b c d).coeff (quarticP₁ b c d).natDegree=4
    rw [d1]
    unfold quarticP₁
    compute_degree!
  have l2 : (quarticP₂ b c d e).leadingCoeff=quarticSturmA b c := by
    change (quarticP₂ b c d e).coeff (quarticP₂ b c d e).natDegree=quarticSturmA b c
    rw [d2]
    unfold quarticP₂
    compute_degree!
  have l3 : (quarticP₃ b c d e).leadingCoeff=quarticSturmD b c d e := by
    change (quarticP₃ b c d e).coeff (quarticP₃ b c d e).natDegree=quarticSturmD b c d e
    rw [d3]
    unfold quarticP₃
    compute_degree!
  let chain : List ℝ[X] := [quarticP b c d e,quarticP₁ b c d,quarticP₂ b c d e,
    quarticP₃ b c d e,C (quarticDiscriminant 1 b c d e)]
  have htop : SturmInfinity.variationsTop chain=
      List.signVariations ([1,1,quarticSturmA b c,quarticSturmD b c d e,
        quarticDiscriminant 1 b c d e] : List ℝ) := by
    unfold SturmInfinity.variationsTop chain
    simp only [List.map_cons,List.map_nil,l0,l1,l2,l3,Polynomial.leadingCoeff_C]
    apply List.signVariations_congr
    norm_num
  have hbot : SturmInfinity.variationsBot chain=
      List.signVariations ([1,-1,quarticSturmA b c,-quarticSturmD b c d e,
        quarticDiscriminant 1 b c d e] : List ℝ) := by
    calc
      _=List.signVariations ([1,-4,quarticSturmA b c,-quarticSturmD b c d e,
          quarticDiscriminant 1 b c d e] : List ℝ) := by
        unfold SturmInfinity.variationsBot chain
        congr 1
        norm_num [l0,l1,l2,l3,d0,d1,d2,d3]
      _=_ := by
        apply List.signVariations_congr
        norm_num
  have hh := SturmInfinity.root_count (quartic_signed_chain b c d e hA hD hΔ)
    (by simpa using quartic_tarski_seed b c d e)
  change (SturmInfinity.variationsBot chain : ℤ)-SturmInfinity.variationsTop chain=
    ((quarticP b c d e).roots.toFinset.card : ℤ) at hh
  rw [htop,hbot] at hh
  exact hh.symm

theorem quartic_real_root_count_signs (b c d e : ℝ)
    (hA : quarticSturmA b c≠0) (hD : quarticSturmD b c d e≠0)
    (hΔ : quarticDiscriminant 1 b c d e≠0) :
    ((quarticP b c d e).roots.toFinset.card : ℤ)=
      (List.signVariations ([1,-1,SignType.sign (quarticSturmA b c),
        -SignType.sign (quarticSturmD b c d e),SignType.sign (quarticDiscriminant 1 b c d e)] : List SignType) : ℤ)-
      List.signVariations ([1,1,SignType.sign (quarticSturmA b c),
        SignType.sign (quarticSturmD b c d e),SignType.sign (quarticDiscriminant 1 b c d e)] : List SignType) := by
  rw [quartic_real_root_count b c d e hA hD hΔ]
  rw [← List.signVariations_map_sign ([1,-1,quarticSturmA b c,-quarticSturmD b c d e,
    quarticDiscriminant 1 b c d e] : List ℝ)]
  rw [← List.signVariations_map_sign ([1,1,quarticSturmA b c,quarticSturmD b c d e,
    quarticDiscriminant 1 b c d e] : List ℝ)]
  simp only [List.map_cons,List.map_nil,Left.sign_neg,sign_one]

#print axioms quartic_real_root_count

end CatalanCore.Uniform.Root.G239.Curve
