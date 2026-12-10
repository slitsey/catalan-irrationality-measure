module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open CatalanCore.Uniform.Content.Generic.HOL Copied

/-! Structural degree-one admission: Paper II v3, Theorem9.6(ii), p57.
The translated two-period block has zero top-left and nonzero equal off-diagonals.
We reuse FoldCore's existing highest-unit coefficient and harmonic-prefix proofs;
no polynomial determinant evaluation or root-specific certificate is used. -/

private theorem degreeOne_prefix_zero (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x r : ℚ) (derivative : Bool)
    (hSupport : armHigherStructuredSupport D) (hx : 0<x) (hr : 0≤r) (hrx : r<x) :
    armHigherPrefixDigit D M u x r 0 false derivative=0 := by
  rw [armHigherLeadingPrefix_as_sum_nonneg D M hSupport u x r hx hr hrx 0 derivative]
  simp [translatedLownerPrefix]

private theorem degreeOne_det_ne (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (I : ArmHigherResidueCell) (parity : Bool)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D=2)
    (hx : 0<x) (hr : 0≤armHigherCellMid I) (hrx : armHigherCellMid I<x) :
    armHigherPivotDet D M u x ⟨.degreeOne,2,0,1⟩ I parity≠0 := by
  let c := foldTopCoefficient D
  have hc : c≠0 := foldTopCoefficient_ne D hSupport hH
  have hzero : armHigherPrefixDigit D M u x (armHigherCellMid I) 0 false false=0 :=
    degreeOne_prefix_zero D M u x _ false hSupport hx hr hrx
  have hzero' : armHigherPrefixDigit D M u x (armHigherCellMid I) 0 false true=0 :=
    degreeOne_prefix_zero D M u x _ true hSupport hx hr hrx
  have hone : armHigherPrefixDigit D M u x (armHigherCellMid I) 1 false false=c := by
    simpa [foldHarmonic,c] using
      foldLeadingPrefix_unit D M u x (armHigherCellMid I) 1 hSupport hH hx hr hrx
  have h00 : armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false 0 0=0 := by
    simp [armHigherPivotEntry,hzero']
  have h01 : armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false 0 1=
      Polynomial.C c := by
    simp [armHigherPivotEntry,hzero,hone]
  have h10 : armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false 1 0=
      Polynomial.C c := by
    simp [armHigherPivotEntry,hzero,hone]
  let A : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) := fun i j =>
    armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false i.val j.val
  let e : Fin (List.range 2).length ≃ Fin 2 := finCongr (by simp)
  have hd : armHigherPivotDet D M u x ⟨.degreeOne,2,0,1⟩ I parity=A.det := by
    calc
      _ = (A.submatrix e e).det := by
        change (Matrix.det (fun i j : Fin (List.range 2).length =>
          armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false
            ((List.range 2).get i) ((List.range 2).getD j.val 0)))=_
        apply congrArg Matrix.det
        funext i j
        fin_cases i <;> fin_cases j <;> rfl
      _ = _ := Matrix.det_submatrix_equiv_self e A
  rw [hd,Matrix.det_fin_two]
  dsimp only [A]
  change (armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false 0 0 *
      armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false 1 1 -
    armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false 0 1 *
      armHigherPivotEntry D M u x ⟨.degreeOne,2,0,1⟩ I false 1 0)≠0
  rw [h00,h01,h10,zero_mul,zero_sub]
  have hcP : (Polynomial.C c : Polynomial ℚ)≠0 := by simpa using hc
  exact neg_ne_zero.mpr (mul_ne_zero hcP hcP)

/-- The recorded two-period degree-one block is always admitted on structured order-two
support. Nonpositive x emits no residue cells; positive x supplies all midpoint bounds. -/
theorem armHigherDegreeOne_admitted (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hSupport : armHigherStructuredSupport D)
    (hH : armHigherOrder D=2) :
    armHigherPivotAdmitted D M u x ⟨.degreeOne,2,0,1⟩ := by
  by_cases hx : 0<x
  · intro I hI parity
    obtain ⟨hlo,hlt,hhi⟩ := armHigherResidueCells_bounds D M u hx hI
    have hr : 0≤armHigherCellMid I := by
      unfold armHigherCellMid
      linarith
    have hrx : armHigherCellMid I<x := by
      unfold armHigherCellMid
      linarith
    constructor
    · rfl
    · exact degreeOne_det_ne D M u x I parity hSupport hH hx hr hrx
  · intro I hI
    simp [armHigherResidueCells,le_of_not_gt hx] at hI

#print axioms armHigherDegreeOne_admitted
end CatalanCore.Uniform.Content.Generic.UR
