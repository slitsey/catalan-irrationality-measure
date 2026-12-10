module
public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherCandidates
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.GetD
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL
open scoped Matrix

/-- The principal degree-zero probe is admitted at every residue cell. -/
theorem cl02PrincipalAdmission (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (k : ℕ) :
    armHigherPivotAdmitted D M u x ⟨.principal,k,0,0⟩ := by
  intro I hI b
  let Q : ArmHigherPivotShape := ⟨.principal,k,0,0⟩
  let B := armHigherLocalPivot D M u x Q I b
  change B.cols.length=B.rows.length ∧ B.leading.det≠0
  have hc : B.cols=B.rows := by simp [B,Q,armHigherLocalPivot,armHigherPivotPeriods]
  have hn : B.rows.Nodup := by simpa [B,Q,armHigherLocalPivot,armHigherPivotPeriods] using (List.nodup_range : (List.range k).Nodup)
  refine ⟨congrArg List.length hc,?_⟩
  let digit := armHigherPrefixDigit D M u x (armHigherCellMid I)
  let A : Matrix (Fin B.rows.length) (Fin B.rows.length) ℚ := fun i j =>
    if i=j then digit (B.rows.get i) false true else
      (digit (B.rows.get j) false false-digit (B.rows.get i) false false)/
        ((B.rows.get j:ℚ)-(B.rows.get i:ℚ))
  have hB : B.leading=(Polynomial.X:Polynomial ℚ) • 1+A.map Polynomial.C := by
    funext i j
    have hget : B.cols.getD j.val 0=B.rows.get j := by
      rw [hc]
      exact List.getD_eq_get B.rows 0 j
    change armHigherPivotEntry D M u x Q I false (B.rows.get i) (B.cols.getD j.val 0)=_
    rw [hget]
    by_cases hij : i=j
    · subst j
      simp only [armHigherPivotEntry,if_pos rfl]
      simp [Q,A,digit,Matrix.smul_apply,Matrix.one_apply,Matrix.map,add_comm]
    · have hne : B.rows.get i≠B.rows.get j := fun h => hij (hn.injective_get h)
      simp only [armHigherPivotEntry,if_neg hne]
      simp [Q,A,digit,hij,Matrix.smul_apply,Matrix.one_apply,Matrix.map]
  rw [hB]
  have hl := Polynomial.leadingCoeff_det_X_one_add_C A
  intro hz
  rw [hz,Polynomial.leadingCoeff_zero] at hl
  exact zero_ne_one hl

#print axioms cl02PrincipalAdmission

end CatalanCore.Uniform.Content.Generic.UR
