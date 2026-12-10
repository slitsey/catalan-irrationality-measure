module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1.Endpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1
open SolveAux CoverAux Band Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxHeartbeats 2000000
theorem poleCount_eq : Rows.row1Design.poleCount=3 := by decide +kernel
noncomputable def poleIndex (j : Fin 3) : Fin Rows.row1Design.poleCount := Fin.cast poleCount_eq.symm j
theorem pole_order (j : Fin 3) : (helperGeometryData Rows.row1Design (poleIndex j)).1=1 := by
  revert j
  decide +kernel
theorem poleOffset_injective : Function.Injective (fun j : Fin Rows.row1Design.poleCount => (Rows.row1Design.pole j).offset) := by
  intro j l h
  have hh : ∀ a b : Fin 3,(Rows.row1Design.pole (poleIndex a)).offset=(Rows.row1Design.pole (poleIndex b)).offset → a=b := by
    decide +kernel
  have he := hh (Fin.cast poleCount_eq j) (Fin.cast poleCount_eq l) (by simpa [poleIndex] using h)
  exact Fin.ext (congrArg (fun i : Fin 3 => i.val) he)
noncomputable def poleHelperEquiv : Helper Rows.row1Design ≃ Fin 3 where
  toFun h := Fin.cast poleCount_eq h.1
  invFun j := ⟨poleIndex j,⟨⟨0,by rw [pole_order]; decide⟩,by
    intro l hlt hoff
    have he := poleOffset_injective hoff
    subst l
    exact (lt_irrefl _ hlt).elim⟩⟩
  left_inv h := by
    have hj : poleIndex (Fin.cast poleCount_eq h.1)=h.1 := Fin.ext rfl
    apply keptHelper_unique Rows.row1Design _ h
    · exact congrArg (fun j => (Rows.row1Design.pole j).offset) hj
    · exact congrArg (fun j => (Rows.row1Design.pole j).headRate) hj
    · exact congrArg (fun j => (Rows.row1Design.pole j).head) hj
    · have hs := h.2.val.isLt
      have ho : (helperGeometryData Rows.row1Design h.1).1=1 := by
        simpa only [hj] using pole_order (Fin.cast poleCount_eq h.1)
      have hs1 : h.2.val.val<1 := by simpa only [ho] using hs
      change 0=h.2.val.val
      omega
  right_inv j := Fin.ext rfl

noncomputable def helperIndex : Helper Rows.row1Design ≃ Fin 3 :=
  poleHelperEquiv.trans (Equiv.swap 1 2)

theorem endpoint_heads (h : Helper Rows.row1Design) (x : Fin n → ℝ) :
    ((endpoint helperIndex).points ((endpoint helperIndex).heads (helperIndex h))).q.eval x =
      -((Rows.row1Design.pole h.1).headRate : ℝ) := by
  have he : ∀ j : Fin 3,((endpoint helperIndex).points
      ((endpoint helperIndex).heads ((Equiv.swap (1 : Fin 3) 2) j))).q =
      .const (-(Rows.row1Design.pole (poleIndex j)).headRate) := by
    have ht : ∀ j : Fin 3,(Rows.row1Design.pole (poleIndex j)).headRate =
        (![0,13/180,12/91] : Fin 3 → ℚ) j := by decide +kernel
    intro j
    fin_cases j <;> change Expr.const _ = Expr.const _ <;> rw [ht] <;> congr 1 <;> norm_num
  have hj : poleIndex (Fin.cast poleCount_eq h.1) = h.1 := Fin.ext rfl
  have hh := congrArg (fun e : Scalar n => e.eval x) (he (Fin.cast poleCount_eq h.1))
  change ((endpoint helperIndex).points ((endpoint helperIndex).heads
      ((Equiv.swap (1 : Fin 3) 2) (Fin.cast poleCount_eq h.1)))).q.eval x = _
  rw [hj] at hh
  simpa only [Scalar.eval,Expr.value,Rat.cast_neg] using hh
#print axioms helperIndex
#print axioms endpoint_heads
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Row1
