module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryChecks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Numbers.Box

def geometryEqualCheck (g h : GeometryFormat) : Bool :=
  decide (g.heads=h.heads ∧ g.e=h.e ∧ g.oldBand=h.oldBand ∧
    g.openedProbe=h.openedProbe ∧ g.selectedRight=h.selectedRight ∧
    g.halfOrder=h.halfOrder ∧ g.rho=h.rho)

theorem geometryEqualCheck_sound (g h : GeometryFormat) (hc : geometryEqualCheck g h=true) : g=h := by
  have hh := of_decide_eq_true hc
  cases g
  cases h
  simp only [geometryEqualCheck,decide_eq_true_eq] at hc
  rcases hc with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  subst_vars
  rfl

theorem geometryFamily_heq {g h : GeometryFormat} (hh : g=h) :
    HEq (geometryFamily g) (geometryFamily h) := by
  cases hh
  rfl

theorem receipt_of_eq {α : Type} {a b : α} (h : a=b) (check : α → Bool)
    (hc : check b=true) : check a=true := by
  rw [h]
  exact hc

#print axioms geometryEqualCheck_sound
#print axioms geometryFamily_heq
#print axioms receipt_of_eq
end CatalanCore.Uniform.Decay.Machine.Direct
