module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Scale
public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem Powers.value_add (bases x y : Powers) :
    (x.add y).value bases=x.value bases*y.value bases := by
  simp only [Powers.value,Powers.add,pow_add]
  ring

theorem Powers.value_sub_mul (bases x y : Powers) (h : y.LE x) :
    (x.sub y).value bases*y.value bases=x.value bases := by
  have he : (x.sub y).add y=x := by
    cases x; cases y
    simp only [Powers.LE] at h
    simp only [Powers.sub,Powers.add]
    congr <;> omega
  calc
    _ = ((x.sub y).add y).value bases := (Powers.value_add bases _ _).symm
    _ = _ := congrArg (fun q : Powers => q.value bases) he

theorem Powers.le_join_left (x y : Powers) : x.LE (x.join y) := by
  exact ⟨Nat.le_max_left _ _,Nat.le_max_left _ _,Nat.le_max_left _ _,Nat.le_max_left _ _⟩
theorem Powers.le_join_right (x y : Powers) : y.LE (x.join y) := by
  exact ⟨Nat.le_max_right _ _,Nat.le_max_right _ _,Nat.le_max_right _ _,Nat.le_max_right _ _⟩

theorem Powers.value_pos (bases x : Powers)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d) :
    0<x.value bases := by unfold Powers.value; positivity

#print axioms Powers.value_sub_mul
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
