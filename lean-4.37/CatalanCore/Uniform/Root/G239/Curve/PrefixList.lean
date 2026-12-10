module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerColumns

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

theorem ofFn_prefix {α : Type*} [Inhabited α] {n : ℕ}
    (xs : List α) (hn : n≤xs.length) :
    List.ofFn (fun i : Fin n => xs[i.val]!)=xs.take n := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,Nat.min_eq_left hn]
  · intro i hi hi'
    have hin : i<n := by simpa only [List.length_ofFn] using hi
    simp only [List.getElem_ofFn,List.getElem_take]
    exact getElem!_pos xs i (lt_of_lt_of_le hin hn)

#print axioms ofFn_prefix

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
