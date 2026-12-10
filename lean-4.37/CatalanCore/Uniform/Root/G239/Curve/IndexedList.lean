module

public import CatalanCore.Uniform.Root.G239.Curve.FiniteList

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

theorem zip_range_map_eq_ofFn {α β : Type*} [Inhabited α] {n : ℕ}
    (xs : List α) (hlen : xs.length=n) (f : ℕ → α → β) :
    ((List.range n).zip xs).map (fun p => f p.1 p.2) =
      List.ofFn (fun j : Fin n => f j.val xs[j.val]!) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hi'
    have hin : i<n := by simpa [hlen] using hi
    simp only [List.getElem_map,List.getElem_zip,List.getElem_range,List.getElem_ofFn]
    congr 1
    exact (getElem!_pos xs i (by omega)).symm

#print axioms zip_range_map_eq_ofFn

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
