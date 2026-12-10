module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerMatrix

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

theorem index_ofFn {α : Type*} [Inhabited α] {n : ℕ}
    (f : Fin n → α) (i : Fin n) : (List.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos (List.ofFn f) i.val (by simpa using i.isLt)]
  rw [List.getElem_ofFn]

theorem jacobianColumns_entry {n : ℕ} (delta : ℤ) (b : List Bounds) (m : List ℤ)
    (i j : Fin n) :
    ((jacobianColumns n delta b m)[j.val]!)[i.val]! =
      ((b[n+(n+1)*i.val+(j.val+1)]!).1-delta*m[n+(n+1)*i.val+(j.val+1)]!,
       (b[n+(n+1)*i.val+(j.val+1)]!).2+delta*m[n+(n+1)*i.val+(j.val+1)]!) := by
  simp only [jacobianColumns,range_eq_ofFn,List.map_ofFn,Function.comp_def,index_ofFn]

theorem parameterColumn_entry {n : ℕ} (b : List Bounds) (i : Fin n) :
    (parameterColumn n b)[i.val]! = b[n+(n+1)*i.val]! := by
  simp only [parameterColumn,range_eq_ofFn,List.map_ofFn,Function.comp_def,index_ofFn]

#print axioms jacobianColumns_entry
#print axioms parameterColumn_entry

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
