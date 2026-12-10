module

public import CatalanCore.Uniform.Root.G239.Curve.FiniteList

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

theorem range_eq_ofFn (n : ℕ) : List.range n=List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem columnsOf_ofFn {n : ℕ} (A : Fin n → Fin n → ℤ) :
    columnsOf n (List.ofFn (fun i => List.ofFn (A i))) =
      List.ofFn (fun j => List.ofFn (fun i => A i j)) := by
  simp only [columnsOf,range_eq_ofFn,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext i
  simp

theorem matrixProduct_ofFn {n : ℕ} (A B : Fin n → Fin n → ℤ) :
    matrixProduct (List.ofFn (fun i => List.ofFn (A i)))
      (List.ofFn (fun j => List.ofFn (fun k => B k j))) =
      List.ofFn (fun i => List.ofFn (fun j => ∑ k, A i k*B k j)) := by
  simp only [matrixProduct,List.map_ofFn,Function.comp_def,dot_ofFn]

theorem matrixList_eq_ofFn {n : ℕ} (a : List (List ℤ)) (ha : a.length=n)
    (hrows : ∀ row ∈ a, row.length=n) :
    a=List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin n => (a[i.val]!)[j.val]!)) := by
  calc
    a=List.ofFn (fun i : Fin n => a[i.val]!) := (ofFn_getElemBang a ha).symm
    _=_ := by
      apply congrArg List.ofFn
      funext i
      have hi : a[i.val]! ∈ a := by
        rw [getElem!_pos a i.val (by omega)]
        exact List.getElem_mem _
      exact (ofFn_getElemBang a[i.val]! (hrows _ hi)).symm

#print axioms columnsOf_ofFn
#print axioms matrixProduct_ofFn
#print axioms matrixList_eq_ofFn

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
