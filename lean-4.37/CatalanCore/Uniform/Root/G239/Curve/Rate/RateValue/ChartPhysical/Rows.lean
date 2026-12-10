module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartProgram
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def chartDegree (k : Fin 4) : ℕ := if k=0 ∨ k=2 then 10 else 9

def chartMark {A : Type*} (o : Operations A) (d : NormalizedData A) (k : Fin 4) : A :=
  if k=0 then o.neg d.a1 else if k=1 then o.neg (o.add (o.add (o.integer 1) d.b1) d.b2) else o.integer 0

def chartRows {A : Type*} (o : Operations A) (d : NormalizedData A) (cs : List (List A)) (k : Fin 4) : List (List A) :=
  if k=3 then corrected o d cs else ordinary o cs (chartMark o d k) (chartDegree k)

theorem chartRows_length {A : Type*} (o : Operations A) (d : NormalizedData A) (cs : List (List A)) (k : Fin 4) :
    (chartRows o d cs k).length=5 := by
  by_cases hk : k=3
  · simp only [chartRows,hk,ite_true,corrected,List.length_map,List.length_range]
  · simp only [chartRows,hk,ite_false,ordinary,List.length_map,List.length_range]

theorem chartRows_row_length {A : Type*} (o : Operations A) (d : NormalizedData A) (cs : List (List A))
    (k : Fin 4) (row : List A) (hrow : row ∈ chartRows o d cs k) : row.length≤chartDegree k+1 := by
  by_cases hk : k=3
  · subst k
    simp only [chartRows,ite_true,corrected,List.mem_map] at hrow
    obtain ⟨j,_,rfl⟩ := hrow
    change (List.take 10 _).length≤10
    rw [List.length_take]
    exact Nat.min_le_left _ _
  · simp only [chartRows,hk,ite_false,ordinary,List.mem_map] at hrow
    obtain ⟨j,_,rfl⟩ := hrow
    rw [List.length_take]
    exact Nat.min_le_left _ _

#print axioms chartRows_row_length
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source