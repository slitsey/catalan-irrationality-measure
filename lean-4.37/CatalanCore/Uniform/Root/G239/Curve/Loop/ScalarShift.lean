module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarLists

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem list_of_length_five {A : Type*} (cs : List A) (h : cs.length=5) :
    ∃ a b c d e, cs=[a,b,c,d,e] := by
  obtain ⟨a,tail,ha,htail⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,c,d,e,he⟩ := List.length_eq_four.mp htail
  exact ⟨a,b,c,d,e,by rw [← ha,he]⟩

theorem scalar_shifted_horner (bases : Powers) (x U v : ℂ) (cs : List ℂ) (hlen : cs.length=5) :
    let o := scalarOperations bases x
    let sh := Program.shiftedQuartic o cs U
    let z := o.integer 0
    Program.horner o (U+v) cs=sh.getD 0 z+sh.getD 1 z*v+sh.getD 2 z*v^2+sh.getD 3 z*v^3+sh.getD 4 z*v^4 := by
  obtain ⟨c0,c1,c2,c3,c4,rfl⟩ := list_of_length_five cs hlen
  norm_num [Program.shiftedQuartic,Program.horner,scalarOperations,Operations.integer,Operations.pow,
    Powers.value,GaussianInt.toComplex_def']
  <;> ring

#print axioms scalar_shifted_horner
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
