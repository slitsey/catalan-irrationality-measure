module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarLists

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial

theorem rowTaylor_quartic_values (c0 c1 c2 c3 c4 : List ℂ) (yw t : ℂ) :
    let a0 := (hornerPolynomial c0).eval t
    let a1 := (hornerPolynomial c1).eval t
    let a2 := (hornerPolynomial c2).eval t
    let a3 := (hornerPolynomial c3).eval t
    let a4 := (hornerPolynomial c4).eval t
    (rowTaylor 0 yw [c0,c1,c2,c3,c4] 0).eval t=a0+a1*yw+a2*yw^2+a3*yw^3+a4*yw^4 ∧
    (rowTaylor 1 yw [c0,c1,c2,c3,c4] 0).eval t=a1+2*a2*yw+3*a3*yw^2+4*a4*yw^3 ∧
    (rowTaylor 2 yw [c0,c1,c2,c3,c4] 0).eval t=a2+3*a3*yw+6*a4*yw^2 ∧
    (rowTaylor 3 yw [c0,c1,c2,c3,c4] 0).eval t=a3+4*a4*yw ∧
    (rowTaylor 4 yw [c0,c1,c2,c3,c4] 0).eval t=a4 := by
  norm_num [rowTaylor,eval_add,eval_mul,eval_C,Nat.choose]
  all_goals repeat' constructor
  all_goals ring

theorem scalar_yTaylor_identity (bases : Powers) (x t yw v : ℂ)
    (c0 c1 c2 c3 c4 : List ℂ) :
    Program.horner (scalarOperations bases x) (yw+v)
      ([c0,c1,c2,c3,c4].map (Program.horner (scalarOperations bases x) t))=
    (rowTaylor 0 yw [c0,c1,c2,c3,c4] 0).eval t+
      v*(rowTaylor 1 yw [c0,c1,c2,c3,c4] 0).eval t+
      v^2*(rowTaylor 2 yw [c0,c1,c2,c3,c4] 0).eval t+
      v^3*(rowTaylor 3 yw [c0,c1,c2,c3,c4] 0).eval t+
      v^4*(rowTaylor 4 yw [c0,c1,c2,c3,c4] 0).eval t := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := rowTaylor_quartic_values c0 c1 c2 c3 c4 yw t
  rw [h0,h1,h2,h3,h4]
  simp only [List.map_cons,List.map_nil,Program.horner,scalar_horner,scalar_integer]
  simp only [hornerPolynomial,eval_add,eval_mul,eval_C,eval_X,eval_zero]
  ring

#print axioms scalar_yTaylor_identity
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
