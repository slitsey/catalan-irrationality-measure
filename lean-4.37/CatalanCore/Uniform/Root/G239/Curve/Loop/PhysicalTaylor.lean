module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarQuartic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarSource

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric

theorem scalar_source_five_rows {A : Type*} (o : Operations A) (d : NormalizedData A) (v0 v1 v2 v3 : A) :
    ∃ c0 c1 c2 c3 c4 : List A, Program.sourceCoefficients o d v0 v1 v2 v3=[c0,c1,c2,c3,c4] := by
  exact ⟨_,_,_,_,_,rfl⟩

theorem scalar_yTaylor_zero (bases : Powers) (x t yw : ℂ) (c0 c1 c2 c3 c4 : List ℂ) :
    (hornerPolynomial (Program.yTaylorCoefficients (scalarOperations bases x) 0 yw [c0,c1,c2,c3,c4] 0)).eval t=
      Program.horner (scalarOperations bases x) yw
        ([c0,c1,c2,c3,c4].map (Program.horner (scalarOperations bases x) t)) := by
  rw [scalar_yTaylor]
  have hh := scalar_yTaylor_identity bases x t yw 0 c0 c1 c2 c3 c4
  simpa only [add_zero,zero_mul,zero_pow (by decide : (1:ℕ)≠0),
    zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),zero_pow (by decide : (4:ℕ)≠0)] using hh.symm

theorem scalar_yTaylor_one (bases : Powers) (x t yw : ℂ) (c0 c1 c2 c3 c4 : List ℂ) :
    (hornerPolynomial (Program.yTaylorCoefficients (scalarOperations bases x) 1 yw [c0,c1,c2,c3,c4] 0)).eval t=
      (hornerPolynomial ([c0,c1,c2,c3,c4].map (Program.horner (scalarOperations bases x) t))).derivative.eval yw := by
  rw [scalar_yTaylor,(rowTaylor_quartic_values c0 c1 c2 c3 c4 yw t).2.1]
  simp only [List.map_cons,List.map_nil,scalar_horner,hornerPolynomial,derivative_add,derivative_C,
    derivative_mul,derivative_X,eval_add,eval_mul,eval_C,eval_X,eval_zero,eval_one,
    derivative_zero,zero_add,zero_mul,one_mul,mul_one]
  ring

theorem physical_yTaylor_zero {P : Parameters} (d : AlgebraicData P) (bases : Powers) (ha : bases.a=2)
    (x yw t : ℂ) :
    (hornerPolynomial (Program.yTaylorCoefficients (scalarOperations bases x) 0 yw
      (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)) 0)).eval t=d.G yw t := by
  obtain ⟨c0,c1,c2,c3,c4,hcs⟩ := scalar_source_five_rows (scalarOperations bases x) (algebraicNormalized P)
    (d.v 0:ℂ) (d.v 1:ℂ) (d.v 2:ℂ) (d.v 3:ℂ)
  rw [hcs,scalar_yTaylor_zero]
  have hh := scalar_source_G d bases ha x t yw
  rw [hcs] at hh
  exact hh

theorem physical_yTaylor_one {P : Parameters} (d : AlgebraicData P) (bases : Powers) (ha : bases.a=2)
    (x yw t : ℂ) :
    (hornerPolynomial (Program.yTaylorCoefficients (scalarOperations bases x) 1 yw
      (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)) 0)).eval t=d.Gy yw t := by
  obtain ⟨c0,c1,c2,c3,c4,hcs⟩ := scalar_source_five_rows (scalarOperations bases x) (algebraicNormalized P)
    (d.v 0:ℂ) (d.v 1:ℂ) (d.v 2:ℂ) (d.v 3:ℂ)
  have hp : hornerPolynomial ([c0,c1,c2,c3,c4].map (Program.horner (scalarOperations bases x) t))=d.GPolynomial t := by
    apply Polynomial.funext
    intro y
    have hh := scalar_source_G d bases ha x t y
    rw [hcs,scalar_horner] at hh
    exact hh
  rw [hcs,scalar_yTaylor_one,hp]
  rfl

#print axioms physical_yTaylor_zero
#print axioms physical_yTaylor_one
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
