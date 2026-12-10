module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarSource
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanMeasure.Parametric

theorem chart_actual_values {P : Parameters} (d : AlgebraicData P) (i : Fin 4) (fallback : ℂ) :
    (List.ofFn (fun j : Fin 4 => (d.v j : ℂ))).getD i fallback=(d.v i : ℂ) := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_ofFn]

theorem chart_source_length {A : Type*} (o : Operations A) (d : NormalizedData A) (v0 v1 v2 v3 : A) :
    (Program.sourceCoefficients o d v0 v1 v2 v3).length=5 := by
  simp only [Program.sourceCoefficients,List.length_map,List.length_cons,List.length_nil]

theorem scalar_actual_source_G {P : Parameters} (d : AlgebraicData P) (bases : Powers) (ha : bases.a=2)
    (x z y : ℂ) :
    Program.horner (scalarOperations bases x) y
      ((Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        ((List.ofFn (fun j : Fin 4 => (d.v j : ℂ))).getD 0 0)
        ((List.ofFn (fun j : Fin 4 => (d.v j : ℂ))).getD 1 0)
        ((List.ofFn (fun j : Fin 4 => (d.v j : ℂ))).getD 2 0)
        ((List.ofFn (fun j : Fin 4 => (d.v j : ℂ))).getD 3 0)).map
          (fun row => (hornerPolynomial row).eval z))=d.G y z := by
  have h := scalar_source_G d bases ha x z y
  have hm : Program.horner (scalarOperations bases x) z=(fun row => (hornerPolynomial row).eval z) :=
    funext (scalar_horner bases x z)
  rw [hm] at h
  simpa [List.getD,List.getElem?_ofFn] using h

#print axioms scalar_actual_source_G
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source