module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartOrdinary
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarSource
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.LocalCoefficients

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanMeasure.Parametric

theorem quarticFamily_coeff (c : Fin 5 → ℂ[X]) (z : ℂ) (i : Fin 5) :
    (Fields.Sheets.quarticFamily c z).coeff i=(c i).eval z := by
  fin_cases i <;> simp [Fields.Sheets.quarticFamily]

theorem physical_source_row {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x : ℂ) (i : Fin 5) :
    hornerPolynomial ((Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
      (d.v 0) (d.v 1) (d.v 2) (d.v 3)).getD i [])=
      Fields.Sheets.physicalCoefficients d i := by
  let cs := Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
    (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  change hornerPolynomial (cs.getD i [])=_
  apply Polynomial.funext
  intro z
  have he : Program.horner (scalarOperations bases x) z=
      fun row => (hornerPolynomial row).eval z := funext (scalar_horner bases x z)
  have hpoly : hornerPolynomial (cs.map (fun row => (hornerPolynomial row).eval z))=d.GPolynomial z := by
    apply Polynomial.funext
    intro y
    have hh := scalar_source_G d bases ha x z y
    change Program.horner (scalarOperations bases x) y
      (cs.map (Program.horner (scalarOperations bases x) z))=d.G y z at hh
    rw [he,scalar_horner] at hh
    exact hh
  have hh := congrArg (fun p : ℂ[X] => p.coeff i) hpoly
  rw [hornerPolynomial_coeff] at hh
  have hm : (cs.map (fun row => (hornerPolynomial row).eval z)).getD i 0=
      (hornerPolynomial (cs.getD i [])).eval z := by
    simpa only [hornerPolynomial,Polynomial.eval_zero] using
      (List.getD_map (l := cs) (d := []) (n := (i : ℕ)) (fun row => (hornerPolynomial row).eval z))
  rw [hm,← Fields.Sheets.physicalFamily_eq,quarticFamily_coeff] at hh
  exact hh

#print axioms physical_source_row

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
