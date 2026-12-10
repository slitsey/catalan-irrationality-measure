module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.ScalarQuadratic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PhysicalTaylor

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric

theorem physical_quadratic_identity {P : Parameters} (d : AlgebraicData P) (hnodes : d.Nodes)
    (bases : Powers) (ha : bases.a=2) (a b δ u : ℂ) :
    let o := scalarOperations bases δ
    let cs := Program.sourceCoefficients o (algebraicNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
    let t := d.w+δ*quadraticFactor o a b d.w
    d.G (d.yw+δ*u) t=δ^2*Program.horner o u (quadraticTransformed o cs a b d.w d.yw) := by
  obtain ⟨_,_,_,hG,hGy,hGt⟩ := hnodes
  let o := scalarOperations bases δ
  let cs := Program.sourceCoefficients o (algebraicNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  let q0 := Program.yTaylorCoefficients o 0 d.yw cs 0
  let q1 := Program.yTaylorCoefficients o 1 d.yw cs 0
  let t := d.w+δ*quadraticFactor o a b d.w
  have hq0 (z : ℂ) : (hornerPolynomial q0).eval z=d.G d.yw z :=
    physical_yTaylor_zero d bases ha δ d.yw z
  have hq1 (z : ℂ) : (hornerPolynomial q1).eval z=d.Gy d.yw z :=
    physical_yTaylor_one d bases ha δ d.yw z
  have h0 : (hornerPolynomial q0).eval d.w=0 := (hq0 d.w).trans hG
  have h1 : (hornerPolynomial q1).eval d.w=0 := (hq1 d.w).trans hGy
  have hf : (fun z : ℂ => (hornerPolynomial q0).eval z)=fun z => d.G d.yw z := funext hq0
  have hd : (hornerPolynomial q0).derivative.eval d.w=0 := by
    have hh := ((hornerPolynomial q0).hasDerivAt d.w).deriv
    change deriv (fun z : ℂ => (hornerPolynomial q0).eval z) d.w=(hornerPolynomial q0).derivative.eval d.w at hh
    rw [hf] at hh
    exact hh.symm.trans hGt
  obtain ⟨c0,c1,c2,c3,c4,hcs⟩ := scalar_source_five_rows o (algebraicNormalized P)
    (d.v 0:ℂ) (d.v 1:ℂ) (d.v 2:ℂ) (d.v 3:ℂ)
  change cs=[c0,c1,c2,c3,c4] at hcs
  have h0' : (hornerPolynomial (Program.yTaylorCoefficients o 0 d.yw [c0,c1,c2,c3,c4] 0)).eval d.w=0 := by
    simpa only [q0,hcs] using h0
  have hd' : (hornerPolynomial (Program.yTaylorCoefficients o 0 d.yw [c0,c1,c2,c3,c4] 0)).derivative.eval d.w=0 := by
    simpa only [q0,hcs] using hd
  have h1' : (hornerPolynomial (Program.yTaylorCoefficients o 1 d.yw [c0,c1,c2,c3,c4] 0)).eval d.w=0 := by
    simpa only [q1,hcs] using h1
  have ht := scalar_quadratic_identity bases a b δ d.w d.yw u c0 c1 c2 c3 c4 h0' hd' h1'
  have hs := scalar_source_G d bases ha δ t (d.yw+δ*u)
  change Program.horner o (d.yw+δ*u) (cs.map (Program.horner o t))=d.G (d.yw+δ*u) t at hs
  rw [hcs] at hs
  change d.G (d.yw+δ*u) t=δ^2*Program.horner o u (quadraticTransformed o cs a b d.w d.yw)
  rw [hcs]
  exact hs.symm.trans ht

#print axioms physical_quadratic_identity
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
