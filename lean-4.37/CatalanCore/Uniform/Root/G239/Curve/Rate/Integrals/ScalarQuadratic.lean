module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarQuartic
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticProgram

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial

theorem scalar_quadratic_identity (bases : Powers) (a b δ w yw u : ℂ)
    (c0 c1 c2 c3 c4 : List ℂ)
    (h0 : (hornerPolynomial (Program.yTaylorCoefficients (scalarOperations bases δ) 0 yw [c0,c1,c2,c3,c4] 0)).eval w=0)
    (hd0 : (hornerPolynomial (Program.yTaylorCoefficients (scalarOperations bases δ) 0 yw [c0,c1,c2,c3,c4] 0)).derivative.eval w=0)
    (h1 : (hornerPolynomial (Program.yTaylorCoefficients (scalarOperations bases δ) 1 yw [c0,c1,c2,c3,c4] 0)).eval w=0) :
    let o := scalarOperations bases δ
    let t := w+δ*quadraticFactor o a b w
    Program.horner o (yw+δ*u) ([c0,c1,c2,c3,c4].map (Program.horner o t))=
      δ^2*Program.horner o u (quadraticTransformed o [c0,c1,c2,c3,c4] a b w yw) := by
  let o := scalarOperations bases δ
  let cs := [c0,c1,c2,c3,c4]
  let T := quadraticFactor o a b w
  let t := w+δ*T
  let q0 := Program.yTaylorCoefficients o 0 yw cs 0
  let q1 := Program.yTaylorCoefficients o 1 yw cs 0
  let q2 := Program.yTaylorCoefficients o 2 yw cs 0
  let q3 := Program.yTaylorCoefficients o 3 yw cs 0
  let q4 := Program.yTaylorCoefficients o 4 yw cs 0
  have he0 := horner_double_node t w δ T q0 h0 hd0 (by dsimp [t]; ring)
  have he1 := horner_single_node t w δ T q1 h1 (by dsimp [t]; ring)
  have hy := scalar_yTaylor_identity bases δ t yw (δ*u) c0 c1 c2 c3 c4
  rw [← scalar_yTaylor bases δ yw 0 cs 0,← scalar_yTaylor bases δ yw 1 cs 0,
    ← scalar_yTaylor bases δ yw 2 cs 0,← scalar_yTaylor bases δ yw 3 cs 0,
    ← scalar_yTaylor bases δ yw 4 cs 0] at hy
  change Program.horner o (yw+δ*u) (cs.map (Program.horner o t))=
    (hornerPolynomial q0).eval t+(δ*u)*(hornerPolynomial q1).eval t+
      (δ*u)^2*(hornerPolynomial q2).eval t+(δ*u)^3*(hornerPolynomial q3).eval t+
      (δ*u)^4*(hornerPolynomial q4).eval t at hy
  rw [he0,he1] at hy
  have hq : Program.horner o u (quadraticTransformed o cs a b w yw)=
      T^2*(CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.nodeTaylor t w q0).2.2+
      u*(T*((CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.nodeTaylor t w q1).2.1+(δ*T)*(CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.nodeTaylor t w q1).2.2))+
      u^2*(hornerPolynomial q2).eval t+u^3*δ*(hornerPolynomial q3).eval t+
      u^4*δ^2*(hornerPolynomial q4).eval t := by
    simp only [quadraticTransformed,List.map_cons,List.map_nil,Program.horner]
    have hpow (a : ℂ) (n : ℕ) : o.pow a n=a^n := scalar_pow bases δ a n
    simp only [hpow]
    change T^2*(Program.nodeTaylor o t w q0).2.2+
      u*(T*((Program.nodeTaylor o t w q1).2.1+(δ*T)*(Program.nodeTaylor o t w q1).2.2)+
        u*(Program.horner o t q2+u*(δ*Program.horner o t q3+
          u*(δ^2*Program.horner o t q4+u*o.integer 0))))= _
    rw [scalar_nodeTaylor,scalar_nodeTaylor,scalar_horner,scalar_horner,scalar_horner,scalar_integer]
    ring
  change Program.horner o (yw+δ*u) (cs.map (Program.horner o t))=
    δ^2*Program.horner o u (quadraticTransformed o cs a b w yw)
  rw [hy,hq]
  ring

#print axioms scalar_quadratic_identity
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
