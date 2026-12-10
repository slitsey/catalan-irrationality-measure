module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanks.NamedCounts
public import CatalanCore.Uniform.Root.G239.Curve.QuarticSturm

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
open Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Root.G239.Curve AlgebraicData

 theorem physical_monic_complex_eval {P : Parameters} (d : AlgebraicData P) (x : ℝ) (z : ℂ)
    (h0 : x≠0) (h1 : x≠1) (hm : x≠-1) :
    d.G z x=((x^3*(x-1)^3*(x+1):ℝ):ℂ)*
      (z^4+(monicB P x:ℂ)*z^3+(d.monicC x:ℂ)*z^2+(d.monicD x:ℂ)*z+(d.monicE x:ℂ)) := by
  have hc0 : (x:ℂ)≠0 := by exact_mod_cast h0
  have hc1 : (x:ℂ)-1≠0 := by exact_mod_cast sub_ne_zero.mpr h1
  have hcp : (x:ℂ)+1≠0 := by exact_mod_cast (show x+1≠0 by intro h; apply hm; linarith)
  simp only [G,GPolynomial,monicB,monicC,monicD,monicE,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,N2Real,N3Real,N4Real,N2,N3,N4]
  push_cast
  field_simp [hc0,hc1,hcp]
  <;> ring

 theorem physical_monic_complex_derivative {P : Parameters} (d : AlgebraicData P) (x : ℝ) (z : ℂ)
    (h0 : x≠0) (h1 : x≠1) (hm : x≠-1) :
    d.Gy z x=((x^3*(x-1)^3*(x+1):ℝ):ℂ)*
      (4*z^3+3*(monicB P x:ℂ)*z^2+2*(d.monicC x:ℂ)*z+(d.monicD x:ℂ)) := by
  let a : ℂ := ((x^3*(x-1)^3*(x+1):ℝ):ℂ)
  let p : ℂ[X] := quarticP (monicB P x:ℂ) (d.monicC x:ℂ) (d.monicD x:ℂ) (d.monicE x:ℂ)
  have hf : (fun y => d.G y x)=(fun y => a*p.eval y) := by
    funext y
    simpa only [p,a,quarticP,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C] using physical_monic_complex_eval d x y h0 h1 hm
  have hh := ((p.hasDerivAt z).const_mul a).deriv
  change deriv (fun y => a*p.eval y) z=a*p.derivative.eval z at hh
  rw [← hf] at hh
  have hleft := ((d.GPolynomial x).hasDerivAt z).deriv
  change deriv (fun y => d.G y x) z=d.Gy z x at hleft
  rw [hleft] at hh
  simpa [a,p,quarticP_derivative,quarticP₁] using hh

#print axioms physical_monic_complex_derivative
end CatalanCore.Uniform.Root.G239.Curve.GeometryCountsRanksProof
