module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.NodeTaylor

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial

theorem intAdd_polynomial (p q : List ℤ) :
    hornerPolynomial (intAdd p q)=hornerPolynomial p+hornerPolynomial q := by
  induction p generalizing q with
  | nil => simp [intAdd,hornerPolynomial]
  | cons a p ih =>
    cases q with
    | nil => simp [intAdd,hornerPolynomial]
    | cons b q => simp only [intAdd,hornerPolynomial,ih,map_add]; ring

theorem intScale_polynomial (a : ℤ) (p : List ℤ) :
    hornerPolynomial (intScale a p)=C a*hornerPolynomial p := by
  induction p with
  | nil => simp [intScale,hornerPolynomial]
  | cons b p ih =>
    change C (a*b)+X*hornerPolynomial (intScale a p)=_
    rw [ih,map_mul]
    simp only [hornerPolynomial]
    ring

noncomputable def chebyshevCombination : List ℤ → ℤ → ℤ[X]
  | [], _ => 0
  | a::cs,j => C a*(Chebyshev.T ℤ j).comp (X-1)+chebyshevCombination cs (j+1)

theorem chebyshevPowerAux_spec (cs prev current acc : List ℤ) (j : ℤ)
    (hp : hornerPolynomial prev=(Chebyshev.T ℤ j).comp (X-1))
    (hc : hornerPolynomial current=(Chebyshev.T ℤ (j+1)).comp (X-1)) :
    hornerPolynomial (chebyshevPowerAux cs prev current acc)=
      hornerPolynomial acc+chebyshevCombination cs j := by
  induction cs generalizing prev current acc j with
  | nil => simp [chebyshevPowerAux,chebyshevCombination]
  | cons a cs ih =>
    have hn : hornerPolynomial
        (intAdd (intAdd (intScale (-2) current) (0::intScale 2 current)) (intScale (-1) prev))=
        (Chebyshev.T ℤ (j+1+1)).comp (X-1) := by
      rw [intAdd_polynomial,intAdd_polynomial,intScale_polynomial,intScale_polynomial]
      simp only [hornerPolynomial,intScale_polynomial,map_zero,zero_add,hp,hc]
      rw [show j+1+1=j+2 by ring,Chebyshev.T_add_two]
      norm_num [sub_comp,mul_comp,X_comp]
      <;> ring
    simp only [chebyshevPowerAux]
    rw [ih current _ _ (j+1) hc hn,intAdd_polynomial,intScale_polynomial]
    simp only [chebyshevCombination,hp]
    ring

theorem chebyshevPower_spec (cs : List ℤ) :
    hornerPolynomial (chebyshevPower cs)=chebyshevCombination cs 0 := by
  have hh := chebyshevPowerAux_spec cs [1] [-1,1] [] 0
    (by simp [hornerPolynomial,Chebyshev.T_zero])
    (by simp [hornerPolynomial,Chebyshev.T_one]; ring)
  simpa only [chebyshevPower,hornerPolynomial,zero_add] using hh

#print axioms chebyshevPower_spec
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
