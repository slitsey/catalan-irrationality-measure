module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.ShortPolynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.BetaFlatten
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Short
open Lowner.Integrals
set_option maxHeartbeats 2000000

def beta4 (a h : ℚ) : Polynomial :=
  let m := a+h/2
  let d := h/4
  let b0 := 10*(m^2+2*d^2)-20*(m^3+6*m*d^2)+15*(m^4+12*m^2*d^2+6*d^4)-4*(m^5+20*m^3*d^2+30*m*d^4)
  let b1 := 10*(2*m*d)-20*(3*m^2*d+3*d^3)+15*(4*m^3*d+12*m*d^3)-4*(5*m^4*d+30*m^2*d^3+10*d^5)
  let b2 := 10*d^2-20*(3*m*d^2)+15*(6*m^2*d^2+4*d^4)-4*(10*m^3*d^2+20*m*d^4)
  let b3 := -20*d^3+15*(4*m*d^3)-4*(10*m^2*d^3+5*d^5)
  let b4 := 15*d^4-4*(5*m*d^4)
  let b5 := -4*d^5
  ⟨[(b5,0),(b4,0),(b3,0),(b2,0),(b1,0),(b0,0),(b1,0),(b2,0),(b3,0),(b4,0),(b5,0)],5⟩
def tip4 (a h : ℚ) : Polynomial :=
  let m := a+h/2
  let d := h/4
  let b0 := 10-20*m+15*(m^2+2*d^2)-4*(m^3+6*m*d^2)
  let b1 := -20*d+30*m*d-4*(3*m^2*d+3*d^3)
  let b2 := 15*d^2-12*m*d^2
  let b3 := -4*d^3
  ⟨[(b3,0),(b2,0),(b1,0),(b0,0),(b1,0),(b2,0),(b3,0)],3⟩
def endpoint4 (a h : ℚ) : Polynomial :=
  ⟨[(h,0),(1+4*(a+h/2),0),(h,0)],1⟩

theorem beta4_eval (a h : ℚ) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4) :
    (beta4 a h).eval u=(betaTime 4 t : ℂ) := by
  have hb : (betaTime 4 t : ℂ)=10*(t : ℂ)^2-20*(t : ℂ)^3+15*(t : ℂ)^4-4*(t : ℂ)^5 := by
    simp [betaTime]
    <;> push_cast <;> ring
  rw [hb,he]
  simp only [beta4,Polynomial.eval,horner,Coefficients.normalizer,Rat.cast_zero,zero_mul,add_zero]
  push_cast
  field_simp [hu]
  <;> ring

theorem tip4_eval (a h : ℚ) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4) :
    (tip4 a h).eval u=(betaTipFactor 4 t : ℂ) := by
  have hb : (betaTipFactor 4 t : ℂ)=10-20*(t : ℂ)+15*(t : ℂ)^2-4*(t : ℂ)^3 := by
    simp [betaTipFactor]
    <;> push_cast <;> ring
  rw [hb,he]
  simp only [tip4,Polynomial.eval,horner,Coefficients.normalizer,Rat.cast_zero,zero_mul,add_zero]
  push_cast
  field_simp [hu]
  <;> ring

theorem endpoint4_eval (a h : ℚ) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4) :
    (endpoint4 a h).eval u=FiniteFactors.endpointFactor 4 t := by
  simp only [endpoint4,Polynomial.eval,horner,Coefficients.normalizer,Rat.cast_zero,zero_mul,add_zero,
    FiniteFactors.endpointFactor]
  push_cast
  rw [he]
  field_simp [hu]
  <;> ring

#print axioms beta4_eval
#print axioms tip4_eval
#print axioms endpoint4_eval
end CatalanCore.Uniform.Decay.Machine.Direct.Short
