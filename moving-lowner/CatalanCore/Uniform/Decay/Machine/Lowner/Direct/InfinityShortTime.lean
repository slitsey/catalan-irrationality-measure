module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteShortTime
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.ShortDisks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Short
open Lowner.Integrals
set_option maxHeartbeats 1000000

def time (a h : ℚ) : Polynomial := ⟨[(h/4,0),(a+h/2,0),(h/4,0)],1⟩
def beta2 (a h : ℚ) : Polynomial :=
  let m:=a+h/2
  let d:=h/4
  let b0:=3*(m^2+2*d^2)-2*(m^3+6*m*d^2)
  let b1:=6*m*d-6*m^2*d-6*d^3
  let b2:=3*d^2-6*m*d^2
  let b3:= -2*d^3
  ⟨[(b3,0),(b2,0),(b1,0),(b0,0),(b1,0),(b2,0),(b3,0)],3⟩
def tip2 (a h : ℚ) : Polynomial :=
  ⟨[(-h/2,0),(3-2*(a+h/2),0),(-h/2,0)],1⟩

theorem time_eval (a h : ℚ) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    (time a h).eval u=(t:ℂ) := by
  rw [he]
  simp only [time,Polynomial.eval,horner,Coefficients.normalizer,Rat.cast_zero,zero_mul,add_zero]
  push_cast
  field_simp [hu]
  <;> ring

theorem beta2_eval (a h : ℚ) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    (beta2 a h).eval u=(betaTime 2 t:ℂ) := by
  have hb : (betaTime 2 t:ℂ)=3*(t:ℂ)^2-2*(t:ℂ)^3 := by
    simp [betaTime]
    <;> push_cast <;> ring
  rw [hb,he]
  simp only [beta2,Polynomial.eval,horner,Coefficients.normalizer,Rat.cast_zero,zero_mul,add_zero]
  push_cast
  field_simp [hu]
  <;> ring

theorem tip2_eval (a h : ℚ) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    (tip2 a h).eval u=(betaTipFactor 2 t:ℂ) := by
  have hb : (betaTipFactor 2 t:ℂ)=3-2*(t:ℂ) := by
    simp [betaTipFactor]
    <;> push_cast <;> ring
  rw [hb,he]
  simp only [tip2,Polynomial.eval,horner,Coefficients.normalizer,Rat.cast_zero,zero_mul,add_zero]
  push_cast
  field_simp [hu]
  <;> ring

def den2 (a h : ℚ) : Polynomial := (beta2 a h).affine (1,0) (-1,0)

theorem den2_eval (a h : ℚ) (t : ℝ) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    (den2 a h).eval u=(1-betaTime 2 t:ℝ) := by
  unfold den2
  rw [Polynomial.affine_eval _ _ _ u (by simp [beta2]) hu,beta2_eval a h t u hu he]
  simp [Coefficients.normalizer,sub_eq_add_neg]

#print axioms beta2_eval
#print axioms tip2_eval
end CatalanCore.Uniform.Decay.Machine.Direct.Short

