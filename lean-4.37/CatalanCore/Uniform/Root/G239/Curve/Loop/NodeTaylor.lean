module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Polynomial

noncomputable def hornerPolynomial {R : Type*} [CommRing R] : List R → R[X]
  | [] => 0
  | c::cs => C c+X*hornerPolynomial cs

def nodeTaylor {R : Type*} [CommRing R] (t w : R) : List R → R×R×R
  | [] => (0,0,0)
  | c::cs =>
    let old := nodeTaylor t w cs
    (c+w*old.1,old.1+w*old.2.1,old.2.1+t*old.2.2)

/-- One Horner recurrence supplies the exact second divided difference, even at the node. -/
theorem nodeTaylor_spec {R : Type*} [CommRing R] (t w : R) (cs : List R) :
    (hornerPolynomial cs).eval w=(nodeTaylor t w cs).1 ∧
    (hornerPolynomial cs).derivative.eval w=(nodeTaylor t w cs).2.1 ∧
    (hornerPolynomial cs).eval t=(nodeTaylor t w cs).1+
      (t-w)*(nodeTaylor t w cs).2.1+(t-w)^2*(nodeTaylor t w cs).2.2 := by
  induction cs with
  | nil => simp [hornerPolynomial,nodeTaylor]
  | cons c cs ih =>
    obtain ⟨hw,hd,ht⟩ := ih
    constructor
    · simp only [hornerPolynomial,eval_add,eval_C,eval_mul,eval_X,nodeTaylor,hw]
    constructor
    · simp only [hornerPolynomial,derivative_add,derivative_C,derivative_mul,derivative_X,
        zero_add,eval_add,eval_mul,eval_one,one_mul,eval_X,hw,hd,nodeTaylor]
    · simp only [hornerPolynomial,eval_add,eval_C,eval_mul,eval_X,nodeTaylor,ht]
      ring

theorem horner_double_node {R : Type*} [CommRing R] (t w δ T : R) (cs : List R)
    (hnode : (hornerPolynomial cs).eval w=0)
    (hder : (hornerPolynomial cs).derivative.eval w=0) (hpath : t-w=δ*T) :
    (hornerPolynomial cs).eval t=δ^2*(T^2*(nodeTaylor t w cs).2.2) := by
  obtain ⟨hw,hd,ht⟩ := nodeTaylor_spec t w cs
  rw [← hw,← hd,hnode,hder,hpath] at ht
  simpa only [zero_add,mul_zero,add_zero,mul_pow,mul_assoc] using ht

theorem horner_single_node {R : Type*} [CommRing R] (t w δ T : R) (cs : List R)
    (hnode : (hornerPolynomial cs).eval w=0) (hpath : t-w=δ*T) :
    (hornerPolynomial cs).eval t=δ*(T*((nodeTaylor t w cs).2.1+
      (δ*T)*(nodeTaylor t w cs).2.2)) := by
  obtain ⟨hw,_,ht⟩ := nodeTaylor_spec t w cs
  rw [← hw,hnode,hpath] at ht
  rw [ht]
  ring

#print axioms nodeTaylor_spec
#print axioms horner_double_node
#print axioms horner_single_node
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
