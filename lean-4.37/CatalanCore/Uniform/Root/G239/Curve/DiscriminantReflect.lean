module
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDiscriminant
public import Mathlib.Algebra.Polynomial.Reverse
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open Polynomial

theorem reflect_power_weight {R : Type*} [CommSemiring R] (p : R[X])
    (F n : ℕ) (hp : p.natDegree≤F) :
    Polynomial.reflect (F*n) (p^n)=(Polynomial.reflect F p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpn : (p^n).natDegree≤F*n := by
      simpa only [Nat.mul_comm] using Polynomial.natDegree_pow_le_of_le n hp
    rw [pow_succ,Nat.mul_succ,Polynomial.reflect_mul (p^n) p
      hpn hp,ih,pow_succ]

theorem quarticDiscriminant_reflect {R : Type*} [CommRing R]
    (A B C₁ D E : R[X]) (hA : A.natDegree≤7) (hB : B.natDegree≤6)
    (hC : C₁.natDegree≤5) (hD : D.natDegree≤4) (hE : E.natDegree≤3) :
    Polynomial.reflect 30 (quarticDiscriminant A B C₁ D E)=
      quarticDiscriminant (Polynomial.reflect 7 A) (Polynomial.reflect 6 B)
        (Polynomial.reflect 5 C₁) (Polynomial.reflect 4 D) (Polynomial.reflect 3 E) := by
  have term00 : Polynomial.reflect 30 ((A^3)*((E^3)))=((Polynomial.reflect 7 A)^3)*(((Polynomial.reflect 3 E)^3)) := by
    rw [Polynomial.reflect_mul ((A^3)) ((E^3)) (Polynomial.natDegree_pow_le_of_le 3 hA) (Polynomial.natDegree_pow_le_of_le 3 hE)]
    rw [reflect_power_weight A 7 3 hA]
    rw [reflect_power_weight E 3 3 hE]
  have term01 : Polynomial.reflect 30 ((A^2)*(B*(D*((E^2)))))=((Polynomial.reflect 7 A)^2)*((Polynomial.reflect 6 B)*((Polynomial.reflect 4 D)*(((Polynomial.reflect 3 E)^2)))) := by
    rw [Polynomial.reflect_mul ((A^2)) (B*(D*((E^2)))) (Polynomial.natDegree_pow_le_of_le 2 hA) (Polynomial.natDegree_mul_le_of_le hB (Polynomial.natDegree_mul_le_of_le hD (Polynomial.natDegree_pow_le_of_le 2 hE)))]
    rw [reflect_power_weight A 7 2 hA]
    rw [Polynomial.reflect_mul (B) (D*((E^2))) hB (Polynomial.natDegree_mul_le_of_le hD (Polynomial.natDegree_pow_le_of_le 2 hE))]
    rw [Polynomial.reflect_mul (D) ((E^2)) hD (Polynomial.natDegree_pow_le_of_le 2 hE)]
    rw [reflect_power_weight E 3 2 hE]
  have term02 : Polynomial.reflect 30 ((A^2)*((C₁^2)*((E^2))))=((Polynomial.reflect 7 A)^2)*(((Polynomial.reflect 5 C₁)^2)*(((Polynomial.reflect 3 E)^2))) := by
    rw [Polynomial.reflect_mul ((A^2)) ((C₁^2)*((E^2))) (Polynomial.natDegree_pow_le_of_le 2 hA) (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hC) (Polynomial.natDegree_pow_le_of_le 2 hE))]
    rw [reflect_power_weight A 7 2 hA]
    rw [Polynomial.reflect_mul ((C₁^2)) ((E^2)) (Polynomial.natDegree_pow_le_of_le 2 hC) (Polynomial.natDegree_pow_le_of_le 2 hE)]
    rw [reflect_power_weight C₁ 5 2 hC]
    rw [reflect_power_weight E 3 2 hE]
  have term03 : Polynomial.reflect 30 ((A^2)*(C₁*((D^2)*(E))))=((Polynomial.reflect 7 A)^2)*((Polynomial.reflect 5 C₁)*(((Polynomial.reflect 4 D)^2)*((Polynomial.reflect 3 E)))) := by
    rw [Polynomial.reflect_mul ((A^2)) (C₁*((D^2)*(E))) (Polynomial.natDegree_pow_le_of_le 2 hA) (Polynomial.natDegree_mul_le_of_le hC (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hD) hE))]
    rw [reflect_power_weight A 7 2 hA]
    rw [Polynomial.reflect_mul (C₁) ((D^2)*(E)) hC (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hD) hE)]
    rw [Polynomial.reflect_mul ((D^2)) (E) (Polynomial.natDegree_pow_le_of_le 2 hD) hE]
    rw [reflect_power_weight D 4 2 hD]
    all_goals rfl
  have term04 : Polynomial.reflect 30 ((A^2)*((D^4)))=((Polynomial.reflect 7 A)^2)*(((Polynomial.reflect 4 D)^4)) := by
    rw [Polynomial.reflect_mul ((A^2)) ((D^4)) (Polynomial.natDegree_pow_le_of_le 2 hA) (Polynomial.natDegree_pow_le_of_le 4 hD)]
    rw [reflect_power_weight A 7 2 hA]
    rw [reflect_power_weight D 4 4 hD]
  have term05 : Polynomial.reflect 30 (A*((B^2)*(C₁*((E^2)))))=(Polynomial.reflect 7 A)*(((Polynomial.reflect 6 B)^2)*((Polynomial.reflect 5 C₁)*(((Polynomial.reflect 3 E)^2)))) := by
    rw [Polynomial.reflect_mul (A) ((B^2)*(C₁*((E^2)))) hA (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hB) (Polynomial.natDegree_mul_le_of_le hC (Polynomial.natDegree_pow_le_of_le 2 hE)))]
    rw [Polynomial.reflect_mul ((B^2)) (C₁*((E^2))) (Polynomial.natDegree_pow_le_of_le 2 hB) (Polynomial.natDegree_mul_le_of_le hC (Polynomial.natDegree_pow_le_of_le 2 hE))]
    rw [reflect_power_weight B 6 2 hB]
    rw [Polynomial.reflect_mul (C₁) ((E^2)) hC (Polynomial.natDegree_pow_le_of_le 2 hE)]
    rw [reflect_power_weight E 3 2 hE]
  have term06 : Polynomial.reflect 30 (A*((B^2)*((D^2)*(E))))=(Polynomial.reflect 7 A)*(((Polynomial.reflect 6 B)^2)*(((Polynomial.reflect 4 D)^2)*((Polynomial.reflect 3 E)))) := by
    rw [Polynomial.reflect_mul (A) ((B^2)*((D^2)*(E))) hA (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hB) (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hD) hE))]
    rw [Polynomial.reflect_mul ((B^2)) ((D^2)*(E)) (Polynomial.natDegree_pow_le_of_le 2 hB) (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hD) hE)]
    rw [reflect_power_weight B 6 2 hB]
    rw [Polynomial.reflect_mul ((D^2)) (E) (Polynomial.natDegree_pow_le_of_le 2 hD) hE]
    rw [reflect_power_weight D 4 2 hD]
    all_goals rfl
  have term07 : Polynomial.reflect 30 (A*(B*((C₁^2)*(D*(E)))))=(Polynomial.reflect 7 A)*((Polynomial.reflect 6 B)*(((Polynomial.reflect 5 C₁)^2)*((Polynomial.reflect 4 D)*((Polynomial.reflect 3 E))))) := by
    rw [Polynomial.reflect_mul (A) (B*((C₁^2)*(D*(E)))) hA (Polynomial.natDegree_mul_le_of_le hB (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hC) (Polynomial.natDegree_mul_le_of_le hD hE)))]
    rw [Polynomial.reflect_mul (B) ((C₁^2)*(D*(E))) hB (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hC) (Polynomial.natDegree_mul_le_of_le hD hE))]
    rw [Polynomial.reflect_mul ((C₁^2)) (D*(E)) (Polynomial.natDegree_pow_le_of_le 2 hC) (Polynomial.natDegree_mul_le_of_le hD hE)]
    rw [reflect_power_weight C₁ 5 2 hC]
    rw [Polynomial.reflect_mul (D) (E) hD hE]
    all_goals rfl
  have term08 : Polynomial.reflect 30 (A*(B*(C₁*((D^3)))))=(Polynomial.reflect 7 A)*((Polynomial.reflect 6 B)*((Polynomial.reflect 5 C₁)*(((Polynomial.reflect 4 D)^3)))) := by
    rw [Polynomial.reflect_mul (A) (B*(C₁*((D^3)))) hA (Polynomial.natDegree_mul_le_of_le hB (Polynomial.natDegree_mul_le_of_le hC (Polynomial.natDegree_pow_le_of_le 3 hD)))]
    rw [Polynomial.reflect_mul (B) (C₁*((D^3))) hB (Polynomial.natDegree_mul_le_of_le hC (Polynomial.natDegree_pow_le_of_le 3 hD))]
    rw [Polynomial.reflect_mul (C₁) ((D^3)) hC (Polynomial.natDegree_pow_le_of_le 3 hD)]
    rw [reflect_power_weight D 4 3 hD]
  have term09 : Polynomial.reflect 30 (A*((C₁^4)*(E)))=(Polynomial.reflect 7 A)*(((Polynomial.reflect 5 C₁)^4)*((Polynomial.reflect 3 E))) := by
    rw [Polynomial.reflect_mul (A) ((C₁^4)*(E)) hA (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 4 hC) hE)]
    rw [Polynomial.reflect_mul ((C₁^4)) (E) (Polynomial.natDegree_pow_le_of_le 4 hC) hE]
    rw [reflect_power_weight C₁ 5 4 hC]
    all_goals rfl
  have term10 : Polynomial.reflect 30 (A*((C₁^3)*((D^2))))=(Polynomial.reflect 7 A)*(((Polynomial.reflect 5 C₁)^3)*(((Polynomial.reflect 4 D)^2))) := by
    rw [Polynomial.reflect_mul (A) ((C₁^3)*((D^2))) hA (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 3 hC) (Polynomial.natDegree_pow_le_of_le 2 hD))]
    rw [Polynomial.reflect_mul ((C₁^3)) ((D^2)) (Polynomial.natDegree_pow_le_of_le 3 hC) (Polynomial.natDegree_pow_le_of_le 2 hD)]
    rw [reflect_power_weight C₁ 5 3 hC]
    rw [reflect_power_weight D 4 2 hD]
  have term11 : Polynomial.reflect 30 ((B^4)*((E^2)))=((Polynomial.reflect 6 B)^4)*(((Polynomial.reflect 3 E)^2)) := by
    rw [Polynomial.reflect_mul ((B^4)) ((E^2)) (Polynomial.natDegree_pow_le_of_le 4 hB) (Polynomial.natDegree_pow_le_of_le 2 hE)]
    rw [reflect_power_weight B 6 4 hB]
    rw [reflect_power_weight E 3 2 hE]
  have term12 : Polynomial.reflect 30 ((B^3)*(C₁*(D*(E))))=((Polynomial.reflect 6 B)^3)*((Polynomial.reflect 5 C₁)*((Polynomial.reflect 4 D)*((Polynomial.reflect 3 E)))) := by
    rw [Polynomial.reflect_mul ((B^3)) (C₁*(D*(E))) (Polynomial.natDegree_pow_le_of_le 3 hB) (Polynomial.natDegree_mul_le_of_le hC (Polynomial.natDegree_mul_le_of_le hD hE))]
    rw [reflect_power_weight B 6 3 hB]
    rw [Polynomial.reflect_mul (C₁) (D*(E)) hC (Polynomial.natDegree_mul_le_of_le hD hE)]
    rw [Polynomial.reflect_mul (D) (E) hD hE]
    all_goals rfl
  have term13 : Polynomial.reflect 30 ((B^3)*((D^3)))=((Polynomial.reflect 6 B)^3)*(((Polynomial.reflect 4 D)^3)) := by
    rw [Polynomial.reflect_mul ((B^3)) ((D^3)) (Polynomial.natDegree_pow_le_of_le 3 hB) (Polynomial.natDegree_pow_le_of_le 3 hD)]
    rw [reflect_power_weight B 6 3 hB]
    rw [reflect_power_weight D 4 3 hD]
  have term14 : Polynomial.reflect 30 ((B^2)*((C₁^3)*(E)))=((Polynomial.reflect 6 B)^2)*(((Polynomial.reflect 5 C₁)^3)*((Polynomial.reflect 3 E))) := by
    rw [Polynomial.reflect_mul ((B^2)) ((C₁^3)*(E)) (Polynomial.natDegree_pow_le_of_le 2 hB) (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 3 hC) hE)]
    rw [reflect_power_weight B 6 2 hB]
    rw [Polynomial.reflect_mul ((C₁^3)) (E) (Polynomial.natDegree_pow_le_of_le 3 hC) hE]
    rw [reflect_power_weight C₁ 5 3 hC]
    all_goals rfl
  have term15 : Polynomial.reflect 30 ((B^2)*((C₁^2)*((D^2))))=((Polynomial.reflect 6 B)^2)*(((Polynomial.reflect 5 C₁)^2)*(((Polynomial.reflect 4 D)^2))) := by
    rw [Polynomial.reflect_mul ((B^2)) ((C₁^2)*((D^2))) (Polynomial.natDegree_pow_le_of_le 2 hB) (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_pow_le_of_le 2 hC) (Polynomial.natDegree_pow_le_of_le 2 hD))]
    rw [reflect_power_weight B 6 2 hB]
    rw [Polynomial.reflect_mul ((C₁^2)) ((D^2)) (Polynomial.natDegree_pow_le_of_le 2 hC) (Polynomial.natDegree_pow_le_of_le 2 hD)]
    rw [reflect_power_weight C₁ 5 2 hC]
    rw [reflect_power_weight D 4 2 hD]
  simp only [quarticDiscriminant,← Polynomial.C_ofNat,mul_assoc,Polynomial.reflect_add,
    Polynomial.reflect_sub,Polynomial.reflect_C_mul,term00,term01,term02,term03,term04,term05,term06,term07,term08,term09,term10,term11,term12,term13,term14,term15]

#print axioms quarticDiscriminant_reflect
end CatalanCore.Uniform.Root.G239.Curve
