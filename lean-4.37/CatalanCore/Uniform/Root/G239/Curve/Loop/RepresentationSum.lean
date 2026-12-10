module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RepresentationShift

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

noncomputable def sumPolynomial (bases : Powers) (p q : Poly)
    (P Q : Polynomial GaussianInt) : Polynomial GaussianInt :=
  weightedShift (((p.denominator.join q.denominator).sub p.denominator).value bases)
    (max p.pole q.pole-p.pole) P +
  weightedShift (((p.denominator.join q.denominator).sub q.denominator).value bases)
    (max p.pole q.pole-q.pole) Q

theorem Encodes.add_of_cap_ne_zero {bases : Powers} {width : ℕ} {p q : Poly}
    {P Q : Polynomial GaussianInt} (hp : Encodes width p P) (hq : Encodes width q Q)
    (hp0 : p.cap≠0) (hq0 : q.cap≠0) :
    Encodes width (p.add bases width q) (sumPolynomial bases p q P Q) := by
  constructor
  · simp only [sumPolynomial,encode_add,encode_weightedShift]
    simp only [Poly.add,hp0,hq0,↓reduceIte]
    rw [hp.numerator_eq,hq.numerator_eq]
  · have hP := weightedShift_degree
      (((p.denominator.join q.denominator).sub p.denominator).value bases)
      (max p.pole q.pole-p.pole) P
    have hQ := weightedShift_degree
      (((p.denominator.join q.denominator).sub q.denominator).value bases)
      (max p.pole q.pole-q.pole) Q
    have hpole := Nat.le_max_left p.pole q.pole
    have hqole := Nat.le_max_right p.pole q.pole
    have hdP := hp.degree_le
    have hdQ := hq.degree_le
    have hd := natDegree_add_le
      (weightedShift (((p.denominator.join q.denominator).sub p.denominator).value bases)
        (max p.pole q.pole-p.pole) P)
      (weightedShift (((p.denominator.join q.denominator).sub q.denominator).value bases)
        (max p.pole q.pole-q.pole) Q)
    simp only [Poly.add,hp0,hq0,↓reduceIte]
    change (sumPolynomial bases p q P Q).natDegree≤2*max p.pole q.pole
    exact hd.trans (max_le (by omega) (by omega))
  · have hP := (weightedShift_mass
      (((p.denominator.join q.denominator).sub p.denominator).value bases)
      (max p.pole q.pole-p.pole) P).trans (Nat.mul_le_mul_left _ hp.mass_le)
    have hQ := (weightedShift_mass
      (((p.denominator.join q.denominator).sub q.denominator).value bases)
      (max p.pole q.pole-q.pole) Q).trans (Nat.mul_le_mul_left _ hq.mass_le)
    simpa only [Poly.add,hp0,hq0,↓reduceIte,sumPolynomial] using
      (polynomialMass_add _ _).trans (Nat.add_le_add hP hQ)

theorem Realizes.add {bases : Powers} {width : ℕ} {p q : Poly} {f g : ℂ → ℂ}
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hd : 0<bases.d)
    (hp : Realizes bases width p f) (hq : Realizes bases width q g) :
    Realizes bases width (p.add bases width q) (fun z => f z+g z) := by
  by_cases hp0 : p.cap=0
  · simpa only [Poly.add,hp0,↓reduceIte] using hq.congr (by
      intro z hz
      rw [hp.eq_zero_of_cap hp0 z hz,zero_add])
  by_cases hq0 : q.cap=0
  · simpa only [Poly.add,hp0,hq0,↓reduceIte] using hp.congr (by
      intro z hz
      rw [hq.eq_zero_of_cap hq0 z hz,add_zero])
  obtain ⟨P,hP,hf⟩ := hp
  obtain ⟨Q,hQ,hg⟩ := hq
  refine ⟨sumPolynomial bases p q P Q,hP.add_of_cap_ne_zero hQ hp0 hq0,?_⟩
  intro z hz
  have hz0 : z≠0 := by intro he; simpa [he] using hz
  have hleft := weightedShift_value
    (((p.denominator.join q.denominator).sub p.denominator).value bases)
    (max p.pole q.pole-p.pole) p.pole (max p.pole q.pole)
    (p.denominator.value bases) ((p.denominator.join q.denominator).value bases) P z hz0
    (Powers.value_pos bases _ ha hb hc hd) (Powers.value_pos bases _ ha hb hc hd)
    (Powers.value_sub_mul bases _ _ (Powers.le_join_left _ _)).symm
    (Nat.sub_add_cancel (Nat.le_max_left _ _))
  have hright := weightedShift_value
    (((p.denominator.join q.denominator).sub q.denominator).value bases)
    (max p.pole q.pole-q.pole) q.pole (max p.pole q.pole)
    (q.denominator.value bases) ((p.denominator.join q.denominator).value bases) Q z hz0
    (Powers.value_pos bases _ ha hb hc hd) (Powers.value_pos bases _ ha hb hc hd)
    (Powers.value_sub_mul bases _ _ (Powers.le_join_right _ _)).symm
    (Nat.sub_add_cancel (Nat.le_max_right _ _))
  change f z+g z=polynomialValue bases (p.add bases width q) (sumPolynomial bases p q P Q) z
  rw [hf z hz,hg z hz]
  simp only [polynomialValue,Poly.add,hp0,hq0,↓reduceIte,sumPolynomial,eval₂_add,add_div]
  rw [hleft,hright]

#print axioms Encodes.add_of_cap_ne_zero
#print axioms Realizes.add
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
