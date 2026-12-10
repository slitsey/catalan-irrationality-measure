module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Representation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.Direct.Packed
open CatalanCore.Uniform.Decay.Machine.Fast.Packing

theorem eq_zero_of_polynomialMass_zero (P : Polynomial GaussianInt) (hm : polynomialMass P=0) : P=0 := by
  apply Polynomial.ext
  intro i
  have hc := coefficientMass_le P i
  rw [hm] at hc
  have hh : (P.coeff i).re.natAbs=0 ∧ (P.coeff i).im.natAbs=0 := by
    dsimp [gaussianMass] at hc
    omega
  apply Zsqrtd.ext
  · exact Int.natAbs_eq_zero.mp hh.1
  · exact Int.natAbs_eq_zero.mp hh.2

theorem Encodes.mul {width : ℕ} {p q : Poly} {P Q : Polynomial GaussianInt}
    (hp : Encodes width p P) (hq : Encodes width q Q) : Encodes width (p.mul q) (P*Q) := by
  by_cases hz : p.cap=0 ∨ q.cap=0
  · have hPQ : P*Q=0 := by
      rcases hz with h|h
      · have hm : polynomialMass P=0 := Nat.eq_zero_of_le_zero (h ▸ hp.mass_le)
        rw [eq_zero_of_polynomialMass_zero P hm,zero_mul]
      · have hm : polynomialMass Q=0 := Nat.eq_zero_of_le_zero (h ▸ hq.mass_le)
        rw [eq_zero_of_polynomialMass_zero Q hm,mul_zero]
    rw [hPQ]
    constructor
    · simp [Poly.mul,hz,Poly.constant,encode]
    · simp [Poly.mul,hz,Poly.constant]
    · simp [Poly.mul,hz,Poly.constant,polynomialMass]
  · constructor
    · change (if p.cap=0 ∨ q.cap=0 then Poly.constant (0,0) else
          ⟨Kernel.cmul p.numerator q.numerator,p.denominator.add q.denominator,p.pole+q.pole,p.cap*q.cap⟩).numerator=_
      simp only [hz,↓reduceIte]
      rw [hp.numerator_eq,hq.numerator_eq,← cmul_kernel]
      exact cmul_encode width P Q
    · have hh := (natDegree_mul_le (p:=P) (q:=Q)).trans (Nat.add_le_add hp.degree_le hq.degree_le)
      simpa only [Poly.mul,hz,↓reduceIte,Nat.mul_add] using hh
    · simpa only [Poly.mul,hz,↓reduceIte] using
        (polynomialMass_mul P Q).trans (Nat.mul_le_mul hp.mass_le hq.mass_le)

theorem Realizes.mul {bases : Powers} {width : ℕ} {p q : Poly} {f g : ℂ → ℂ}
    (hp : Realizes bases width p f) (hq : Realizes bases width q g) :
    Realizes bases width (p.mul q) (fun z => f z*g z) := by
  by_cases hc : p.cap=0 ∨ q.cap=0
  · have hz : Realizes bases width (Poly.constant (0,0)) (fun z => f z*g z) :=
      (realizes_zero bases width).congr (by
        intro z hz
        rcases hc with h|h
        · rw [hp.eq_zero_of_cap h z hz,zero_mul]
        · rw [hq.eq_zero_of_cap h z hz,mul_zero])
    simpa only [Poly.mul,hc,↓reduceIte] using hz
  · obtain ⟨P,hP,hf⟩ := hp
    obtain ⟨Q,hQ,hg⟩ := hq
    refine ⟨P*Q,hP.mul hQ,?_⟩
    intro z hz
    change f z*g z=polynomialValue bases (p.mul q) (P*Q) z
    rw [hf z hz,hg z hz]
    simp [polynomialValue,Poly.mul,hc,Powers.value_add,eval₂_mul,pow_add,div_eq_mul_inv,mul_inv_rev]
    <;> ring

#print axioms Encodes.mul
#print axioms Realizes.mul
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
