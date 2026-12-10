module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.Horner
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.HornerExecutable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode
open SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

theorem hornerCheck_sound {n : ℕ} {D : ClassDRationalDesign}
    {leaves : List (ValueLeaf n)} {J : Scalar n} (c : EndpointCode D leaves J)
    (N : Numbers D) (x : Fin n→ℝ) (hf : c.Fits N x)
    (rate rho loss : ℚ) (hRho : N.rho≤(rho:ℝ)) (hDelta : N.delta=(loss:ℝ))
    (lo hi : Fin n→ℚ) (hx : InBox lo hi x) (values : Fin leaves.length→RatInterval)
    (hv : ∀j,(values j).Contains (actualValues leaves N.toNumbersAlgebra x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi)
    (hc : c.hornerCheck rate loss lo hi values pi=true) :
    Banded.Root.RateCheck N (rate:ℝ) (rho:ℝ) := by
  have hboth : (pi.strictPositive=true ∧ checkAll c.classificationGuards lo hi (valuesWithPi values (piInverse pi))=true) ∧
      Direct.RateNormal.Horner.guardCheck (.add c.expression (.neg (.const (D.blocks.totalMass*loss+rate))))
        .nonnegative lo hi (valuesWithPi values (piInverse pi))=true := by
    simpa only [hornerCheck,Direct.RateNormal.Horner.literalCheck,Direct.RateNormal.Horner.guardCheck,Bool.and_eq_true] using hc
  obtain ⟨⟨hpos,hclass⟩,hrate⟩ := hboth
  have hext : ∀j,(valuesWithPi values (piInverse pi) j).Contains (c.actual N x j) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [actual,valuesWithPi_last] using piInverse_contains pi hpos hp
    · simpa only [actual,valuesWithPi_castSucc] using hv i
  have hclassification := checkAll_sound c.classificationGuards lo hi _ hx hext hclass
  have hEndpoint := c.expression_value N x hf hclassification
  have hRate := Direct.RateNormal.Horner.guardCheck_sound
    (.add c.expression (.neg (.const (D.blocks.totalMass*loss+rate)))) .nonnegative lo hi _ x (c.actual N x) hx hext hrate
  change 0≤c.expression.value x (c.actual N x)+ -((D.blocks.totalMass*loss+rate:ℚ):ℝ) at hRate
  rw [hEndpoint,Rat.cast_add,Rat.cast_mul] at hRate
  exact ⟨hRho,by rw [hDelta]; linarith⟩
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode

namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner
open SolveAux Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

theorem endpoint_check_of_literals {n : ℕ} {D : ClassDRationalDesign}
    {leaves : List (ValueLeaf n)} {J : Scalar n} (c : EndpointCode D leaves J)
    (mass rate loss : ℚ) (expression : Expr n (leaves.length+1))
    (classification : List (Guard n (leaves.length+1))) (lo hi : Fin n→ℚ)
    (values : Fin leaves.length→RatInterval) (pi : RatInterval)
    (hmass : D.blocks.totalMass=mass) (hexpression : c.expression=expression)
    (hclassification : c.classificationGuards=classification)
    (hc : literalCheck mass rate loss expression classification lo hi values pi=true) :
    c.hornerCheck rate loss lo hi values pi=true := by
  simpa only [EndpointCode.hornerCheck,hmass,hexpression,hclassification] using hc

#print axioms EndpointCode.hornerCheck_sound
#print axioms endpoint_check_of_literals
end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal.Horner
