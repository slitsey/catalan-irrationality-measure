module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.EndpointSemantics
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Fields
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
namespace EndpointCode
variable {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
  (c : EndpointCode D leaves J)
def rateGuard (rate loss : ℚ) : Guard n (leaves.length+1) :=
  ⟨.add c.expression (.neg (.const (D.blocks.totalMass*loss+rate))),.nonnegative⟩
def guards (rate loss : ℚ) : List (Guard n (leaves.length+1)) :=
  c.classificationGuards++[c.rateGuard rate loss]
def check (rate loss : ℚ) (lo hi : Fin n → ℚ) (values : Fin leaves.length → RatInterval)
    (pi : RatInterval) : Bool :=
  pi.strictPositive && checkAll (c.guards rate loss) lo hi (valuesWithPi values (piInverse pi))
 theorem check_sound (N : Numbers D) (x : Fin n → ℝ) (hf : c.Fits N x)
    (rate rho loss : ℚ) (hRho : N.rho≤(rho:ℝ)) (hDelta : N.delta=(loss:ℝ))
    (lo hi : Fin n → ℚ) (hx : InBox lo hi x)
    (values : Fin leaves.length → RatInterval)
    (hv : ∀ j,(values j).Contains (actualValues leaves N.toNumbersAlgebra x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi) (hc : c.check rate loss lo hi values pi=true) :
    Banded.Root.RateCheck N (rate:ℝ) (rho:ℝ) := by
  have hboth : pi.strictPositive=true ∧ checkAll (c.guards rate loss) lo hi (valuesWithPi values (piInverse pi))=true := by
    simpa only [check,Bool.and_eq_true] using hc
  obtain ⟨hpos,hcheck⟩ := hboth
  have hext : ∀ j,(valuesWithPi values (piInverse pi) j).Contains (c.actual N x j) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [actual,valuesWithPi_last] using piInverse_contains pi hpos hp
    · simpa only [actual,valuesWithPi_castSucc] using hv i
  have hs := checkAll_sound (c.guards rate loss) lo hi _ hx hext hcheck
  have hclass : ∀ g∈c.classificationGuards,g.Holds x (c.actual N x) :=
    fun g hg => hs g (List.mem_append_left _ hg)
  have hEndpoint := c.expression_value N x hf hclass
  have hRate := hs (c.rateGuard rate loss) (by simp [guards])
  change 0≤c.expression.value x (c.actual N x)+ -((D.blocks.totalMass*loss+rate:ℚ):ℝ) at hRate
  rw [hEndpoint,Rat.cast_add,Rat.cast_mul] at hRate
  exact ⟨hRho,by rw [hDelta]; linarith⟩
/-- The rho bound is supplied by the finite probe-value check, with all free
values fixed by construction. No rate or energy identity is a premise. -/
 theorem rate_of_free_values (N : Numbers D) (x : Fin n → ℝ) (hf : c.Fits N x)
    (rate rho loss : ℚ) (hfree : ValueLayout.FreeFacts N.toNumbersAlgebra rho loss)
    (hRho : N.rho=ValueLayout.freeRho N.toNumbersAlgebra rho) (hDelta : N.delta=(loss:ℝ))
    (lo hi : Fin n → ℚ) (hx : InBox lo hi x)
    (values : Fin leaves.length → RatInterval)
    (hv : ∀ j,(values j).Contains (actualValues leaves N.toNumbersAlgebra x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi) (hc : c.check rate loss lo hi values pi=true) :
    Banded.Root.RateCheck N (rate:ℝ) (rho:ℝ) :=
  c.check_sound N x hf rate rho loss (hRho ▸ hfree.rho_le) hDelta lo hi hx values hv pi hp hc
end EndpointCode
#print axioms EndpointCode.check_sound
#print axioms EndpointCode.rate_of_free_values
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

