module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndpointBank
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndpointBands
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndpointGapSemantics
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class
namespace EndpointSyntax

def check {D : ClassDRationalDesign} (B : BoxFormat D) (P : BoxProgram B)
    (c : EndpointCode D B.values.leaves B.values.J) : Bool :=
  bankCheck B.family c && gapsCheck P.phase B.family c && pointsCheck B.family c &&
    bandsCheck B.family c && headsCheck c

theorem fits_of_matches {D : ClassDRationalDesign} (B : BoxFormat D) (P : BoxProgram B)
    (c : EndpointCode D B.values.leaves B.values.J) (N : Numbers D)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (hx : InBox lo hi x)
    (hm : Phase.Matches B.family N.toNumbersAlgebra x) (hp : P.phase.check B.family lo hi=true)
    (hc : check B P c=true) : c.Fits N x := by
  have hs : (((bankCheck B.family c=true ∧ gapsCheck P.phase B.family c=true) ∧
      pointsCheck B.family c=true) ∧ bandsCheck B.family c=true) ∧ headsCheck c=true := by
    simpa only [check,Bool.and_eq_true] using hc
  let v := valuesWithPi (actualValues B.values.leaves N.toNumbersAlgebra x) Real.pi⁻¹
  constructor
  · rw [B.junction,CoordinateLayout.junctionExpression_value]
    exact hm.J
  · exact bank_sound B.family c N x hm hs.1.1.1.1
  · exact gaps_sound P.phase B.family c N lo hi x hx hm hp hs.1.1.1.2 v
  · exact points_sound B.family c N x hm hs.1.1.2
  · exact bands_sound B.family c N x hm hs.1.2 v
  · exact heads_sound c hs.2 x

theorem endpoint_fits_of_check {D : ClassDRationalDesign} (B : BoxFormat D) (P : BoxProgram B)
    (lo hi : Fin B.dimension → ℚ) (rho loss : ℚ)
    (values : Fin B.values.leaves.length → CatalanCore.Uniform.Decay.CurveSign.RatInterval)
    (pi : CatalanCore.Uniform.Decay.CurveSign.RatInterval) (hp : pi.Contains Real.pi)
    (hc : P.check rho loss lo hi values pi=true)
    (c : EndpointCode D B.values.leaves B.values.J) (hlayout : check B P c=true) :
    EndpointFits B P lo hi rho loss values pi hp hc c := by
  intro x hx hr hz hv
  let N := numbers_of_solution B P lo hi x hx hr hz rho loss values hv pi hp hc
  have ha := (B.baseCheck_components P.trace rho loss lo hi values pi
    (P.components rho loss lo hi values pi hc).1).1
  have hm : Phase.Matches B.family N.toNumbersAlgebra x := B.phaseMatches lo hi x hx hr ha
  exact fits_of_matches B P c N lo hi x hx hm (P.components rho loss lo hi values pi hc).2 hlayout

#print axioms fits_of_matches
#print axioms endpoint_fits_of_check
end EndpointSyntax

/-- Install the one proved endpoint checker into the producer adapters.
No row proves Fits or helper matching. -/
def checkersWithCache {P I : Type}
    (cacheCheck : RowData P I → Bool)
    (valueCheck : (r : RowData P I) → Fin r.format.values.leaves.length → Bool)
    (valueSound : ∀ r,cacheCheck r=true → ValuesSound r.format r.lo r.hi r.intervals (valueCheck r))
    (periodCheck : RowData P I → Bool)
    (periodSound : ∀ r,cacheCheck r=true → periodCheck r=true → ExactSolution r.format r.lo r.hi) : Checkers P I where
  cacheCheck := cacheCheck
  valueCheck := valueCheck
  valueSound := valueSound
  periodCheck := periodCheck
  periodSound := periodSound
  endpointCheck := fun r => EndpointSyntax.check r.format r.program r.endpoint
  endpointSound := fun r hlayout hc =>
    EndpointSyntax.endpoint_fits_of_check r.format r.program r.lo r.hi r.rho r.loss r.intervals piInterval
      pi_contains hc r.endpoint hlayout

def checkersWithEndpoint {P I : Type}
    (valueCheck : (r : RowData P I) → Fin r.format.values.leaves.length → Bool)
    (valueSound : ∀ r,ValuesSound r.format r.lo r.hi r.intervals (valueCheck r))
    (periodCheck : RowData P I → Bool)
    (periodSound : ∀ r,periodCheck r=true → ExactSolution r.format r.lo r.hi) : Checkers P I :=
  checkersWithCache (fun _ => true) valueCheck (fun r _ => valueSound r)
    periodCheck (fun r _ => periodSound r)

#print axioms checkersWithCache
#print axioms checkersWithEndpoint
end CatalanCore.Uniform.Decay.Machine.Direct
