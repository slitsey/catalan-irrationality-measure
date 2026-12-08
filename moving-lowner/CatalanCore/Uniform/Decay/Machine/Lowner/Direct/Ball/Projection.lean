module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Component
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Regular
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FactorPayload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Numbers.Box Fast.Packing

def negativePayload : CoefficientData×ℚ := (⟨0,0,[(-1,0)]⟩,0)

theorem negativePayload_encloses (a h : ℚ) :
    Ball.Encloses a h (factorPayloadBall negativePayload) (fun _=> (-1:ℂ)) := by
  intro t ht u hu he
  simp [factorPayloadBall,negativePayload,CoefficientData.poly,Ball.eval,Laurent.eval,
    coefficientCircuit,Circuit.evaluate,GaussianInt.toComplex_def']

theorem negativePayload_factors {a h : ℚ} {ps : List (CoefficientData×ℚ)} {f : ℝ→ℂ}
    (hf : FactorProductEncloses a h (ps.map factorPayloadBall) f) :
    FactorProductEncloses a h ((negativePayload::ps).map factorPayloadBall) (fun t=> -f t) := by
  obtain ⟨fs,hfs,he⟩ := hf
  refine ⟨(fun _=>(-1:ℂ))::fs,.cons (negativePayload_encloses a h) hfs,?_⟩
  intro t
  simp only [List.map_cons,List.prod_cons,he,neg_one_mul]

theorem leaf_projection {n : ℕ} (leaf : ValueLeaf n) (z : ℂ) :
    (if leafNegate leaf then (-1:ℝ) else 1)*
      (if leafImaginary leaf then z.im else z.re)=(leafComponent leaf).value z := by
  cases leaf <;> simp [leafNegate,leafImaginary,leafComponent,Component.value]

theorem component_regular (I : IntegralData) (hI : I.Regular) (component : Component) :
    (I.component component).Regular := by
  refine ⟨?_,hI.denominator,hI.radical,hI.square,hI.nonzero⟩
  exact continuousOn_const.mul hI.numerator

#print axioms negativePayload_factors
#print axioms leaf_projection
end CatalanCore.Uniform.Decay.Machine.Direct
