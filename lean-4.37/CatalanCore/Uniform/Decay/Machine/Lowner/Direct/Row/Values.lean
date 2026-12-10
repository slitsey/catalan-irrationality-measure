module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ActualValues
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteValues
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box Lowner.Integrals Lowner.CoverAux Lowner.Band
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

/-- The actual functions passed to the direct integral checker. -/
structure IntegralData where
  numerator : ℝ → ℂ
  denominator : ℝ → ℂ
  radical : ℝ → ℂ
  radicand : ℝ → ℂ

noncomputable def IntegralData.value (I : IntegralData) : ℂ :=
  ∫ t in Ioo (0:ℝ) 1,I.numerator t/(I.denominator t*I.radical t)

inductive Component where
  | realPart | imaginaryPart | negativeRealPart

def Component.value : Component → ℂ → ℝ
  | .realPart,z => z.re
  | .imaginaryPart,z => z.im
  | .negativeRealPart,z => -z.re

noncomputable def factors (d : Data) (q : ℝ) : FiniteFactors := by
  classical
  exact FiniteFactors.fromData d q (decide (q ∈ d.roots)) (decide (q ∈ allPoles d))

noncomputable def finiteData (d : Data) (q : ℝ) (j : ℕ) (c : ℂ) : IntegralData :=
  let g := factors d q
  ⟨fun t => (g.momentNumerator 2 j c ((canceledCritical d).map (algebraMap ℝ ℂ))).eval (t:ℂ),
    g.denominator 4,g.radical 4,g.radicand 4⟩

noncomputable def infinityData (d : Data) (level : Bool) : IntegralData :=
  let g := InfinityFactors.fromData d
  ⟨fun t => (if level then InfinityFactors.levelPolynomial d 2 else InfinityFactors.phasePolynomial d 2).eval (t:ℂ),
    g.denominator 2,g.radical 2,g.radicand 2⟩

noncomputable def leafData {n : ℕ} (leaf : ValueLeaf n) (d : Data) (x : Fin n → ℝ) : IntegralData :=
  match leaf with
  | .reW q | .imW q => finiteData d (q.eval x) 1 1
  | .V q => finiteData d (q.eval x) 2 (1/2)
  | .rePhaseInf | .imPhaseInf => infinityData d false
  | .L => infinityData d true

def leafComponent {n : ℕ} : ValueLeaf n → Component
  | .imW _ | .imPhaseInf => .imaginaryPart
  | .L => .negativeRealPart
  | _ => .realPart

noncomputable def leafIntegral {n : ℕ} (leaf : ValueLeaf n) (d : Data) (x : Fin n → ℝ) : ℝ :=
  (leafComponent leaf).value (leafData leaf d x).value

theorem factors_eq {D : ClassDRationalDesign} (a : NumbersAlgebra D) (q : ℝ) :
    factors a.data q = a.factors q := rfl

theorem first_integral {D : ClassDRationalDesign} (a : NumbersAlgebra D) (q : ℝ) :
    (finiteData a.data q 1 1).value = rawPhase a.data a.potential q := by
  have h := FiniteFactors.firstMoment_value (a.factors_match q) (a.factors_valid q)
    a.admissible a.endpoints_uncharged a.phase_spec.1 a.phase_spec.2.2.1 a.phase_spec.2.1 2 (by decide)
  rw [a.factors_endpoint] at h
  exact h

theorem second_integral {D : ClassDRationalDesign} (a : NumbersAlgebra D) (q : ℝ) :
    (finiteData a.data q 2 (1/2)).value =
      boundaryTrace (coverSecond a.data a.phase) (rawLift a.data q) := by
  have h := FiniteFactors.secondMoment_value (a.factors_match q) (a.factors_valid q)
    a.admissible a.endpoints_uncharged a.phase_spec.1 a.phase_spec.2.2.1 a.phase_spec.2.1 2 (by decide)
  rw [a.factors_endpoint] at h
  exact h

theorem leaf_integral_eq_actual {n : ℕ} {D : ClassDRationalDesign} (leaf : ValueLeaf n)
    (a : NumbersAlgebra D) (x : Fin n → ℝ) :
    leafIntegral leaf a.data x = leaf.actualValue a x := by
  cases leaf with
  | reW q =>
    exact congrArg Complex.re (first_integral a (q.eval x))
  | imW q =>
    exact congrArg Complex.im (first_integral a (q.eval x))
  | V q =>
    exact congrArg Complex.re (second_integral a (q.eval x))
  | rePhaseInf => rfl
  | imPhaseInf => rfl
  | L => rfl

theorem actualValue_eq_integral {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (hx : InBox lo hi x)
    (hr : ∀ e ∈ B.geometry.characteristicRows,e.eval x=0) (hc : B.algebraCheck lo hi=true)
    (j : Fin B.values.leaves.length) :
    B.actualValue x j = leafIntegral (B.values.leaves.get j) (B.family.data x) x := by
  rw [B.actualValue_eq lo hi x hx hr hc]
  exact (leaf_integral_eq_actual (B.values.leaves.get j) (B.algebra lo hi x hx hr hc) x).symm

theorem junctionValue_eq_integral {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (hx : InBox lo hi x)
    (hr : ∀ e ∈ B.geometry.characteristicRows,e.eval x=0) (hc : B.algebraCheck lo hi=true) :
    B.junctionValue x = (finiteData (B.family.data x) (B.values.J.eval x) 1 1).value.re := by
  rw [B.junctionValue_eq lo hi x hx hr hc]
  have h := congrArg Complex.re (first_integral (B.algebra lo hi x hx hr hc) (B.values.J.eval x))
  rw [(B.valueFits lo hi x hx hr hc).junction]
  exact h.symm

#print axioms first_integral
#print axioms second_integral
#print axioms leaf_integral_eq_actual
#print axioms actualValue_eq_integral
#print axioms junctionValue_eq_integral
end CatalanCore.Uniform.Decay.Machine.Direct
