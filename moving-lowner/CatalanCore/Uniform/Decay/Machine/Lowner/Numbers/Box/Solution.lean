module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.RawAssembly
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseFormat

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

/-- Finite rational sign/cut instructions for the two generic compilers. -/
structure BoxProgram {D : ClassDRationalDesign} (B : BoxFormat D) where
  trace : Signs.TraceTable B.dimension
  phase : Phase.Table B.dimension

namespace BoxProgram
variable {D : ClassDRationalDesign} {B : BoxFormat D} (P : BoxProgram B)
def check (rho loss : ℚ) (lo hi : Fin B.dimension→ℚ)
    (values : Fin B.values.leaves.length→RatInterval) (pi : RatInterval) : Bool :=
  B.baseCheck P.trace rho loss lo hi values pi && P.phase.check B.family lo hi

 theorem components (rho loss : ℚ) (lo hi : Fin B.dimension→ℚ)
    (values : Fin B.values.leaves.length→RatInterval) (pi : RatInterval)
    (hc : P.check rho loss lo hi values pi=true) :
    B.baseCheck P.trace rho loss lo hi values pi=true ∧ P.phase.check B.family lo hi=true := by
  simpa only [check,Bool.and_eq_true] using hc
end BoxProgram

/-- An exact algebraic zero and one normalized period zero, one Boolean
rational-box receipt, and finitely many actual-value enclosures construct
Numbers. Every phase/trace/density certificate is compiled internally. -/
noncomputable def numbers_of_solution {D : ClassDRationalDesign} (B : BoxFormat D)
    (P : BoxProgram B) (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hOld : B.junctionValue x=0) (rho loss : ℚ)
    (values : Fin B.values.leaves.length→RatInterval) (hv : ∀j,(values j).Contains (B.actualValue x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi) (hc : P.check rho loss lo hi values pi=true) : Numbers D := by
  have h := P.components rho loss lo hi values pi hc
  have ha := (B.baseCheck_components P.trace rho loss lo hi values pi h.1).1
  have hphase := P.phase.certificate_of_box_check B lo hi x hx hrows ha h.2
  exact B.numbers_of_raw_phase_certificate P.trace lo hi x hx hrows hOld rho loss values hv pi hp h.1 hphase

 theorem numbers_of_solution_algebra {D : ClassDRationalDesign} (B : BoxFormat D)
    (P : BoxProgram B) (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hOld : B.junctionValue x=0) (rho loss : ℚ)
    (values : Fin B.values.leaves.length→RatInterval) (hv : ∀j,(values j).Contains (B.actualValue x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi) (hc : P.check rho loss lo hi values pi=true) :
    (numbers_of_solution B P lo hi x hx hrows hOld rho loss values hv pi hp hc).toNumbersAlgebra=
      B.algebra lo hi x hx hrows (B.baseCheck_components P.trace rho loss lo hi values pi
        (P.components rho loss lo hi values pi hc).1).1 := rfl

 theorem numbers_of_solution_rho {D : ClassDRationalDesign} (B : BoxFormat D)
    (P : BoxProgram B) (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (hOld : B.junctionValue x=0) (rho loss : ℚ)
    (values : Fin B.values.leaves.length→RatInterval) (hv : ∀j,(values j).Contains (B.actualValue x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi) (hc : P.check rho loss lo hi values pi=true) :
    (numbers_of_solution B P lo hi x hx hrows hOld rho loss values hv pi hp hc).rho≤(rho : ℝ) := by
  have hb := (P.components rho loss lo hi values pi hc).1
  have h := B.baseCheck_components P.trace rho loss lo hi values pi hb
  let a := B.algebra lo hi x hx hrows h.1
  have he : ∀j,(values j).Contains (actualValues B.values.leaves a x j) := by
    intro j
    rw [←B.actualValue_eq lo hi x hx hrows h.1 j]
    exact hv j
  have hvf := B.values.fields_of_check a x (B.valueFits lo hi x hx hrows h.1)
    rho loss lo hi hx values he pi hp h.2.2
  change ValueLayout.freeRho a rho≤(rho : ℝ)
  exact (ValueLayout.freeFacts a rho loss hvf (B.old_zero_of_junctionValue_zero lo hi x hx hrows h.1 hOld)).rho_le

#print axioms numbers_of_solution
#print axioms numbers_of_solution_algebra
#print axioms numbers_of_solution_rho
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
