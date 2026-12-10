module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ActualValues
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.FromPhase

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
namespace BoxFormat
variable {D : ClassDRationalDesign} (B : BoxFormat D)

def baseCheck (trace : Signs.TraceTable B.dimension) (rho loss : ℚ)
    (lo hi : Fin B.dimension→ℚ) (values : Fin B.values.leaves.length→RatInterval) (pi : RatInterval) : Bool :=
  B.algebraCheck lo hi && trace.check B.family lo hi && B.values.check rho loss lo hi values pi

 theorem baseCheck_components (trace : Signs.TraceTable B.dimension) (rho loss : ℚ)
    (lo hi : Fin B.dimension→ℚ) (values : Fin B.values.leaves.length→RatInterval) (pi : RatInterval)
    (hc : B.baseCheck trace rho loss lo hi values pi=true) :
    B.algebraCheck lo hi=true ∧ trace.check B.family lo hi=true ∧ B.values.check rho loss lo hi values pi=true := by
  simpa only [baseCheck,Bool.and_eq_true,and_assoc] using hc

/-- Version of the final assembly whose enclosures and unique period equation
are stated using proof-independent actual values. The phase certificate is
supplied by the finite phase-table compiler in the top-level wrapper. -/
noncomputable def numbers_of_raw_phase_certificate
    (trace : Signs.TraceTable B.dimension) (lo hi : Fin B.dimension→ℚ)
    (x : Fin B.dimension→ℝ) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0) (hOld : B.junctionValue x=0)
    (rho loss : ℚ) (values : Fin B.values.leaves.length→RatInterval)
    (hv : ∀j,(values j).Contains (B.actualValue x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi)
    (hc : B.baseCheck trace rho loss lo hi values pi=true)
    (phase : NumbersAlgebra.PhaseChain.Certificate
      (B.algebra lo hi x hx hrows (B.baseCheck_components trace rho loss lo hi values pi hc).1)) : Numbers D := by
  have h := B.baseCheck_components trace rho loss lo hi values pi hc
  have he : ∀j,(values j).Contains (actualValues B.values.leaves (B.algebra lo hi x hx hrows h.1) x j) := by
    intro j
    rw [←B.actualValue_eq lo hi x hx hrows h.1 j]
    exact hv j
  exact numbers_of_phase_certificate B trace lo hi x hx hrows h.1 phase rho loss values he pi hp h.2.2 h.2.1
    (B.old_zero_of_junctionValue_zero lo hi x hx hrows h.1 hOld)
end BoxFormat
#print axioms BoxFormat.numbers_of_raw_phase_certificate
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
