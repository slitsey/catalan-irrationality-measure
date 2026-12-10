module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Compile
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

/-- The input circuit preserves the order and the exact Gaussian integer coefficients. -/
theorem coefficientCircuit_value (cs : List (ℤ × ℤ)) (τ : ℂ) :
    (coefficientCircuit cs).evaluate GaussianInt.toComplex τ =
      cs.foldr (fun a v => ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) + τ * v) 0 := by
  induction cs with
  | nil => simp [coefficientCircuit, Circuit.evaluate]
  | cons a cs ih =>
    simp only [coefficientCircuit, Circuit.evaluate, List.foldr_cons, ih]
    rw [GaussianInt.toComplex_def']

/-- Exact division by a common coefficient scale. `polyAt` is this fold with d=2^B. -/
theorem coefficientCircuit_scaled_value (cs : List (ℤ × ℤ)) (τ d : ℂ) :
    (coefficientCircuit cs).evaluate GaussianInt.toComplex τ / d =
      cs.foldr (fun a v => ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / d + τ * v) 0 := by
  induction cs with
  | nil => simp [coefficientCircuit, Circuit.evaluate]
  | cons a cs ih =>
    simp only [coefficientCircuit, Circuit.evaluate, List.foldr_cons,
      GaussianInt.toComplex_def', add_div, mul_div_assoc, ih]

/-- The degree guard is computed structurally from the input length. -/
theorem coefficientCircuit_degreeBound (cs : List (ℤ × ℤ)) :
    (coefficientCircuit cs).degreeBound = cs.length := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [coefficientCircuit, Circuit.degreeBound, ih, Nat.add_comm]

/-- Its a priori coefficient-mass guard is also an exact scalar sum. -/
theorem coefficientCircuit_cap (cs : List (ℤ × ℤ)) :
    (coefficientCircuit cs).cap = (cs.map fun a => a.1.natAbs + a.2.natAbs).sum := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [coefficientCircuit, Circuit.cap, gaussianMass, ih]

#print axioms coefficientCircuit_value
#print axioms coefficientCircuit_scaled_value
#print axioms coefficientCircuit_degreeBound
#print axioms coefficientCircuit_cap

end CatalanCore.Uniform.Decay.Machine.Fast.Packing
