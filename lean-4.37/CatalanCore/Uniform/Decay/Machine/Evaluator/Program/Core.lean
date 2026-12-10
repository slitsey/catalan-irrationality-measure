module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Step
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start

@[expose] public section

set_option linter.style.longLine false

/-! # The evaluator: the program, its correctness and its accuracy -/
namespace CatalanCore.Uniform.Decay.Machine

/-- Steps through `H` equal pieces of signed width `d`, starting at `a`, where the curve is near `w`: the integral. -/
def march (step : ℚ → ℚ → ℚ × ℚ → Option Step) (d : ℚ) : ℕ → ℚ → ℚ × ℚ → Option (ℚ × ℚ)
  | 0, _, _ => some (0, 0)
  | H + 1, a, w =>
    match step a (a + d) w with
    | none => none
    | some s =>
      match march step d H (a + d) s.v with
      | none => none
      | some I => some (s.I.1 + I.1, s.I.2 + I.2)

/-- **The program.** At every step it tries the guess first, and the simple step if the guess fails. -/
def evaluate {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) : Option (ℚ × ℚ) :=
  if A.s < 1 ∧ 2 ≤ p.L ∧ 1 ≤ p.H ∧ 0 < p.ρ then
    let η : ℚ := 1 / 2 ^ (A.s.den * p.L)
    let u : ℕ := (A.s.den - A.s.num).toNat
    let e : ℚ := 2 * p.ε + 4 * A.C * A.s.den / (u * 2 ^ (p.L * u))
    let D := Guess.prepare A lo hi p
    let step := fun a b w => (Guess.step D a b w).orElse fun _ => Search.step A lo hi p a b w
    match (Guess.start D).orElse fun _ => Search.start A lo hi p with
    | none => none
    | some c =>
      match march step ((1 / 2 - η) / p.H) p.H (1 / 2) c, march step (-(1 / 2 - η) / p.H) p.H (1 / 2) c with
      | some I₁, some I₀ => some (I₁.1 - I₀.1 - e, I₁.1 - I₀.1 + e)
      | _, _ => none
  else none

end CatalanCore.Uniform.Decay.Machine
