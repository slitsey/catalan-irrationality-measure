module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Arithmetic

@[expose] public section

/-! Untrusted proposals. All hot loops use integers and structural recursion.
Products are Kronecker packed; rounding happens between Newton doublings.
No correctness theorem depends on how these candidates were obtained. -/
namespace CatalanCore.Uniform.Decay.Machine.Guess.Propose

abbrev Coeff := ℤ × ℤ
abbrev Series := List Coeff

def unpack (base : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | k + 1, z =>
    let d := (z + base / 2) % base - base / 2
    d :: unpack base k ((z - d) / base)

def encode (B : ℕ) (z : Gaussian) : Coeff :=
  ((z.1 * (2 ^ B : ℕ)).floor, (z.2 * (2 ^ B : ℕ)).floor)

end CatalanCore.Uniform.Decay.Machine.Guess.Propose

