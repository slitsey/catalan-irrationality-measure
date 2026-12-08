module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Arithmetic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Guess

private noncomputable def termBase {n : ℕ} (m : Term n) (x : Fin n → ℝ) (t : ℝ) : ℂ :=
  toC (m.a, m.b) * (∏ k, (x k : ℂ) ^ m.e k) * (t : ℂ) ^ m.i

private theorem pair_cast (a b : ℚ) : toC (a, b) = (a : ℂ) + b * Complex.I := by
  apply Complex.ext <;> simp [toC]

private theorem polyVal_cons {n : ℕ} (m : Term n) (ms : List (Term n))
    (x : Fin n → ℝ) (t : ℝ) (w : ℂ) :
    polyVal (m :: ms) x t w = termBase m x t * w ^ m.j + polyVal ms x t w := by
  simp [polyVal, termBase, pair_cast]

private theorem polyVal_append {n : ℕ} (p q : List (Term n))
    (x : Fin n → ℝ) (t : ℝ) (w : ℂ) :
    polyVal (p ++ q) x t w = polyVal p x t w + polyVal q x t w := by
  simp [polyVal]

def scaleTerm {n : ℕ} (m : Term n) (c : Gaussian) : Term n :=
  {m with a := (gmul (m.a, m.b) c).1, b := (gmul (m.a, m.b) c).2}

def quotientTerm {n : ℕ} (m : Term n) (c : Gaussian) : ℕ → List (Term n)
  | 0 => []
  | j + 1 => {m with j := j} :: quotientTerm (scaleTerm m c) c j

private theorem termBase_scale {n : ℕ} (m : Term n) (c : Gaussian) (x : Fin n → ℝ) (t : ℝ) :
    termBase (scaleTerm m c) x t = termBase m x t * toC c := by
  simp only [termBase, scaleTerm, toC_gmul, Prod.mk.eta]
  ring

private theorem quotientTerm_identity {n : ℕ} (m : Term n) (c : Gaussian)
    (j : ℕ) (x : Fin n → ℝ) (t : ℝ) (w : ℂ) :
    (w - toC c) * polyVal (quotientTerm m c j) x t w =
      termBase m x t * (w ^ j - toC c ^ j) := by
  induction j generalizing m with
  | zero => simp [quotientTerm, polyVal]
  | succ j ih =>
    rw [quotientTerm, polyVal_cons, mul_add, ih, termBase_scale]
    change (w - toC c) * (termBase m x t * w ^ j) +
      termBase m x t * toC c * (w ^ j - toC c ^ j) = _
    simp only [pow_succ]
    ring

/-- Synthetic deflation, retaining parameter variables exactly. -/
def deflate {n : ℕ} (p : List (Term n)) (c : Gaussian) : List (Term n) :=
  p.flatMap fun m => quotientTerm m c m.j

theorem deflate_identity {n : ℕ} (p : List (Term n)) (c : Gaussian)
    (x : Fin n → ℝ) (t : ℝ) (w : ℂ) :
    polyVal p x t w = (w - toC c) * polyVal (deflate p c) x t w + polyVal p x t (toC c) := by
  induction p with
  | nil => simp [polyVal, deflate]
  | cons m ms ih =>
    simp only [deflate, List.flatMap_cons, polyVal_append, polyVal_cons] at *
    rw [mul_add, quotientTerm_identity]
    rw [ih]
    ring

end CatalanCore.Uniform.Decay.Machine.Guess
