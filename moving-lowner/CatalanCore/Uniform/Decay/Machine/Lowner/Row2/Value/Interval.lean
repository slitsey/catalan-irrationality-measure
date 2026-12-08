module
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value

structure Ball where
  c : ℚ
  r : ℚ
  deriving DecidableEq

def Ball.Holds (B : Ball) (x : ℝ) : Prop := |x-(B.c:ℝ)| ≤ B.r

def Ball.add (A B : Ball) : Ball := ⟨A.c+B.c,A.r+B.r⟩
def Ball.neg (A : Ball) : Ball := ⟨-A.c,A.r⟩
def Ball.mul (A B : Ball) : Ball :=
  ⟨A.c*B.c, |A.c| *B.r+|B.c| *A.r+A.r*B.r⟩

private theorem mul_error {x y c d r s : ℝ}
    (hx : |x-c| ≤ r) (hy : |y-d| ≤ s) :
    |x*y-c*d| ≤ |c| *s+|d| *r+r*s := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  have hs : 0 ≤ s := (abs_nonneg _).trans hy
  calc
    |x*y-c*d| = |c*(y-d)+d*(x-c)+(x-c)*(y-d)| := by congr 1 <;> ring
    _ ≤ |c*(y-d)|+|d*(x-c)|+|(x-c)*(y-d)| :=
      by
        linarith only [abs_add_le (c*(y-d)) (d*(x-c)),
          abs_add_le (c*(y-d)+d*(x-c)) ((x-c)*(y-d))]
    _ = |c| *|y-d|+|d| *|x-c|+|x-c| *|y-d| := by simp only [abs_mul]
    _ ≤ |c| *s+|d| *r+r*s := by gcongr

theorem Ball.add_sound {A B : Ball} {x y : ℝ} (hx : A.Holds x) (hy : B.Holds y) :
    (A.add B).Holds (x+y) := by
  unfold Ball.Holds Ball.add at *
  push_cast
  have he : x+y-((A.c:ℝ)+B.c) = (x-A.c)+(y-B.c) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Ball.neg_sound {A : Ball} {x : ℝ} (hx : A.Holds x) : A.neg.Holds (-x) := by
  unfold Ball.Holds Ball.neg at *
  push_cast
  simpa only [neg_sub_neg,abs_sub_comm] using hx

theorem Ball.mul_sound {A B : Ball} {x y : ℝ} (hx : A.Holds x) (hy : B.Holds y) :
    (A.mul B).Holds (x*y) := by
  unfold Ball.Holds Ball.mul at *
  push_cast
  exact mul_error hx hy

inductive Expr (n : ℕ) where
  | lit : ℚ → Expr n
  | var : Fin n → Expr n
  | add : Expr n → Expr n → Expr n
  | neg : Expr n → Expr n
  | mul : Expr n → Expr n → Expr n

noncomputable def Expr.eval {n : ℕ} (ρ : Fin n → ℝ) : Expr n → ℝ
  | .lit q => q
  | .var i => ρ i
  | .add a b => a.eval ρ + b.eval ρ
  | .neg a => -a.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

def Expr.enclose {n : ℕ} (ρ : Fin n → Ball) : Expr n → Ball
  | .lit q => ⟨q,0⟩
  | .var i => ρ i
  | .add a b => (a.enclose ρ).add (b.enclose ρ)
  | .neg a => (a.enclose ρ).neg
  | .mul a b => (a.enclose ρ).mul (b.enclose ρ)

theorem Expr.sound {n : ℕ} {ρ : Fin n → ℝ} {boxes : Fin n → Ball}
    (h : ∀ i, (boxes i).Holds (ρ i)) (e : Expr n) :
    (e.enclose boxes).Holds (e.eval ρ) := by
  induction e with
  | lit q => simp [Expr.enclose,Expr.eval,Ball.Holds]
  | var i => exact h i
  | add a b ha hb => exact Ball.add_sound ha hb
  | neg a ha => exact Ball.neg_sound ha
  | mul a b ha hb => exact Ball.mul_sound ha hb

#print axioms Expr.sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
