module
public import CatalanCore.Uniform.Decay.Machine.CurveIntegral
public import Mathlib.Tactic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals

/-- Finite rational-complex polynomial syntax for the evaluator's parameter, path and branch variables. -/
inductive Expression (n : ℕ) where
  | constant (re im : ℚ)
  | parameter (k : Fin n)
  | position
  | radical
  | add (p q : Expression n)
  | mul (p q : Expression n)

namespace Expression

def neg {n : ℕ} (p : Expression n) : Expression n := .mul (.constant (-1) 0) p
def sub {n : ℕ} (p q : Expression n) : Expression n := .add p q.neg

def pow {n : ℕ} (p : Expression n) : ℕ→Expression n
  | 0 => .constant 1 0
  | k+1 => .mul (pow p k) p

noncomputable def value {n : ℕ} : Expression n → (Fin n→ℝ) → ℝ → ℂ → ℂ
  | .constant a b,_,_,_ => (a : ℂ)+(b : ℂ)*Complex.I
  | .parameter k,x,_,_ => (x k : ℂ)
  | .position,_,t,_ => (t : ℂ)
  | .radical,_,_,y => y
  | .add p q,x,t,y => p.value x t y+q.value x t y
  | .mul p q,x,t,y => p.value x t y*q.value x t y

def multiplyTerms {n : ℕ} (a b : Term n) : Term n :=
  ⟨a.a*b.a-a.b*b.b,a.a*b.b+a.b*b.a,fun k=>a.e k+b.e k,a.i+b.i,a.j+b.j⟩

def compile {n : ℕ} : Expression n → List (Term n)
  | .constant a b => [⟨a,b,fun _=>0,0,0⟩]
  | .parameter k => [⟨1,0,fun j=>if j=k then 1 else 0,0,0⟩]
  | .position => [⟨1,0,fun _=>0,1,0⟩]
  | .radical => [⟨1,0,fun _=>0,0,1⟩]
  | .add p q => compile p++compile q
  | .mul p q => (compile p).flatMap fun a => (compile q).map (multiplyTerms a)

private noncomputable def termValue {n : ℕ} (a : Term n) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) : ℂ :=
  ((a.a : ℂ)+(a.b : ℂ)*Complex.I)*(∏ k, (x k : ℂ)^a.e k)*(t : ℂ)^a.i*y^a.j

private theorem multiplyTerms_value {n : ℕ} (a b : Term n) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    termValue (multiplyTerms a b) x t y=termValue a x t y*termValue b x t y := by
  simp only [termValue,multiplyTerms,pow_add,Finset.prod_mul_distrib]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem polyVal_append {n : ℕ} (p q : List (Term n)) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (p++q) x t y=polyVal p x t y+polyVal q x t y := by simp [polyVal]

private theorem multiplyList_value {n : ℕ} (a : Term n) (p : List (Term n))
    (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (p.map (multiplyTerms a)) x t y=termValue a x t y*polyVal p x t y := by
  induction p with
  | nil => simp [polyVal]
  | cons b bs ih =>
    change termValue (multiplyTerms a b) x t y+polyVal (bs.map (multiplyTerms a)) x t y =
      termValue a x t y*(termValue b x t y+polyVal bs x t y)
    rw [multiplyTerms_value,ih,mul_add]

private theorem product_value {n : ℕ} (p q : List (Term n)) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (p.flatMap fun a=>q.map (multiplyTerms a)) x t y=polyVal p x t y*polyVal q x t y := by
  induction p with
  | nil => simp [polyVal]
  | cons a as ih =>
    rw [List.flatMap_cons,polyVal_append,multiplyList_value,ih]
    change termValue a x t y*polyVal q x t y+polyVal as x t y*polyVal q x t y =
      (termValue a x t y+polyVal as x t y)*polyVal q x t y
    ring

/-- Compilation is exact for arbitrary real unknown coordinates and complex radical values. -/
theorem compile_value {n : ℕ} (p : Expression n) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    polyVal p.compile x t y=p.value x t y := by
  classical
  induction p with
  | constant a b => simp [compile,value,polyVal]
  | parameter k =>
    simp [compile,value,polyVal]
  | position => simp [compile,value,polyVal]
  | radical => simp [compile,value,polyVal]
  | add p q hp hq => rw [compile,polyVal_append,hp,hq]; rfl
  | mul p q hp hq => rw [compile,product_value,hp,hq]; rfl

@[simp] theorem value_neg {n : ℕ} (p : Expression n) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    p.neg.value x t y= -p.value x t y := by simp [neg,value]

@[simp] theorem value_sub {n : ℕ} (p q : Expression n) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    (p.sub q).value x t y=p.value x t y-q.value x t y := by simp [sub,value,sub_eq_add_neg]

@[simp] theorem value_pow {n : ℕ} (p : Expression n) (k : ℕ) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    (p.pow k).value x t y=p.value x t y^k := by
  induction k with
  | zero => simp [pow,value]
  | succ k ih => simp [pow,value,ih,pow_succ]

end Expression
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals

