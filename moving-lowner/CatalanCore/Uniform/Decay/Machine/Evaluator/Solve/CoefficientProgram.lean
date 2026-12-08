module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Scalar
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.RegisterStack
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CachedJet

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux
open CatalanCore.Uniform.Decay.CurveSign

/-- Extensional finite-function helper. Numerical storage uses CachedJet Arrays;
function-returning definitions may be eta-expanded by native compilation. -/
def cacheFin {α : Type} : (n : ℕ) → (Fin n → α) → (Fin n → α)
  | 0,f => f
  | n+1,f =>
    let a := f 0
    let b := cacheFin n (fun i => f i.succ)
    Fin.cases a b

theorem cacheFin_eq {α : Type} (n : ℕ) (f : Fin n → α) : cacheFin n f=f := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [cacheFin,Fin.cases_succ,ih]

namespace CoefficientProgram

/-- Register indices are offsets into the previous-results stack. Every instruction
is total; an out-of-range operand denotes zero. Builders only emit earlier references. -/
inductive Instruction (n : ℕ) where
  | constant (q : ℚ)
  | parameter (j : Fin n)
  | add (a b : ℕ)
  | multiply (a b : ℕ)
  | negate (a : ℕ)

def zeroJet (n : ℕ) : CachedJet n := CachedJet.ofJet ⟨RatInterval.point 0,fun _ => RatInterval.point 0⟩

namespace Instruction

def expression {n : ℕ} : Instruction n → List (Scalar n) → Scalar n
  | .constant q,_ => .const q
  | .parameter j,_ => .param j
  | .add a b,r => .add (r.getD a (.const 0)) (r.getD b (.const 0))
  | .multiply a b,r => .mul (r.getD a (.const 0)) (r.getD b (.const 0))
  | .negate a,r => .neg (r.getD a (.const 0))

def jet {n : ℕ} (lo hi : Fin n → ℚ) : Instruction n → Array (CachedJet n) → CachedJet n
  | .constant q,_ => CachedJet.ofJet ⟨RatInterval.point q,fun _ => RatInterval.point 0⟩
  | .parameter j,_ => CachedJet.ofJet ⟨⟨lo j,hi j⟩,fun k => RatInterval.point (if k=j then 1 else 0)⟩
  | .add a b,r =>
    let x := (readBack r a (zeroJet n)).toJet
    let y := (readBack r b (zeroJet n)).toJet
    CachedJet.ofJet ⟨x.value.add y.value,fun k => (x.column k).add (y.column k)⟩
  | .multiply a b,r =>
    let x := (readBack r a (zeroJet n)).toJet
    let y := (readBack r b (zeroJet n)).toJet
    CachedJet.ofJet ⟨x.value.mul y.value,fun k => (x.value.mul (y.column k)).add (y.value.mul (x.column k))⟩
  | .negate a,r =>
    let x := (readBack r a (zeroJet n)).toJet
    CachedJet.ofJet ⟨x.value.scale (-1),fun k => (x.column k).scale (-1)⟩

theorem jet_eq {n : ℕ} (i : Instruction n) (lo hi : Fin n → ℚ)
    (es : List (Scalar n)) (js : Array (CachedJet n))
    (h : ∀ k,(readBack js k (zeroJet n)).toJet=(es.getD k (.const 0)).enclosure lo hi) :
    (i.jet lo hi js).toJet=(i.expression es).enclosure lo hi := by
  cases i <;> simp only [jet,expression,CachedJet.ofJet_toJet,h,Scalar.enclosure,Expr.jet]

end Instruction

def executeExpressions {n : ℕ} : List (Instruction n) → List (Scalar n) → List (Scalar n)
  | [],r => r
  | i::code,r => executeExpressions code (i.expression r::r)

def executeJets {n : ℕ} (lo hi : Fin n → ℚ) : List (Instruction n) → Array (CachedJet n) → Array (CachedJet n)
  | [],r => r
  | i::code,r => executeJets lo hi code (r.push (i.jet lo hi r))

theorem executeJets_eq {n : ℕ} (code : List (Instruction n)) (lo hi : Fin n → ℚ)
    (es : List (Scalar n)) (js : Array (CachedJet n))
    (h : ∀ k,(readBack js k (zeroJet n)).toJet=(es.getD k (.const 0)).enclosure lo hi) :
    ∀ k,(readBack (executeJets lo hi code js) k (zeroJet n)).toJet=
      ((executeExpressions code es).getD k (.const 0)).enclosure lo hi := by
  induction code generalizing es js with
  | nil => exact h
  | cons i code ih =>
    apply ih
    intro k
    cases k with
    | zero => simpa only [readBack_push_zero,List.getD_cons_zero] using i.jet_eq lo hi es js h
    | succ k => simpa only [readBack_push_succ,List.getD_cons_succ] using h k

end CoefficientProgram

/-- A finite straight-line polynomial map to an arbitrary coefficient dimension. -/
structure CoefficientProgram (n k : ℕ) where
  code : List (CoefficientProgram.Instruction n)
  outputs : Fin k → ℕ

namespace CoefficientProgram

@[noinline] def expressions {n k : ℕ} (p : CoefficientProgram n k) (j : Fin k) : Scalar n :=
  (executeExpressions p.code []).getD (p.outputs j) (.const 0)

/-- A concrete output array forces the full program exactly once per preparation. -/
def prepared {n k : ℕ} (p : CoefficientProgram n k) (lo hi : Fin n → ℚ) : Array (CachedJet n) :=
  let js := executeJets lo hi p.code #[]
  Array.ofFn (fun j : Fin k => readBack js (p.outputs j) (zeroJet n))

def jets {n k : ℕ} (p : CoefficientProgram n k) (lo hi : Fin n → ℚ) (j : Fin k) : Expr.Jet n :=
  ((p.prepared lo hi)[j.val]?.getD (zeroJet n)).toJet

theorem prepared_get {n k : ℕ} (p : CoefficientProgram n k) (lo hi : Fin n → ℚ) (j : Fin k) :
    ((p.prepared lo hi)[j.val]?.getD (zeroJet n)).toJet=(p.expressions j).enclosure lo hi := by
  simp only [prepared,Array.getElem?_ofFn,j.isLt,↓reduceDIte,Option.getD_some,expressions]
  exact executeJets_eq p.code lo hi [] #[]
    (by intro i; simp [zeroJet,Scalar.enclosure,Expr.jet]) (p.outputs j)

theorem jets_eq {n k : ℕ} (p : CoefficientProgram n k) (lo hi : Fin n → ℚ) (j : Fin k) :
    p.jets lo hi j=(p.expressions j).enclosure lo hi := p.prepared_get lo hi j

theorem jets_contains {n k : ℕ} (p : CoefficientProgram n k) (lo hi : Fin n → ℚ)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (j : Fin k) :
    (p.jets lo hi j).value.Contains ((p.expressions j).eval x) ∧
      ∀ r,((p.jets lo hi j).column r).Contains (((p.expressions j).derivative r).eval x) := by
  rw [jets_eq]
  exact (p.expressions j).enclosure_contains lo hi hx

#print axioms jets_contains
end CoefficientProgram
end CatalanCore.Uniform.Decay.Machine.SolveAux
