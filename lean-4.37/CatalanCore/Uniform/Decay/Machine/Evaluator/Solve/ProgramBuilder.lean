module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientProgram

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux.CoefficientProgram

/-- Absolute registers are stable while instructions are appended. Emission
converts them to offsets in the evaluator's previous-results stack. -/
abbrev Register := ℕ
abbrev ComplexRegister := Register×Register
abbrev PolynomialRegisters := List ComplexRegister

structure BuildState (n : ℕ) where
  reverseCode : List (Instruction n) := [.constant 1,.constant 0]
  count : ℕ := 2
  constants : List (ℚ×Register) := [(1,1),(0,0)]

abbrev Builder (n : ℕ) (α : Type) := StateM (BuildState n) α

def relative {n : ℕ} (count : ℕ) : Instruction n → Instruction n
  | .constant q => .constant q
  | .parameter j => .parameter j
  | .add a b => .add (count-1-a) (count-1-b)
  | .multiply a b => .multiply (count-1-a) (count-1-b)
  | .negate a => .negate (count-1-a)

def emit {n : ℕ} (i : Instruction n) : Builder n Register := fun s =>
  (s.count,{s with reverseCode:=relative s.count i::s.reverseCode,count:=s.count+1})

def constant {n : ℕ} (q : ℚ) : Builder n Register := do
  let s ← get
  match s.constants.find? (fun p => p.1=q) with
  | some p => pure p.2
  | none =>
    let r ← emit (.constant q)
    modify fun s => {s with constants:=(q,r)::s.constants}
    pure r

def parameter {n : ℕ} (j : Fin n) : Builder n Register := emit (.parameter j)

def scalarAdd {n : ℕ} (a b : Register) : Builder n Register :=
  if a=0 then pure b else if b=0 then pure a else emit (.add a b)

def scalarMul {n : ℕ} (a b : Register) : Builder n Register :=
  if a=0 ∨ b=0 then pure 0 else if a=1 then pure b else if b=1 then pure a else emit (.multiply a b)

def scalarNeg {n : ℕ} (a : Register) : Builder n Register :=
  if a=0 then pure 0 else emit (.negate a)

def complexConstant {n : ℕ} (a b : ℚ) : Builder n ComplexRegister := do
  let r ← constant a
  let i ← constant b
  pure (r,i)

def complexAdd {n : ℕ} (a b : ComplexRegister) : Builder n ComplexRegister := do
  let r ← scalarAdd a.1 b.1
  let i ← scalarAdd a.2 b.2
  pure (r,i)

def complexNeg {n : ℕ} (a : ComplexRegister) : Builder n ComplexRegister := do
  let r ← scalarNeg a.1
  let i ← scalarNeg a.2
  pure (r,i)

def complexSub {n : ℕ} (a b : ComplexRegister) : Builder n ComplexRegister := do
  complexAdd a (← complexNeg b)

def complexMul {n : ℕ} (a b : ComplexRegister) : Builder n ComplexRegister := do
  let rr ← scalarMul a.1 b.1
  let ii ← scalarMul a.2 b.2
  let ri ← scalarMul a.1 b.2
  let ir ← scalarMul a.2 b.1
  let r ← scalarAdd rr (← scalarNeg ii)
  let i ← scalarAdd ri ir
  pure (r,i)

namespace PolynomialRegisters

def add {n : ℕ} : PolynomialRegisters → PolynomialRegisters → Builder n PolynomialRegisters
  | [],q => pure q
  | p,[] => pure p
  | a::p,b::q => do
    let c ← complexAdd a b
    pure (c::(← add p q))

def neg {n : ℕ} (p : PolynomialRegisters) : Builder n PolynomialRegisters := p.mapM complexNeg

def sub {n : ℕ} (p q : PolynomialRegisters) : Builder n PolynomialRegisters := do add p (← neg q)

def scale {n : ℕ} (a : ComplexRegister) (p : PolynomialRegisters) : Builder n PolynomialRegisters := p.mapM (complexMul a)

def mul {n : ℕ} : PolynomialRegisters → PolynomialRegisters → Builder n PolynomialRegisters
  | [],_ => pure []
  | a::p,q => do
    let aq ← scale a q
    let rest ← mul p q
    add aq ((0,0)::rest)

def pow {n : ℕ} (p : PolynomialRegisters) : ℕ → Builder n PolynomialRegisters
  | 0 => pure [(1,0)]
  | k+1 => do mul p (← pow p k)

def compose {n : ℕ} : PolynomialRegisters → PolynomialRegisters → Builder n PolynomialRegisters
  | [],_ => pure []
  | [a],_ => pure [a]
  | a::b::p,q => do
    let rest ← compose (b::p) q
    add [a] (← mul q rest)

def zDerivative {n : ℕ} (p : PolynomialRegisters) : Builder n PolynomialRegisters :=
  (p.drop 1).zipIdx.mapM (fun (a,j) => do complexMul (← complexConstant (j+1) 0) a)

def divideMonic {n : ℕ} (p d : PolynomialRegisters) (degree : ℕ) :
    Builder n (PolynomialRegisters×PolynomialRegisters) := do
  let count := p.length-degree
  let (q,r) ← (List.range count).reverse.foldlM (fun (q,r) j => do
    let c := r.getD (degree+j) (0,0)
    let term ← scale c d
    let r' ← sub r (List.replicate j (0,0)++term)
    pure (q.set j c,r')) (List.replicate count (0,0),p)
  pure (q,r.take degree)

end PolynomialRegisters

/-- Final output coordinates are also backward offsets. -/
def finish {n k : ℕ} (s : BuildState n) (outputs : Fin k → Register) : CoefficientProgram n k :=
  ⟨s.reverseCode.reverse,fun j => s.count-1-outputs j⟩

end CatalanCore.Uniform.Decay.Machine.SolveAux.CoefficientProgram
