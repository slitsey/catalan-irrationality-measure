module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Scalar
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientProgram
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals.Coefficients CatalanCore.Uniform.Decay.CurveSign

/-- A complex coefficient given by two real polynomial expressions in the root unknowns. -/
structure ComplexScalar (n : ℕ) where
  re : Scalar n
  im : Scalar n

namespace ComplexScalar

def zero {n : ℕ} : ComplexScalar n := ⟨.const 0,.const 0⟩
def constant {n : ℕ} (a b : ℚ) : ComplexScalar n := ⟨.const a,.const b⟩
def parameter {n : ℕ} (j : Fin n) : ComplexScalar n := ⟨.param j,.const 0⟩
def add {n : ℕ} (a b : ComplexScalar n) : ComplexScalar n := ⟨.add a.re b.re,.add a.im b.im⟩
def neg {n : ℕ} (a : ComplexScalar n) : ComplexScalar n := ⟨.neg a.re,.neg a.im⟩
def sub {n : ℕ} (a b : ComplexScalar n) : ComplexScalar n := add a (neg b)
def mul {n : ℕ} (a b : ComplexScalar n) : ComplexScalar n :=
  ⟨.add (.mul a.re b.re) (.neg (.mul a.im b.im)),.add (.mul a.re b.im) (.mul a.im b.re)⟩
def derivative {n : ℕ} (a : ComplexScalar n) (j : Fin n) : ComplexScalar n :=
  ⟨a.re.derivative j,a.im.derivative j⟩

noncomputable def eval {n : ℕ} (a : ComplexScalar n) (x : Fin n → ℝ) : ℂ :=
  (a.re.eval x : ℂ)+(a.im.eval x : ℂ)*Complex.I

@[simp] theorem eval_zero {n : ℕ} (x : Fin n → ℝ) : (zero : ComplexScalar n).eval x=0 := by
  simp [zero,eval,Scalar.eval,Expr.value]
@[simp] theorem eval_constant {n : ℕ} (a b : ℚ) (x : Fin n → ℝ) :
    (constant a b : ComplexScalar n).eval x=(a : ℂ)+(b : ℂ)*Complex.I := by
  simp [constant,eval,Scalar.eval,Expr.value]
@[simp] theorem eval_add {n : ℕ} (a b : ComplexScalar n) (x : Fin n → ℝ) :
    (add a b).eval x=a.eval x+b.eval x := by
  simp only [add,eval,Scalar.eval,Expr.value,Complex.ofReal_add]; ring
@[simp] theorem eval_neg {n : ℕ} (a : ComplexScalar n) (x : Fin n → ℝ) :
    (neg a).eval x= -a.eval x := by
  simp only [neg,eval,Scalar.eval,Expr.value,Complex.ofReal_neg]; ring
@[simp] theorem eval_sub {n : ℕ} (a b : ComplexScalar n) (x : Fin n → ℝ) :
    (sub a b).eval x=a.eval x-b.eval x := by simp [sub,sub_eq_add_neg]
@[simp] theorem eval_mul {n : ℕ} (a b : ComplexScalar n) (x : Fin n → ℝ) :
    (mul a b).eval x=a.eval x*b.eval x := by
  simp only [mul,eval,Scalar.eval,Expr.value,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

end ComplexScalar

/-- Coefficients in increasing t-degree; arithmetic never expands in the unknowns. -/
abbrev CoefficientPolynomial (n : ℕ) := List (ComplexScalar n)

namespace CoefficientPolynomial

def add {n : ℕ} : CoefficientPolynomial n → CoefficientPolynomial n → CoefficientPolynomial n
  | [],q => q
  | p,[] => p
  | a::p,b::q => ComplexScalar.add a b::add p q

def neg {n : ℕ} (p : CoefficientPolynomial n) : CoefficientPolynomial n := p.map ComplexScalar.neg

def sub {n : ℕ} (p q : CoefficientPolynomial n) : CoefficientPolynomial n := add p (neg q)

def scale {n : ℕ} (a : ComplexScalar n) (p : CoefficientPolynomial n) : CoefficientPolynomial n :=
  p.map (ComplexScalar.mul a)

def mul {n : ℕ} : CoefficientPolynomial n → CoefficientPolynomial n → CoefficientPolynomial n
  | [],_ => []
  | a::p,q => add (scale a q) (ComplexScalar.zero::mul p q)

def pow {n : ℕ} (p : CoefficientPolynomial n) : ℕ → CoefficientPolynomial n
  | 0 => [ComplexScalar.constant 1 0]
  | k+1 => mul p (pow p k)

def derivative {n : ℕ} (p : CoefficientPolynomial n) (j : Fin n) : CoefficientPolynomial n :=
  p.map (fun a => a.derivative j)

noncomputable def eval {n : ℕ} : CoefficientPolynomial n → (Fin n → ℝ) → ℝ → ℂ
  | [],_,_ => 0
  | a::p,x,t => a.eval x+(t : ℂ)*eval p x t

@[simp] theorem eval_add {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) :
    eval (add p q) x t=eval p x t+eval q x t := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih => cases q with
    | nil => simp [add,eval]
    | cons b q => simp only [add,eval,ComplexScalar.eval_add,ih]; ring

@[simp] theorem eval_neg {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) :
    eval (neg p) x t= -eval p x t := by
  induction p with
  | nil => simp [neg,eval]
  | cons a p ih =>
    change (ComplexScalar.neg a).eval x+(t : ℂ)*eval (neg p) x t = -(a.eval x+(t : ℂ)*eval p x t)
    rw [ComplexScalar.eval_neg,ih]
    ring

@[simp] theorem eval_sub {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) :
    eval (sub p q) x t=eval p x t-eval q x t := by simp [sub,sub_eq_add_neg]

@[simp] theorem eval_scale {n : ℕ} (a : ComplexScalar n) (p : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) :
    eval (scale a p) x t=a.eval x*eval p x t := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih =>
    change (ComplexScalar.mul a b).eval x+(t : ℂ)*eval (scale a p) x t = a.eval x*(b.eval x+(t : ℂ)*eval p x t)
    rw [ComplexScalar.eval_mul,ih]
    ring

@[simp] theorem eval_mul {n : ℕ} (p q : CoefficientPolynomial n) (x : Fin n → ℝ) (t : ℝ) :
    eval (mul p q) x t=eval p x t*eval q x t := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => simp only [mul,eval_add,eval_scale,eval,ComplexScalar.eval_zero,ih]; ring

end CoefficientPolynomial

/-- Round outwards to even integers. Midpoints are integers, so coefficient
specialization introduces no large rational common denominator. -/
def integerHull (I : RatInterval) : RatInterval :=
  ⟨2*(⌊I.lo/2⌋ : ℤ),2*(⌈I.hi/2⌉ : ℤ)⟩

theorem integerHull_contains {I : RatInterval} {x : ℝ} (hx : I.Contains x) :
    (integerHull I).Contains x := by
  have hl : (2*(⌊I.lo/2⌋ : ℤ) : ℚ)≤I.lo := by
    have h := Int.floor_le (I.lo/2)
    linarith
  have hh : I.hi≤(2*(⌈I.hi/2⌉ : ℤ) : ℚ) := by
    have h := Int.le_ceil (I.hi/2)
    linarith
  have hlR : ((integerHull I).lo : ℝ) ≤ (I.lo : ℝ) := by
    change ((2*(⌊I.lo/2⌋ : ℤ) : ℚ) : ℝ) ≤ (I.lo : ℝ)
    exact_mod_cast hl
  have hhR : (I.hi : ℝ) ≤ ((integerHull I).hi : ℝ) := by
    change (I.hi : ℝ) ≤ ((2*(⌈I.hi/2⌉ : ℤ) : ℚ) : ℝ)
    exact_mod_cast hh
  exact ⟨hlR.trans hx.1,hx.2.trans hhR⟩

/-- A program's symbolic outputs are retained only as mathematical semantics. -/
structure CertifiedCoefficientProgram (n k : ℕ) (coefficients : Fin k → Scalar n) where
  program : CoefficientProgram n k
  expressions_eq : program.expressions=coefficients

/-- A coefficient kernel composed with a polynomial coefficient map. -/
structure CoefficientSlot (n : ℕ) where
  layout : Layout
  coefficients : Fin layout.parameterCount → Scalar n
  normalizer : ℚ×ℚ
  amplitude : ℚ
  directionalAmplitude : Fin n → ℚ
  amplitude_pos : 0 < amplitude
  directionalAmplitude_pos : ∀ j, 0 < directionalAmplitude j
  normalizer_ne : normalizer.1 ≠ 0 ∨ normalizer.2 ≠ 0
  integerBoxes : Bool := false
  compiled : Option (CertifiedCoefficientProgram n layout.parameterCount coefficients) := none

namespace CoefficientSlot

def descriptor {n : ℕ} (S : CoefficientSlot n) : CurveIntegral S.layout.parameterCount :=
  Lowner.Integrals.Coefficients.descriptor S.layout S.normalizer S.amplitude

noncomputable def map {n : ℕ} (S : CoefficientSlot n) (x : Fin n → ℝ) : Fin S.layout.parameterCount → ℝ :=
  fun k => (S.coefficients k).eval x

def jets {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) : Fin S.layout.parameterCount → Expr.Jet n :=
  match S.compiled with
  | none => cacheFin S.layout.parameterCount (fun k => (S.coefficients k).enclosure lo hi)
  | some c => c.program.jets lo hi

theorem jets_eq {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (k : Fin S.layout.parameterCount) :
    S.jets lo hi k=(S.coefficients k).enclosure lo hi := by
  cases h : S.compiled with
  | none => simp only [jets,h,cacheFin_eq]
  | some c =>
    simp only [jets,h]
    rw [c.program.jets_eq,c.expressions_eq]

def box {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) : Fin S.layout.parameterCount → RatInterval :=
  let d := S.jets lo hi
  cacheFin S.layout.parameterCount (fun k => if S.integerBoxes then integerHull (d k).value else (d k).value)

def directionBox {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (j : Fin n) : Fin S.layout.parameterCount → RatInterval :=
  let d := S.jets lo hi
  cacheFin S.layout.parameterCount (fun k => (d k).column j)

noncomputable def direction {n : ℕ} (S : CoefficientSlot n) (x : Fin n → ℝ) (j : Fin n) : Fin S.layout.parameterCount → ℝ :=
  fun k => ((S.coefficients k).derivative j).eval x

theorem box_contains {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) {x : Fin n → ℝ}
    (hx : InBox lo hi x) (k : Fin S.layout.parameterCount) : (S.box lo hi k).Contains (S.map x k) := by
  simp only [box,cacheFin_eq,jets_eq]
  split
  · exact integerHull_contains (((S.coefficients k).enclosure_contains lo hi hx).1)
  · exact ((S.coefficients k).enclosure_contains lo hi hx).1

theorem directionBox_contains {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) {x : Fin n → ℝ}
    (hx : InBox lo hi x) (k : Fin S.layout.parameterCount) (j : Fin n) :
    (S.directionBox lo hi j k).Contains (S.direction x j k) := by
  simpa only [directionBox,cacheFin_eq,jets_eq,direction] using ((S.coefficients k).enclosure_contains lo hi hx).2 j

/-- Concrete prepared output data. Numerical consumers hoist this Array before
forming any coordinate-selection functions. -/
def preparedRaw {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) : Array (CoefficientProgram.CachedJet n) :=
  match S.compiled with
  | none => Array.ofFn (fun k : Fin S.layout.parameterCount => CoefficientProgram.CachedJet.ofJet ((S.coefficients k).enclosure lo hi))
  | some c => c.program.prepared lo hi

theorem preparedRaw_get {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (k : Fin S.layout.parameterCount) :
    ((S.preparedRaw lo hi)[k.val]?.getD (CoefficientProgram.zeroJet n)).toJet=(S.coefficients k).enclosure lo hi := by
  cases h : S.compiled with
  | none => simp only [preparedRaw,h,Array.getElem?_ofFn,k.isLt,↓reduceDIte,Option.getD_some,CoefficientProgram.CachedJet.ofJet_toJet]
  | some c =>
    simp only [preparedRaw,h]
    rw [c.program.prepared_get,c.expressions_eq]

def boxArray {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) : Array RatInterval :=
  let d := S.preparedRaw lo hi
  Array.ofFn (fun k : Fin S.layout.parameterCount =>
    let J := d[k.val]?.getD (CoefficientProgram.zeroJet n)
    if S.integerBoxes then integerHull J.value else J.value)

def directionArray {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (j : Fin n) : Array RatInterval :=
  let d := S.preparedRaw lo hi
  Array.ofFn (fun k : Fin S.layout.parameterCount => (d[k.val]?.getD (CoefficientProgram.zeroJet n)).column j)

theorem boxArray_get_eq {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (k : Fin S.layout.parameterCount) :
    (S.boxArray lo hi)[k.val]?.getD (RatInterval.point 0)=S.box lo hi k := by
  simp only [boxArray,Array.getElem?_ofFn,k.isLt,↓reduceDIte,Option.getD_some,box,cacheFin_eq,jets_eq]
  have h := congrArg Expr.Jet.value (S.preparedRaw_get lo hi k)
  dsimp only [CoefficientProgram.CachedJet.toJet] at h
  rw [h]

theorem directionArray_get_eq {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (j : Fin n) (k : Fin S.layout.parameterCount) :
    (S.directionArray lo hi j)[k.val]?.getD (RatInterval.point 0)=S.directionBox lo hi j k := by
  simp only [directionArray,Array.getElem?_ofFn,k.isLt,↓reduceDIte,Option.getD_some,directionBox,cacheFin_eq,jets_eq]
  have h := congrArg (fun d : Expr.Jet n => d.column j) (S.preparedRaw_get lo hi k)
  exact h

theorem boxArray_contains {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) {x : Fin n → ℝ}
    (hx : InBox lo hi x) (k : Fin S.layout.parameterCount) :
    ((S.boxArray lo hi)[k.val]?.getD (RatInterval.point 0)).Contains (S.map x k) := by
  rw [boxArray_get_eq]
  exact S.box_contains lo hi hx k

end CoefficientSlot

#print axioms CoefficientSlot.box_contains
#print axioms CoefficientSlot.directionBox_contains

end CatalanCore.Uniform.Decay.Machine.SolveAux
