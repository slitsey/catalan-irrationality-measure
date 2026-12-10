module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.GeometryPolynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelDivision
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Numbers.Box Lowner.Numbers.Box.DivisionLists
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

/-- An implementation may fix its rounding precision in these operations. -/
structure Arithmetic where
  rational : ℚ → Ball
  imaginary : Ball
  time : ℚ → ℚ → Ball
  add : Ball → Ball → Ball
  neg : Ball → Ball
  mul : Ball → Ball → Ball

namespace Arithmetic
structure Sound (A : Arithmetic) : Prop where
  rational : ∀a h q,Ball.Encloses a h (A.rational q) (fun _ => (q : ℂ))
  imaginary : ∀a h,Ball.Encloses a h A.imaginary (fun _ => Complex.I)
  time : ∀a h,Ball.Encloses a h (A.time a h) (fun t => (t : ℂ))
  add : ∀a h p q f g,Ball.Encloses a h p f → Ball.Encloses a h q g →
    Ball.Encloses a h (A.add p q) (fun t => f t+g t)
  neg : ∀a h p f,Ball.Encloses a h p f → Ball.Encloses a h (A.neg p) (fun t => -f t)
  mul : ∀a h p q f g,Ball.Encloses a h p f → Ball.Encloses a h q g →
    Ball.Encloses a h (A.mul p q) (fun t => f t*g t)

def sub (A : Arithmetic) (p q : Ball) : Ball := A.add p (A.neg q)
def pow (A : Arithmetic) (p : Ball) : ℕ → Ball
  | 0 => A.rational 1
  | k+1 => A.mul p (A.pow p k)
def sum (A : Arithmetic) : List Ball → Ball
  | [] => A.rational 0
  | p::ps => A.add p (A.sum ps)
def product (A : Arithmetic) : List Ball → Ball
  | [] => A.rational 1
  | p::ps => A.mul p (A.product ps)

theorem encloses_congr {a h : ℚ} {p : Ball} {f g : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) (he : ∀t,f t=g t) : Ball.Encloses a h p g := by
  intro t ht u hu heq
  rw [←he t]
  exact hf t ht u hu heq

theorem Sound.sub {A : Arithmetic} (H : A.Sound) {a h : ℚ} {p q : Ball} {f g : ℝ → ℂ}
    (hp : Ball.Encloses a h p f) (hq : Ball.Encloses a h q g) :
    Ball.Encloses a h (A.sub p q) (fun t => f t-g t) := by
  simpa only [Arithmetic.sub,sub_eq_add_neg] using H.add a h p (A.neg q) f (fun t => -g t) hp (H.neg a h q g hq)

theorem Sound.pow {A : Arithmetic} (H : A.Sound) {a h : ℚ} {p : Ball} {f : ℝ → ℂ}
    (hp : Ball.Encloses a h p f) (k : ℕ) : Ball.Encloses a h (A.pow p k) (fun t => (f t)^k) := by
  induction k with
  | zero => simpa only [Arithmetic.pow,pow_zero,Rat.cast_one] using H.rational a h 1
  | succ k ih => simpa only [Arithmetic.pow,pow_succ'] using H.mul a h p (A.pow p k) f (fun t => (f t)^k) hp ih

theorem Sound.sum {A : Arithmetic} (H : A.Sound) {a h : ℚ} {ps : List Ball} {fs : List (ℝ → ℂ)}
    (hs : List.Forall₂ (Ball.Encloses a h) ps fs) :
    Ball.Encloses a h (A.sum ps) (fun t => (fs.map (fun f => f t)).sum) := by
  induction hs with
  | nil => simpa only [Arithmetic.sum,List.map_nil,List.sum_nil,Rat.cast_zero] using H.rational a h 0
  | cons h hs ih => simpa only [Arithmetic.sum,List.map_cons,List.sum_cons] using H.add _ _ _ _ _ _ h ih

theorem Sound.product {A : Arithmetic} (H : A.Sound) {a h : ℚ} {ps : List Ball} {fs : List (ℝ → ℂ)}
    (hs : List.Forall₂ (Ball.Encloses a h) ps fs) :
    Ball.Encloses a h (A.product ps) (fun t => (fs.map (fun f => f t)).prod) := by
  induction hs with
  | nil => simpa only [Arithmetic.product,List.map_nil,List.prod_nil,Rat.cast_one] using H.rational a h 1
  | cons h hs ih => simpa only [Arithmetic.product,List.map_cons,List.prod_cons] using H.mul _ _ _ _ _ _ h ih

def scalar {n : ℕ} (A : Arithmetic) (parameters : Fin n → Ball) : Scalar n → Ball
  | .const q => A.rational q
  | .param j => parameters j
  | .integral j => Fin.elim0 j
  | .add p q => A.add (A.scalar parameters p) (A.scalar parameters q)
  | .mul p q => A.mul (A.scalar parameters p) (A.scalar parameters q)
  | .neg p => A.neg (A.scalar parameters p)

theorem Sound.scalar {n : ℕ} {A : Arithmetic} (H : A.Sound) (parameters : Fin n → Ball)
    (x : Fin n → ℝ) (a h : ℚ) (hx : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (e : Scalar n) : Ball.Encloses a h (A.scalar parameters e) (fun _ => (e.eval x : ℂ)) := by
  induction e with
  | const q => simpa only [Arithmetic.scalar,Scalar.eval,Expr.value,Complex.ofReal_ratCast] using H.rational a h q
  | param j => exact hx j
  | integral j => exact Fin.elim0 j
  | add p q hp hq => simpa only [Arithmetic.scalar,Scalar.eval,Expr.value,Complex.ofReal_add] using H.add a h _ _ _ _ hp hq
  | mul p q hp hq => simpa only [Arithmetic.scalar,Scalar.eval,Expr.value,Complex.ofReal_mul] using H.mul a h _ _ _ _ hp hq
  | neg p hp => simpa only [Arithmetic.scalar,Scalar.eval,Expr.value,Complex.ofReal_neg] using H.neg a h _ _ hp

def complex {n : ℕ} (A : Arithmetic) (parameters : Fin n → Ball) (z : ComplexScalar n) : Ball :=
  A.add (A.scalar parameters z.re) (A.mul (A.scalar parameters z.im) A.imaginary)

theorem Sound.complex {n : ℕ} {A : Arithmetic} (H : A.Sound) (parameters : Fin n → Ball)
    (x : Fin n → ℝ) (a h : ℚ) (hx : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (z : ComplexScalar n) : Ball.Encloses a h (A.complex parameters z) (fun _ => z.eval x) :=
  H.add a h _ _ _ _ (H.scalar parameters x a h hx z.re)
    (H.mul a h _ _ _ _ (H.scalar parameters x a h hx z.im) (H.imaginary a h))

def polynomial {n : ℕ} (A : Arithmetic) (parameters : Fin n → Ball) (z : Ball) : CoefficientPolynomial n → Ball
  | [] => A.rational 0
  | c::cs => A.add (A.complex parameters c) (A.mul z (A.polynomial parameters z cs))

theorem Sound.polynomial {n : ℕ} {A : Arithmetic} (H : A.Sound) (parameters : Fin n → Ball)
    (x : Fin n → ℝ) (a h : ℚ) (hx : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (z : Ball) (Z : ℝ → ℂ) (hz : Ball.Encloses a h z Z) (p : CoefficientPolynomial n) :
    Ball.Encloses a h (A.polynomial parameters z p) (fun t => p.evalComplex x (Z t)) := by
  induction p with
  | nil => simpa only [Arithmetic.polynomial,CoefficientPolynomial.evalComplex,Rat.cast_zero] using H.rational a h 0
  | cons c cs ih => exact H.add a h _ _ _ _ (H.complex parameters x a h hx c) (H.mul a h _ _ _ _ hz ih)

/-- The direct kernel ball keeps the geometry parameters correlated throughout
Horner evaluation. The existing exact cancellation identity supplies its meaning. -/
theorem Sound.kernel {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    {A : Arithmetic} (H : A.Sound) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (parameters : Fin B.dimension → Ball) (x : Fin B.dimension → ℝ) (a h : ℚ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2)
    (hp : ∀j,Ball.Encloses a h (parameters j) (fun _ => (x j : ℂ)))
    (z : Ball) (Z : ℝ → ℂ) (hz : Ball.Encloses a h z Z) :
    Ball.Encloses a h (A.polynomial parameters z B.geometry.kernel)
      (fun t => ((Lowner.Integrals.canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).eval (Z t)) := by
  have hk := B.kernel_polynomial lo hi x hx hrows ha hheads
  exact encloses_congr (H.polynomial parameters x a h hp z Z hz B.geometry.kernel)
    (fun t => by rw [←interpret_eval, hk])

#print axioms Sound.scalar
#print axioms Sound.polynomial
#print axioms Sound.kernel
end Arithmetic
end CatalanCore.Uniform.Decay.Machine.Direct
