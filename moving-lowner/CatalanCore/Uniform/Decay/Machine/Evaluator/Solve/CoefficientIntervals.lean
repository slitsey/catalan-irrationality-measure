module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientMap

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux
open CatalanCore.Uniform.Decay.CurveSign

structure ComplexEnclosure where
  re : RatInterval
  im : RatInterval

namespace ComplexEnclosure

def Contains (I : ComplexEnclosure) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im

def zero : ComplexEnclosure := ⟨RatInterval.point 0,RatInterval.point 0⟩
def add (I J : ComplexEnclosure) : ComplexEnclosure := ⟨I.re.add J.re,I.im.add J.im⟩
def neg (I : ComplexEnclosure) : ComplexEnclosure := ⟨I.re.scale (-1),I.im.scale (-1)⟩
def sub (I J : ComplexEnclosure) : ComplexEnclosure := add I (neg J)
def mul (I J : ComplexEnclosure) : ComplexEnclosure :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩

theorem contains_zero : zero.Contains 0 := by norm_num [Contains,zero,RatInterval.Contains,RatInterval.point]

theorem contains_add {I J : ComplexEnclosure} {z w : ℂ} (hI : I.Contains z) (hJ : J.Contains w) :
    (I.add J).Contains (z+w) :=
  ⟨RatInterval.contains_add hI.1 hJ.1,RatInterval.contains_add hI.2 hJ.2⟩

theorem contains_neg {I : ComplexEnclosure} {z : ℂ} (hI : I.Contains z) : (I.neg).Contains (-z) := by
  constructor
  · simpa only [neg,Complex.neg_re,Complex.neg_im,Rat.cast_neg,Rat.cast_one,neg_one_mul] using RatInterval.contains_scale hI.1 (-1)
  · simpa only [neg,Complex.neg_re,Complex.neg_im,Rat.cast_neg,Rat.cast_one,neg_one_mul] using RatInterval.contains_scale hI.2 (-1)

theorem contains_sub {I J : ComplexEnclosure} {z w : ℂ} (hI : I.Contains z) (hJ : J.Contains w) :
    (I.sub J).Contains (z-w) := by simpa only [sub,sub_eq_add_neg] using contains_add hI (contains_neg hJ)

theorem contains_mul {I J : ComplexEnclosure} {z w : ℂ} (hI : I.Contains z) (hJ : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  refine ⟨?_,?_⟩
  · simpa only [mul,Complex.mul_re] using RatInterval.contains_sub (RatInterval.contains_mul hI.1 hJ.1) (RatInterval.contains_mul hI.2 hJ.2)
  · simpa only [mul,Complex.mul_im] using
      RatInterval.contains_add (RatInterval.contains_mul hI.1 hJ.2) (RatInterval.contains_mul hI.2 hJ.1)

end ComplexEnclosure

abbrev IntervalPolynomial := List ComplexEnclosure

namespace IntervalPolynomial

def add : IntervalPolynomial → IntervalPolynomial → IntervalPolynomial
  | [],q => q
  | p,[] => p
  | a::p,b::q => a.add b::add p q

def neg (p : IntervalPolynomial) : IntervalPolynomial := p.map ComplexEnclosure.neg
def sub (p q : IntervalPolynomial) : IntervalPolynomial := add p (neg q)
def scale (a : ComplexEnclosure) (p : IntervalPolynomial) : IntervalPolynomial := p.map (ComplexEnclosure.mul a)

def mul : IntervalPolynomial → IntervalPolynomial → IntervalPolynomial
  | [],_ => []
  | a::p,q => add (scale a q) (ComplexEnclosure.zero::mul p q)

abbrev Encloses {n : ℕ} (x : Fin n → ℝ) (p : CoefficientPolynomial n) (I : IntervalPolynomial) : Prop :=
  List.Forall₂ (fun a B => B.Contains (a.eval x)) p I

theorem add_encloses {n : ℕ} {x : Fin n → ℝ} {p q : CoefficientPolynomial n} {I J : IntervalPolynomial}
    (hp : Encloses x p I) (hq : Encloses x q J) : Encloses x (CoefficientPolynomial.add p q) (add I J) := by
  induction hp generalizing q J with
  | nil => simpa only [CoefficientPolynomial.add,add] using hq
  | @cons a A p I ha hp ih =>
    cases hq with
    | nil => simpa only [CoefficientPolynomial.add,add] using (show Encloses x (a::p) (A::I) from List.Forall₂.cons ha hp)
    | cons hb hq =>
      exact List.Forall₂.cons (by simpa only [ComplexScalar.eval_add] using ComplexEnclosure.contains_add ha hb) (ih hq)

theorem neg_encloses {n : ℕ} {x : Fin n → ℝ} {p : CoefficientPolynomial n} {I : IntervalPolynomial}
    (hp : Encloses x p I) : Encloses x (CoefficientPolynomial.neg p) (neg I) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons ha hp ih =>
    exact List.Forall₂.cons (by simpa only [ComplexScalar.eval_neg] using ComplexEnclosure.contains_neg ha) ih

theorem sub_encloses {n : ℕ} {x : Fin n → ℝ} {p q : CoefficientPolynomial n} {I J : IntervalPolynomial}
    (hp : Encloses x p I) (hq : Encloses x q J) : Encloses x (CoefficientPolynomial.sub p q) (sub I J) :=
  add_encloses hp (neg_encloses hq)

theorem scale_encloses {n : ℕ} {x : Fin n → ℝ} {a : ComplexScalar n} {A : ComplexEnclosure}
    {p : CoefficientPolynomial n} {I : IntervalPolynomial} (ha : A.Contains (a.eval x)) (hp : Encloses x p I) :
    Encloses x (CoefficientPolynomial.scale a p) (scale A I) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons hb hp ih =>
    exact List.Forall₂.cons (by simpa only [ComplexScalar.eval_mul] using ComplexEnclosure.contains_mul ha hb) ih

theorem mul_encloses {n : ℕ} {x : Fin n → ℝ} {p q : CoefficientPolynomial n} {I J : IntervalPolynomial}
    (hp : Encloses x p I) (hq : Encloses x q J) : Encloses x (CoefficientPolynomial.mul p q) (mul I J) := by
  induction hp generalizing q J with
  | nil => exact List.Forall₂.nil
  | @cons a A p I ha hp ih =>
    exact add_encloses (scale_encloses ha hq)
      (List.Forall₂.cons (by simpa only [ComplexScalar.eval_zero] using ComplexEnclosure.contains_zero) (ih hq))

theorem getD_encloses {n : ℕ} {x : Fin n → ℝ} {p : CoefficientPolynomial n} {I : IntervalPolynomial}
    (hp : Encloses x p I) (k : ℕ) : (I.getD k ComplexEnclosure.zero).Contains ((p.getD k ComplexScalar.zero).eval x) := by
  induction hp generalizing k with
  | nil => simpa only [List.getD_nil,ComplexScalar.eval_zero] using ComplexEnclosure.contains_zero
  | cons ha hp ih => cases k with
    | zero => simpa only [List.getD_cons_zero] using ha
    | succ k => simpa only [List.getD_cons_succ] using ih k

end IntervalPolynomial
#print axioms IntervalPolynomial.mul_encloses
end CatalanCore.Uniform.Decay.Machine.SolveAux
