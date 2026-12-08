module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientMap
public import Mathlib.Data.List.GetD

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals.Coefficients

namespace CoefficientPolynomial

def flatten {n : ℕ} (p : CoefficientPolynomial n) : List (Scalar n) :=
  p.flatMap (fun a => [a.re,a.im])

@[simp] theorem flatten_length {n : ℕ} (p : CoefficientPolynomial n) : (flatten p).length=2*p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [flatten,List.flatMap_cons,ih]; omega

@[simp] theorem flatten_append {n : ℕ} (p q : CoefficientPolynomial n) : flatten (p++q)=flatten p++flatten q := by
  simp [flatten,List.flatMap_append]

theorem flatten_get_re {n : ℕ} (p : CoefficientPolynomial n) (i : Fin p.length) :
    (flatten p).getD (2*i.val) (.const 0)=(p.get i).re := by
  induction p with
  | nil => exact Fin.elim0 i
  | cons a p ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero => rfl
    | succ i =>
      change (flatten p).getD (2*i) (.const 0)=(p.get ⟨i,by simpa using hi⟩).re
      exact ih ⟨i,by simpa using hi⟩

theorem flatten_get_im {n : ℕ} (p : CoefficientPolynomial n) (i : Fin p.length) :
    (flatten p).getD (2*i.val+1) (.const 0)=(p.get i).im := by
  induction p with
  | nil => exact Fin.elim0 i
  | cons a p ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero => rfl
    | succ i =>
      change (flatten p).getD (2*i+1) (.const 0)=(p.get ⟨i,by simpa using hi⟩).im
      exact ih ⟨i,by simpa using hi⟩

end CoefficientPolynomial

/-- Convert three coefficient-polynomial lists to the evaluator's linear coefficient tuple. -/
def coefficientLayout {n : ℕ} (R B D : CoefficientPolynomial n) : Layout := ⟨R.length,B.length,D.length⟩

def coefficientTuple {n : ℕ} (R B D : CoefficientPolynomial n) : Fin (coefficientLayout R B D).parameterCount → Scalar n :=
  fun k => (CoefficientPolynomial.flatten (R++B++D)).getD k.val (.const 0)

theorem coefficientTuple_index {n : ℕ} (R B D : CoefficientPolynomial n) (b : Block)
    (k : Fin ((coefficientLayout R B D).count b)) (im : Bool) :
    coefficientTuple R B D ((coefficientLayout R B D).index b k im) =
      let p := match b with | .radicand => R | .numerator => B | .denominator => D
      if im then (p.getD k.val ComplexScalar.zero).im else (p.getD k.val ComplexScalar.zero).re := by
  cases b <;> cases im
  all_goals dsimp only [coefficientLayout,Layout.count] at k
  all_goals simp only [coefficientTuple,coefficientLayout,Layout.index,Layout.offset,Layout.count,
    Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Nat.zero_add,CoefficientPolynomial.flatten_append,List.append_assoc]
  · rw [List.getD_append _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; have := k.isLt; omega)]
    simpa only [List.getD_eq_get R ComplexScalar.zero k] using CoefficientPolynomial.flatten_get_re R k
  · rw [List.getD_append _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; have := k.isLt; omega)]
    simpa only [List.getD_eq_get R ComplexScalar.zero k] using CoefficientPolynomial.flatten_get_im R k
  · rw [List.getD_append_right _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; omega)]
    have he : 2*(R.length+k.val)-(CoefficientPolynomial.flatten R).length=2*k.val := by simp only [CoefficientPolynomial.flatten_length]; omega
    rw [he,List.getD_append _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; have := k.isLt; omega)]
    simpa only [List.getD_eq_get B ComplexScalar.zero k] using CoefficientPolynomial.flatten_get_re B k
  · rw [List.getD_append_right _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; omega)]
    have he : 2*(R.length+k.val)+1-(CoefficientPolynomial.flatten R).length=2*k.val+1 := by simp only [CoefficientPolynomial.flatten_length]; omega
    rw [he,List.getD_append _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; have := k.isLt; omega)]
    simpa only [List.getD_eq_get B ComplexScalar.zero k] using CoefficientPolynomial.flatten_get_im B k
  · rw [List.getD_append_right _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; omega)]
    have he : 2*(R.length+B.length+k.val)-(CoefficientPolynomial.flatten R).length=2*(B.length+k.val) := by simp only [CoefficientPolynomial.flatten_length]; omega
    rw [he,List.getD_append_right _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; omega)]
    have he' : 2*(B.length+k.val)-(CoefficientPolynomial.flatten B).length=2*k.val := by simp only [CoefficientPolynomial.flatten_length]; omega
    rw [he']
    simpa only [List.getD_eq_get D ComplexScalar.zero k] using CoefficientPolynomial.flatten_get_re D k
  · rw [List.getD_append_right _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; omega)]
    have he : 2*(R.length+B.length+k.val)+1-(CoefficientPolynomial.flatten R).length=2*(B.length+k.val)+1 := by simp only [CoefficientPolynomial.flatten_length]; omega
    rw [he,List.getD_append_right _ _ _ _ (by simp only [CoefficientPolynomial.flatten_length]; omega)]
    have he' : 2*(B.length+k.val)+1-(CoefficientPolynomial.flatten B).length=2*k.val+1 := by simp only [CoefficientPolynomial.flatten_length]; omega
    rw [he']
    simpa only [List.getD_eq_get D ComplexScalar.zero k] using CoefficientPolynomial.flatten_get_im D k

namespace CoefficientSlot

/-- Extract a block of polynomial coefficients from a slot's coordinate map. -/
def polynomial {n : ℕ} (S : CoefficientSlot n) (b : Block) : CoefficientPolynomial n :=
  List.ofFn (fun k : Fin (S.layout.count b) =>
    ⟨S.coefficients (S.layout.index b k false),S.coefficients (S.layout.index b k true)⟩)

/-- Directional numerator and denominator are coefficient arithmetic, so the evaluator
still receives literal term lists linear in their new coefficient coordinates. -/
def directionPolynomials {n : ℕ} (S : CoefficientSlot n) (j : Fin n) :
    CoefficientPolynomial n × CoefficientPolynomial n × CoefficientPolynomial n :=
  let R := S.polynomial .radicand
  let B := S.polynomial .numerator
  let D := S.polynomial .denominator
  let dR := R.derivative j
  let dB := B.derivative j
  let dD := D.derivative j
  let two : ComplexScalar n := .constant 2 0
  let U := CoefficientPolynomial.sub
    (CoefficientPolynomial.scale two (CoefficientPolynomial.mul R
      (CoefficientPolynomial.sub (CoefficientPolynomial.mul dB D) (CoefficientPolynomial.mul B dD))))
    (CoefficientPolynomial.mul (CoefficientPolynomial.mul B D) dR)
  let V := CoefficientPolynomial.scale two (CoefficientPolynomial.mul (CoefficientPolynomial.mul D D) R)
  (R,U,V)

def directional {n : ℕ} (S : CoefficientSlot n) (j : Fin n) : CoefficientSlot n :=
  let (R,U,V) := S.directionPolynomials j
  { layout := coefficientLayout R U V
    coefficients := coefficientTuple R U V
    normalizer := S.normalizer
    amplitude := S.directionalAmplitude j
    directionalAmplitude := S.directionalAmplitude
    amplitude_pos := S.directionalAmplitude_pos j
    directionalAmplitude_pos := S.directionalAmplitude_pos
    normalizer_ne := S.normalizer_ne
    integerBoxes := S.integerBoxes }

end CoefficientSlot

#print axioms coefficientTuple_index

end CatalanCore.Uniform.Decay.Machine.SolveAux
