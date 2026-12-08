module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientIntervals
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.DirectionalValues
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.ReferenceCheck
public import Mathlib.Data.List.Forall2

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux
open Lowner.Integrals.Coefficients CatalanCore.Uniform.Decay.CurveSign

structure CoefficientSource (n k : ℕ) where
  data : Array (CoefficientProgram.CachedJet n)
  integerBoxes : Bool

namespace CoefficientSource

def value {n k : ℕ} (c : CoefficientSource n k) (i : Fin k) : RatInterval :=
  let J := c.data[i.val]?.getD (CoefficientProgram.zeroJet n)
  if c.integerBoxes then integerHull J.value else J.value

def column {n k : ℕ} (c : CoefficientSource n k) (i : Fin k) (j : Fin n) : RatInterval :=
  let J := c.data[i.val]?.getD (CoefficientProgram.zeroJet n)
  if c.integerBoxes then integerHull (J.column j) else J.column j

end CoefficientSource

namespace CoefficientSlot

def source {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) : CoefficientSource n S.layout.parameterCount :=
  ⟨S.preparedRaw lo hi,S.integerBoxes⟩

theorem source_value_contains {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (k : Fin S.layout.parameterCount) :
    ((S.source lo hi).value k).Contains ((S.coefficients k).eval x) := by
  have h := congrArg Expr.Jet.value (S.preparedRaw_get lo hi k)
  dsimp only [CoefficientProgram.CachedJet.toJet] at h
  simp only [source,CoefficientSource.value]
  rw [h]
  by_cases hb : S.integerBoxes=true
  · simpa only [hb,ite_true] using integerHull_contains ((S.coefficients k).enclosure_contains lo hi hx).1
  · simpa only [hb,Bool.false_eq_true,ite_false] using ((S.coefficients k).enclosure_contains lo hi hx).1

theorem source_column_contains {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (k : Fin S.layout.parameterCount) (j : Fin n) :
    ((S.source lo hi).column k j).Contains (((S.coefficients k).derivative j).eval x) := by
  have h := congrArg (fun d : Expr.Jet n => d.column j) (S.preparedRaw_get lo hi k)
  dsimp only [CoefficientProgram.CachedJet.toJet] at h
  simp only [source,CoefficientSource.column]
  rw [h]
  by_cases hb : S.integerBoxes=true
  · simpa only [hb,ite_true] using integerHull_contains (((S.coefficients k).enclosure_contains lo hi hx).2 j)
  · simpa only [hb,Bool.false_eq_true,ite_false] using ((S.coefficients k).enclosure_contains lo hi hx).2 j

def sourcePolynomial {n : ℕ} (S : CoefficientSlot n) (c : CoefficientSource n S.layout.parameterCount) (b : Block) : IntervalPolynomial :=
  List.ofFn (fun k : Fin (S.layout.count b) =>
    ⟨c.value (S.layout.index b k false),c.value (S.layout.index b k true)⟩)

def sourceDerivativePolynomial {n : ℕ} (S : CoefficientSlot n) (c : CoefficientSource n S.layout.parameterCount)
    (b : Block) (j : Fin n) : IntervalPolynomial :=
  List.ofFn (fun k : Fin (S.layout.count b) =>
    ⟨c.column (S.layout.index b k false) j,c.column (S.layout.index b k true) j⟩)

end CoefficientSlot

namespace IntervalPolynomial

theorem encloses_ofFn {n m : ℕ} {x : Fin n → ℝ} (p : Fin m → ComplexScalar n) (I : Fin m → ComplexEnclosure)
    (h : ∀k,(I k).Contains ((p k).eval x)) : Encloses x (List.ofFn p) (List.ofFn I) := by
  induction m with
  | zero => exact List.Forall₂.nil
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih (fun k => p k.succ) (fun k => I k.succ) (fun k => h k.succ))

def flatten (I : IntervalPolynomial) : List RatInterval := I.flatMap (fun a => [a.re,a.im])

theorem flatten_encloses {n : ℕ} {x : Fin n → ℝ} {p : CoefficientPolynomial n} {I : IntervalPolynomial}
    (h : Encloses x p I) :
    List.Forall₂ (fun (a : Scalar n) B => B.Contains (a.eval x)) (CoefficientPolynomial.flatten p) (flatten I) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons ha h ih =>
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ ih)
    · simpa only [ComplexScalar.eval_re] using ha.1
    · simpa only [ComplexScalar.eval_im] using ha.2

theorem scalar_getD_encloses {n : ℕ} {x : Fin n → ℝ} {p : List (Scalar n)} {I : List RatInterval}
    (h : List.Forall₂ (fun (a : Scalar n) B => B.Contains (a.eval x)) p I) (k : ℕ) :
    (I.getD k (RatInterval.point 0)).Contains ((p.getD k (.const 0)).eval x) := by
  induction h generalizing k with
  | nil => simpa [Scalar.eval,Expr.value] using RatInterval.contains_point 0
  | cons ha h ih => cases k with
    | zero => simpa only [List.getD_cons_zero] using ha
    | succ k => simpa only [List.getD_cons_succ] using ih k

end IntervalPolynomial

namespace CoefficientSlot

theorem sourcePolynomial_encloses {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (b : Block) :
    IntervalPolynomial.Encloses x (S.polynomial b) (S.sourcePolynomial (S.source lo hi) b) := by
  apply IntervalPolynomial.encloses_ofFn
  intro k
  constructor
  · simpa only [ComplexScalar.eval_re] using S.source_value_contains lo hi hx (S.layout.index b k false)
  · simpa only [ComplexScalar.eval_im] using S.source_value_contains lo hi hx (S.layout.index b k true)

theorem sourceDerivativePolynomial_encloses {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (b : Block) (j : Fin n) :
    IntervalPolynomial.Encloses x ((S.polynomial b).derivative j) (S.sourceDerivativePolynomial (S.source lo hi) b j) := by
  simp only [polynomial,CoefficientPolynomial.derivative,List.map_ofFn,sourceDerivativePolynomial]
  apply IntervalPolynomial.encloses_ofFn
  intro k
  constructor
  · simpa only [Function.comp_apply,ComplexScalar.eval_re,ComplexScalar.derivative] using S.source_column_contains lo hi hx (S.layout.index b k false) j
  · simpa only [Function.comp_apply,ComplexScalar.eval_im,ComplexScalar.derivative] using S.source_column_contains lo hi hx (S.layout.index b k true) j

end CoefficientSlot

structure DirectionBoxData where
  radicand : IntervalPolynomial
  numerator : IntervalPolynomial
  denominator : IntervalPolynomial
  integerBoxes : Bool

namespace DirectionBoxData

def layout (d : DirectionBoxData) : Layout := ⟨d.radicand.length,d.numerator.length,d.denominator.length⟩

def intervals (d : DirectionBoxData) : Fin d.layout.parameterCount → RatInterval :=
  let xs := IntervalPolynomial.flatten (d.radicand++d.numerator++d.denominator)
  cacheFin d.layout.parameterCount (fun k => if d.integerBoxes then integerHull (xs.getD k.val (RatInterval.point 0))
    else xs.getD k.val (RatInterval.point 0))

abbrev Encloses {n : ℕ} (d : DirectionBoxData) (S : CoefficientSlot n) (j : Fin n) (x : Fin n → ℝ) : Prop :=
  IntervalPolynomial.Encloses x (S.directionPolynomials j).1 d.radicand ∧
    IntervalPolynomial.Encloses x (S.directionPolynomials j).2.1 d.numerator ∧
    IntervalPolynomial.Encloses x (S.directionPolynomials j).2.2 d.denominator

theorem layout_eq {n : ℕ} {d : DirectionBoxData} {S : CoefficientSlot n} {j : Fin n} {x : Fin n → ℝ}
    (h : d.Encloses S j x) : d.layout=(S.directional j).layout := by
  unfold layout
  rw [← h.1.length_eq,← h.2.1.length_eq,← h.2.2.length_eq]
  rfl

theorem intervals_contains {n : ℕ} {d : DirectionBoxData} {S : CoefficientSlot n} {j : Fin n} {x : Fin n → ℝ}
    (h : d.Encloses S j x) (k : Fin d.layout.parameterCount) :
    (d.intervals k).Contains ((S.directional j).map x
      ⟨k.val,by simpa only [← DirectionBoxData.layout_eq h] using k.isLt⟩) := by
  have hf := IntervalPolynomial.flatten_encloses (List.rel_append h.1 (List.rel_append h.2.1 h.2.2))
  have hk := IntervalPolynomial.scalar_getD_encloses hf k.val
  dsimp only at hk
  simp only [intervals,cacheFin_eq]
  split
  · simpa only [CoefficientSlot.map,CoefficientSlot.directional,coefficientTuple,List.append_assoc] using integerHull_contains hk
  · simpa only [CoefficientSlot.map,CoefficientSlot.directional,coefficientTuple,List.append_assoc] using hk

end DirectionBoxData

namespace CoefficientSlot

def directionBoxData {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (j : Fin n) : DirectionBoxData :=
  let c := S.source lo hi
  let R := S.sourcePolynomial c .radicand
  let B := S.sourcePolynomial c .numerator
  let D := S.sourcePolynomial c .denominator
  let dR := S.sourceDerivativePolynomial c .radicand j
  let dB := S.sourceDerivativePolynomial c .numerator j
  let dD := S.sourceDerivativePolynomial c .denominator j
  let two : ComplexEnclosure := ⟨RatInterval.point 2,RatInterval.point 0⟩
  let U := IntervalPolynomial.sub (IntervalPolynomial.scale two (IntervalPolynomial.mul R
    (IntervalPolynomial.sub (IntervalPolynomial.mul dB D) (IntervalPolynomial.mul B dD))))
    (IntervalPolynomial.mul (IntervalPolynomial.mul B D) dR)
  let V := IntervalPolynomial.scale two (IntervalPolynomial.mul (IntervalPolynomial.mul D D) R)
  ⟨R,U,V,S.integerBoxes⟩

theorem directionBoxData_encloses {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (j : Fin n) :
    (S.directionBoxData lo hi j).Encloses S j x := by
  have hR := S.sourcePolynomial_encloses lo hi hx .radicand
  have hB := S.sourcePolynomial_encloses lo hi hx .numerator
  have hD := S.sourcePolynomial_encloses lo hi hx .denominator
  have hdR := S.sourceDerivativePolynomial_encloses lo hi hx .radicand j
  have hdB := S.sourceDerivativePolynomial_encloses lo hi hx .numerator j
  have hdD := S.sourceDerivativePolynomial_encloses lo hi hx .denominator j
  have htwo : (⟨RatInterval.point 2,RatInterval.point 0⟩ : ComplexEnclosure).Contains
      ((ComplexScalar.constant 2 0 : ComplexScalar n).eval x) := by norm_num [ComplexEnclosure.Contains,ComplexScalar.eval_constant,RatInterval.Contains,RatInterval.point]
  exact ⟨hR,IntervalPolynomial.sub_encloses
    (IntervalPolynomial.scale_encloses htwo (IntervalPolynomial.mul_encloses hR
      (IntervalPolynomial.sub_encloses (IntervalPolynomial.mul_encloses hdB hD) (IntervalPolynomial.mul_encloses hB hdD))))
    (IntervalPolynomial.mul_encloses (IntervalPolynomial.mul_encloses hB hD) hdR),
    IntervalPolynomial.scale_encloses htwo (IntervalPolynomial.mul_encloses (IntervalPolynomial.mul_encloses hD hD) hR)⟩

end CoefficientSlot
#print axioms CoefficientSlot.directionBoxData_encloses
end CatalanCore.Uniform.Decay.Machine.SolveAux
