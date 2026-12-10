module
public import CatalanCore.Uniform.Decay.Machine.CurveIntegral
public import Mathlib.Tactic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients

/-- Counts of complex coefficients in the regularized t-polynomials R, B and D. -/
structure Layout where
  radCount : ℕ
  numCount : ℕ
  denCount : ℕ
  deriving DecidableEq

inductive Block where
  | radicand
  | numerator
  | denominator
  deriving DecidableEq

namespace Layout

def count (L : Layout) : Block→ℕ
  | .radicand => L.radCount
  | .numerator => L.numCount
  | .denominator => L.denCount

def offset (L : Layout) : Block→ℕ
  | .radicand => 0
  | .numerator => L.radCount
  | .denominator => L.radCount+L.numCount

def parameterCount (L : Layout) : ℕ := 2*(L.radCount+L.numCount+L.denCount)

def index (L : Layout) (b : Block) (k : Fin (L.count b)) (imaginary : Bool) : Fin L.parameterCount :=
  ⟨2*(L.offset b+k.val)+(if imaginary then 1 else 0),by
    have hk := k.isLt
    cases b <;> cases imaginary <;> simp only [count,offset,parameterCount,Bool.false_eq_true,ite_false,ite_true] at * <;> omega⟩

end Layout

noncomputable def coefficient {n m : ℕ} (index : Fin m→Bool→Fin n) (x : Fin n→ℝ) (k : Fin m) : ℂ :=
  (x (index k false) : ℂ)+(x (index k true) : ℂ)*Complex.I

noncomputable def blockValue (L : Layout) (b : Block) (x : Fin L.parameterCount→ℝ) (t : ℝ) : ℂ :=
  ((List.finRange (L.count b)).map fun k=>coefficient (L.index b) x k*(t : ℂ)^k.val).sum

def parameterTerm {n : ℕ} (a b : ℚ) (k : Fin n) (i j : ℕ) : Term n :=
  ⟨a,b,fun l=>if l=k then 1 else 0,i,j⟩

def constantTerm {n : ℕ} (a b : ℚ) (i j : ℕ) : Term n :=
  ⟨a,b,fun _=>0,i,j⟩

def termsFor {n m : ℕ} (index : Fin m→Bool→Fin n) (a b : ℚ) (j : ℕ)
    (ks : List (Fin m)) : List (Term n) :=
  ks.flatMap fun k=>[parameterTerm a b (index k false) k.val j,
    parameterTerm (-b) a (index k true) k.val j]

def blockTerms (L : Layout) (block : Block) (a b : ℚ) (j : ℕ) : List (Term L.parameterCount) :=
  termsFor (L.index block) a b j (List.finRange (L.count block))

/-- The term lists are linear in coefficient coordinates. The midpoint normalizer
and outside amplitude are fixed rational-complex and rational constants. -/
def descriptor (L : Layout) (M : ℚ×ℚ) (K : ℚ) : CurveIntegral L.parameterCount where
  P := constantTerm (M.1^2-M.2^2) (2*M.1*M.2) 0 2::blockTerms L .radicand (-1) 0 0
  num := blockTerms L .numerator 1 0 0
  den := blockTerms L .denominator (K*M.1) (K*M.2) 1
  y₀ := (1,0)
  C := 1
  s := 0

noncomputable def normalizer (M : ℚ×ℚ) : ℂ := (M.1 : ℂ)+(M.2 : ℂ)*Complex.I

private theorem parameterTerm_value {n : ℕ} (a b : ℚ) (k : Fin n) (i j : ℕ)
    (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    polyVal [parameterTerm a b k i j] x t y=
      ((a : ℂ)+(b : ℂ)*Complex.I)*(x k : ℂ)*(t : ℂ)^i*y^j := by
  classical
  simp [polyVal,parameterTerm]

private theorem constantTerm_value {n : ℕ} (a b : ℚ) (i j : ℕ)
    (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    polyVal [constantTerm a b i j] x t y=((a : ℂ)+(b : ℂ)*Complex.I)*(t : ℂ)^i*y^j := by
  simp [polyVal,constantTerm]

private theorem cons_value {n : ℕ} (a : Term n) (p : List (Term n))
    (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (a::p) x t y=polyVal [a] x t y+polyVal p x t y := by simp [polyVal]

private theorem termsFor_value {n m : ℕ} (index : Fin m→Bool→Fin n) (a b : ℚ) (j : ℕ)
    (ks : List (Fin m)) (x : Fin n→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (termsFor index a b j ks) x t y=((a : ℂ)+(b : ℂ)*Complex.I)*
      (ks.map fun k=>coefficient index x k*(t : ℂ)^k.val).sum*y^j := by
  induction ks with
  | nil => simp [termsFor,polyVal]
  | cons k ks ih =>
    change polyVal (parameterTerm a b (index k false) k.val j::
      parameterTerm (-b) a (index k true) k.val j::termsFor index a b j ks) x t y=_
    rw [cons_value (parameterTerm a b (index k false) k.val j),
      cons_value (parameterTerm (-b) a (index k true) k.val j),
      parameterTerm_value,parameterTerm_value,ih]
    simp only [List.map_cons,List.sum_cons,coefficient,Rat.cast_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring

 theorem blockTerms_value (L : Layout) (block : Block) (a b : ℚ) (j : ℕ)
    (x : Fin L.parameterCount→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (blockTerms L block a b j) x t y=
      ((a : ℂ)+(b : ℂ)*Complex.I)*blockValue L block x t*y^j :=
  termsFor_value _ _ _ _ _ _ _ _

 theorem descriptor_poly (L : Layout) (M : ℚ×ℚ) (K : ℚ)
    (x : Fin L.parameterCount→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (descriptor L M K).P x t y=normalizer M^2*y^2-blockValue L .radicand x t := by
  rw [descriptor,cons_value,constantTerm_value,blockTerms_value]
  simp only [pow_zero,mul_one,Rat.cast_sub,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,
    Rat.cast_neg,Rat.cast_one,Rat.cast_zero,zero_mul,add_zero,one_mul]
  unfold normalizer
  ring_nf
  simp only [Complex.I_sq]
  ring

 theorem descriptor_num (L : Layout) (M : ℚ×ℚ) (K : ℚ)
    (x : Fin L.parameterCount→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (descriptor L M K).num x t y=blockValue L .numerator x t := by
  rw [descriptor,blockTerms_value]
  simp

 theorem descriptor_den (L : Layout) (M : ℚ×ℚ) (K : ℚ)
    (x : Fin L.parameterCount→ℝ) (t : ℝ) (y : ℂ) :
    polyVal (descriptor L M K).den x t y=(K : ℂ)*blockValue L .denominator x t*normalizer M*y := by
  rw [descriptor,blockTerms_value]
  simp only [Rat.cast_mul,pow_one]
  unfold normalizer
  ring

 theorem descriptor_integrand (L : Layout) (M : ℚ×ℚ) (K : ℚ)
    (x : Fin L.parameterCount→ℝ) (y : ℝ→ℂ) (t : ℝ) :
    (descriptor L M K).integrand x y t=
      blockValue L .numerator x t/((K : ℂ)*blockValue L .denominator x t*normalizer M*y t) := by
  rw [CurveIntegral.integrand,descriptor_num,descriptor_den]

private theorem termsFor_length {n m : ℕ} (index : Fin m→Bool→Fin n) (a b : ℚ) (j : ℕ)
    (ks : List (Fin m)) : (termsFor index a b j ks).length=2*ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp [termsFor,List.flatMap_cons,Nat.mul_add,Nat.add_comm]
    omega

 theorem descriptor_lengths (L : Layout) (M : ℚ×ℚ) (K : ℚ) :
    (descriptor L M K).P.length=1+2*L.radCount ∧
    (descriptor L M K).num.length=2*L.numCount ∧
    (descriptor L M K).den.length=2*L.denCount := by
  have hr := termsFor_length (L.index .radicand) (-1) 0 0 (List.finRange (L.count .radicand))
  have hn := termsFor_length (L.index .numerator) 1 0 0 (List.finRange (L.count .numerator))
  have hd := termsFor_length (L.index .denominator) (K*M.1) (K*M.2) 1 (List.finRange (L.count .denominator))
  simp only [List.length_finRange,Layout.count] at hr hn hd
  simp only [descriptor,blockTerms,List.length_cons,Layout.count]
  rw [hr,hn,hd]
  omega

#print axioms descriptor_poly
#print axioms descriptor_integrand
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients



