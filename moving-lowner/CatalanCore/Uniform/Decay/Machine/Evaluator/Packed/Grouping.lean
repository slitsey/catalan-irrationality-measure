module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Circuit
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing
structure IntegerTerm where
  coefficient : GaussianInt
  tDegree : ℕ
  yDegree : ℕ

def denseAddCoeff : ℕ → GaussianInt → List GaussianInt → List GaussianInt
  | 0,a,[] => [a]
  | 0,a,b::bs => (a+b)::bs
  | i+1,a,[] => 0::denseAddCoeff i a []
  | i+1,a,b::bs => b::denseAddCoeff i a bs

def denseAddRow : ℕ → ℕ → GaussianInt → List (List GaussianInt) → List (List GaussianInt)
  | 0,i,a,[] => [denseAddCoeff i a []]
  | 0,i,a,row::rs => denseAddCoeff i a row::rs
  | j+1,i,a,[] => []::denseAddRow j i a []
  | j+1,i,a,row::rs => row::denseAddRow j i a rs

def coefficientRows (terms : List IntegerTerm) : List (List GaussianInt) :=
  terms.foldr (fun m rs => denseAddRow m.yDegree m.tDegree m.coefficient rs) []
noncomputable def denseRowValue : List GaussianInt → ℂ → ℂ
  | [], _ => 0
  | a::cs,t => GaussianInt.toComplex a+t*denseRowValue cs t
noncomputable def denseValue : List (List GaussianInt) → ℂ → ℂ → ℂ
  | [],_,_ => 0
  | row::rs,t,y => denseRowValue row t+y*denseValue rs t y
private theorem denseAddCoeff_value (i : ℕ) (a : GaussianInt) (cs : List GaussianInt) (t : ℂ) :
    denseRowValue (denseAddCoeff i a cs) t=denseRowValue cs t+GaussianInt.toComplex a*t^i := by
  induction i generalizing cs with
  | zero => cases cs <;> simp [denseAddCoeff,denseRowValue,map_add] <;> ring
  | succ i ih => cases cs <;> simp [denseAddCoeff,denseRowValue,ih,pow_succ] <;> ring
private theorem denseAddRow_value (j i : ℕ) (a : GaussianInt) (rs : List (List GaussianInt)) (t y : ℂ) :
    denseValue (denseAddRow j i a rs) t y=denseValue rs t y+GaussianInt.toComplex a*t^i*y^j := by
  induction j generalizing rs with
  | zero => cases rs <;> simp [denseAddRow,denseValue,denseAddCoeff_value,denseRowValue] <;> ring
  | succ j ih => cases rs <;> simp [denseAddRow,denseValue,denseRowValue,ih,pow_succ] <;> ring

theorem coefficientRows_value (terms : List IntegerTerm) (t y : ℂ) :
    denseValue (coefficientRows terms) t y =
      (terms.map fun m => GaussianInt.toComplex m.coefficient*t^m.tDegree*y^m.yDegree).sum := by
  induction terms with
  | nil => rfl
  | cons m ms ih =>
    simp only [coefficientRows,List.foldr_cons,denseAddRow_value,List.map_cons,List.sum_cons] at *
    rw [ih]
    ring

/-- Homogeneous Horner, one multiply by the input per coefficient. -/
def homogeneousCircuit (z : Circuit) (d : ℕ) : List Circuit → Circuit
  | [] => .constant 0
  | a::cs => .add (.multiply (.constant ((d^(cs.length+1) : ℕ) : GaussianInt)) a)
      (.multiply z (homogeneousCircuit z d cs))
private theorem homogeneousCircuit_value (cs : List Circuit) (z : Circuit) (d : ℕ) (τ : ℂ) (hd : 0<d) :
    (homogeneousCircuit z d cs).evaluate GaussianInt.toComplex τ =
      (d:ℂ)^cs.length *
        (cs.map (fun a => a.evaluate GaussianInt.toComplex τ)).foldr
          (fun a r => a+(z.evaluate GaussianInt.toComplex τ/d)*r) 0 := by
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  induction cs with
  | nil => simp [homogeneousCircuit,Circuit.evaluate]
  | cons a cs ih =>
    simp only [homogeneousCircuit,Circuit.evaluate,List.length_cons,List.map_cons,List.foldr_cons,
      map_pow,map_mul,map_natCast,Nat.cast_pow]
    rw [ih]
    have hs (A Z R : ℂ) (k : ℕ) :
        (d:ℂ)^(k+1)*A+Z*((d:ℂ)^k*R) =
          (d:ℂ)^(k+1)*(A+(Z/d)*R) := by
      field_simp [hd0]
      <;> ring
    exact hs _ _ _ _

def denseTLength : List (List GaussianInt) → ℕ
  | [] => 0
  | row::rs => max row.length (denseTLength rs)
private theorem denseTLength_ge (rows : List (List GaussianInt)) (row : List GaussianInt) (hr : row ∈ rows) :
    row.length ≤ denseTLength rows := by
  induction rows with
  | nil => simp at hr
  | cons r rs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

def denseRowCircuit (N : ℕ) (row : List GaussianInt) (t : Circuit) (td : ℕ) : Circuit :=
  .multiply (.constant ((td^(N-row.length) : ℕ) : GaussianInt))
    (homogeneousCircuit t td (row.map Circuit.constant))
private theorem denseRowCircuit_value (N : ℕ) (row : List GaussianInt) (t : Circuit) (td : ℕ)
    (τ : ℂ) (htd : 0<td) (hN : row.length ≤ N) :
    (denseRowCircuit N row t td).evaluate GaussianInt.toComplex τ =
      (td:ℂ)^N*denseRowValue row (t.evaluate GaussianInt.toComplex τ/td) := by
  rw [denseRowCircuit,Circuit.evaluate,homogeneousCircuit_value _ _ _ _ htd]
  simp only [Circuit.evaluate,map_pow,map_mul,map_natCast,Nat.cast_pow,List.length_map,List.map_map,Function.comp_def]
  have hf : (row.map (fun a => GaussianInt.toComplex a)).foldr
      (fun a r => a+(t.evaluate GaussianInt.toComplex τ/td)*r) 0 =
      denseRowValue row (t.evaluate GaussianInt.toComplex τ/td) := by
    clear hN
    induction row with
    | nil => rfl
    | cons a cs ih => simp [denseRowValue,ih]
  rw [hf,←mul_assoc,←pow_add,Nat.sub_add_cancel hN]

/-- Grouped t Horner, followed by y Horner. All row collection is prepared once. -/
def compileDense (rows : List (List GaussianInt)) (t y : Circuit) (td yd : ℕ) : Circuit :=
  homogeneousCircuit y yd (rows.map (fun row => denseRowCircuit (denseTLength rows) row t td))

theorem compileDense_value (rows : List (List GaussianInt)) (t y : Circuit) (td yd : ℕ)
    (τ : ℂ) (htd : 0<td) (hyd : 0<yd) :
    (compileDense rows t y td yd).evaluate GaussianInt.toComplex τ =
      (td:ℂ)^(denseTLength rows)*(yd:ℂ)^rows.length *
        denseValue rows (t.evaluate GaussianInt.toComplex τ/td) (y.evaluate GaussianInt.toComplex τ/yd) := by
  rw [compileDense,homogeneousCircuit_value _ _ _ _ hyd]
  simp only [List.length_map,List.map_map,Function.comp_def]
  have hrows : rows.map (fun row => (denseRowCircuit (denseTLength rows) row t td).evaluate GaussianInt.toComplex τ) =
      rows.map (fun row => (td:ℂ)^(denseTLength rows)*denseRowValue row (t.evaluate GaussianInt.toComplex τ/td)) := by
    apply List.map_congr_left
    intro row hr
    exact denseRowCircuit_value _ _ _ _ _ htd (denseTLength_ge rows row hr)
  rw [hrows]
  have hf (rs : List (List GaussianInt)) :
      (rs.map (fun row => (td:ℂ)^(denseTLength rows)*denseRowValue row (t.evaluate GaussianInt.toComplex τ/td))).foldr
        (fun a r => a+(y.evaluate GaussianInt.toComplex τ/yd)*r) 0 =
      (td:ℂ)^(denseTLength rows)*denseValue rs (t.evaluate GaussianInt.toComplex τ/td) (y.evaluate GaussianInt.toComplex τ/yd) := by
    induction rs with
    | nil => simp [denseValue]
    | cons row rs ih => simp only [List.map_cons,List.foldr_cons,denseValue,ih]; ring
  rw [hf]
  ring
#print axioms compileDense_value
end CatalanCore.Uniform.Decay.Machine.Fast.Packing

