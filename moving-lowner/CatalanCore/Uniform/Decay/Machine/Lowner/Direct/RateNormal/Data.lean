module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Checks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RateNormal
open SolveAux
open CatalanCore.Uniform.Decay.CurveSign

abbrev Term (n m : ℕ) := Scalar n × List (Fin m)
abbrev Form (n m : ℕ) := List (Term n m)

def coefficientAdd {n : ℕ} (a b : Scalar n) : Scalar n :=
  match a,b with
  | .const x,.const y => .const (x+y)
  | _,_ => .add a b

def coefficientMul {n : ℕ} (a b : Scalar n) : Scalar n :=
  match a,b with
  | .const x,.const y => .const (x*y)
  | _,_ => .mul a b

def coefficientNeg {n : ℕ} (a : Scalar n) : Scalar n :=
  match a with | .const x => .const (-x) | _ => .neg a

def monomialInsert {m : ℕ} (i : Fin m) : List (Fin m) → List (Fin m)
  | [] => [i]
  | j::js => if i.val≤j.val then i::j::js else j::monomialInsert i js

def monomialSort {m : ℕ} : List (Fin m) → List (Fin m)
  | [] => []
  | i::is => monomialInsert i (monomialSort is)

def monomialMul {m : ℕ} (a b : List (Fin m)) : List (Fin m) := monomialSort (a++b)

def insert {n m : ℕ} (t : Term n m) : Form n m → Form n m
  | [] => [t]
  | u::us => if t.2=u.2 then (coefficientAdd t.1 u.1,t.2)::us else u::insert t us

def add {n m : ℕ} (a b : Form n m) : Form n m := a.foldr insert b

def neg {n m : ℕ} (a : Form n m) : Form n m := a.map (fun t => (coefficientNeg t.1,t.2))

def termMul {n m : ℕ} (t : Term n m) (a : Form n m) : Form n m :=
  a.foldr (fun u acc => insert (coefficientMul t.1 u.1,monomialMul t.2 u.2) acc) []

def mul {n m : ℕ} (a b : Form n m) : Form n m :=
  a.foldr (fun t acc => add (termMul t b) acc) []

/-- Polynomial in integral monomials with integral-free polynomial coefficients.
Each equal integral monomial is evaluated once after collecting its coefficients. -/
def normalize {n m : ℕ} : Expr n m → Form n m
  | .const q => [(.const q,[])]
  | .param i => [(.param i,[])]
  | .integral i => [(.const 1,[i])]
  | .add a b => add (normalize a) (normalize b)
  | .neg a => neg (normalize a)
  | .mul a b => mul (normalize a) (normalize b)

noncomputable def value {n m : ℕ} (p : Form n m) (x : Fin n→ℝ) (v : Fin m→ℝ) : ℝ :=
  (p.map (fun t => t.1.eval x*(t.2.map v).prod)).sum

def monomialInterval {m : ℕ} (v : Fin m→RatInterval) : List (Fin m) → RatInterval
  | [] => RatInterval.point 1
  | i::is => (v i).mul (monomialInterval v is)

def enclosure {n m : ℕ} (p : Form n m) (lo hi : Fin n→ℚ) (v : Fin m→RatInterval) : RatInterval :=
  p.foldr (fun t acc => ((t.1.enclosure lo hi).value.mul (monomialInterval v t.2)).add acc) (RatInterval.point 0)

end CatalanCore.Uniform.Decay.Machine.Direct.RateNormal
