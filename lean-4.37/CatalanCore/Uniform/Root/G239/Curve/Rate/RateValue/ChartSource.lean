module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Program

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

/-- Successive powers with one multiplication for each additional power. -/
def powersFrom {A : Type*} (o : Operations A) (p : List A) :
    ℕ → List A → List (List A)
  | 0, current => [current]
  | n+1, current => current :: powersFrom o p n (Program.multiplyLists o current p)

def powers {A : Type*} (o : Operations A) (p : List A) (n : ℕ) : List (List A) :=
  powersFrom o p n [o.integer 1]

def scalarPowersFrom {A : Type*} (o : Operations A) (a : A) : ℕ → A → List A
  | 0, current => [current]
  | n+1, current => current :: scalarPowersFrom o a n (o.mul current a)

def scalarPowers {A : Type*} (o : Operations A) (a : A) (n : ℕ) : List A :=
  scalarPowersFrom o a n (o.integer 1)

def addMany {A : Type*} (o : Operations A) : List (List A) → List A
  | [] => []
  | p::ps => Program.addLists o p (addMany o ps)

/-- Structural coefficient prefix sums; division by 1-X when its remainder is zero. -/
def prefixSums {A : Type*} (o : Operations A) : List A → A → List A
  | [], _ => []
  | c::cs, previous => let next := o.add previous c
                      next :: prefixSums o cs next

def divideOneMinus {A : Type*} (o : Operations A) (p : List A) : List A :=
  (prefixSums o p (o.integer 0)).take (p.length-1)

def divideOneMinusPow {A : Type*} (o : Operations A) : ℕ → List A → List A
  | 0, p => p
  | n+1, p => divideOneMinusPow o n (divideOneMinus o p)

/-- Coefficients of (z+i)^8 G(m/(z+i)+V/(z+i)^2,z), with the
known vanishing infinity coefficients removed by the degree argument. -/
def ordinary {A : Type*} (o : Operations A) (cs : List (List A))
    (mark : A) (degree : ℕ) : List (List A) :=
  let zi := [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
  let zp := powers o zi 8
  let zero := o.integer 0
  let mp := scalarPowers o mark 4
  (List.range 5).map (fun j =>
    (addMany o ((List.range (5-j)).map (fun r =>
      let ell := j+r
      let factor := o.mul (o.integer (Nat.choose ell j)) (mp.getD r zero)
      Program.scaleList o factor (Program.multiplyLists o (cs.getD ell [])
        (zp.getD (8-ell-j) [zero]))))).take (degree+1))

/-- The corrected last sheet uses y=-b/z-q/(z-1)-1/(z+i)+V/(z+i)^2.
The physical pole factors z^4 (z-1)^4 are removed before any path is inserted. -/
def corrected {A : Type*} (o : Operations A) (d : NormalizedData A)
    (cs : List (List A)) : List (List A) :=
  let z := [o.integer 0,o.integer 1]
  let zm := [o.integer (-1),o.integer 1]
  let zi := [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
  let B := Program.multiplyLists o z zm
  let zi2 := Program.multiplyLists o zi zi
  let D := Program.multiplyLists o B zi2
  let R := Program.multiplyLists o zi (addMany o [
    Program.scaleList o (o.neg d.b1) (Program.multiplyLists o zm zi),
    Program.scaleList o (o.neg d.b2) (Program.multiplyLists o z zi),
    Program.scaleList o (o.integer (-1)) B])
  let rp := powers o R 4
  let dp := powers o D 4
  let bp := powers o B 4
  (List.range 5).map (fun j =>
    let raw := Program.multiplyLists o (bp.getD j [])
      (addMany o ((List.range (5-j)).map (fun r =>
        let ell := j+r
        Program.scaleList o (o.integer (Nat.choose ell j))
          (Program.multiplyLists o (cs.getD ell [])
            (Program.multiplyLists o (rp.getD r []) (dp.getD (4-ell) []))))))
    (divideOneMinusPow o 4 (raw.drop 4)).take 10)

/-- Homogeneous substitution z=Z/Q. All powers are shared within the path. -/
def homogeneous {A : Type*} (o : Operations A) (Z Q : A)
    (degree : ℕ) (cs : List (List A)) : List A :=
  let zp := scalarPowers o Z degree
  let qp := scalarPowers o Q degree
  let zero := o.integer 0
  cs.map (fun row =>
    (row.zipIdx.map (fun (c,j) => o.mul c
      (o.mul (zp.getD j zero) (qp.getD (degree-j) zero)))).foldr o.add zero)

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source

