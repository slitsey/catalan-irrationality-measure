module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Finite
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Concrete
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Kernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Values
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box
namespace FiniteFactory

def roots (g : GeometryFormat) : Scalar g.unknownCount → List (Fin g.unknownCount)
  | .param j => g.branchIndices.erase j
  | _ => g.branchIndices
def atRoot (g : GeometryFormat) : Scalar g.unknownCount → Bool
  | .param j => decide (j∈g.branchIndices)
  | _ => false
def poles (g : GeometryFormat) : Scalar g.unknownCount → List ℚ
  | .const q => (g.simpleHeads++[1,g.e]).erase q
  | _ => g.simpleHeads++[1,g.e]
def atPole (g : GeometryFormat) : Scalar g.unknownCount → Bool
  | .const q => decide (q∈g.simpleHeads++[1,g.e])
  | _ => false

def nonzeroCheck {n : ℕ} (e : Scalar n) (lo hi : Fin n → ℚ) : Bool :=
  Signs.scalarCheck .positive e lo hi || Signs.scalarCheck .positive (.neg e) lo hi

def selectionCheck (g : GeometryFormat) (q : Scalar g.unknownCount)
    (lo hi : Fin g.unknownCount → ℚ) : Bool :=
  (if atRoot g q then true else g.branchIndices.all (fun j =>
    nonzeroCheck (.add q (.neg (.param j))) lo hi)) &&
  (if atPole g q then true else (g.simpleHeads++[1,g.e]).all (fun r =>
    nonzeroCheck (.add q (.const (-r))) lo hi))

noncomputable def model (g : GeometryFormat) (q : Scalar g.unknownCount)
    (x : Fin g.unknownCount → ℝ) : FiniteFactors :=
  ⟨x g.xiIndex,x g.etaIndex,g.A.re.eval x,q.eval x,
    (roots g q).map x,(poles g q).map (fun r : ℚ => (r : ℝ)),atRoot g q,atPole g q⟩
end FiniteFactory

def finiteInput (bits : ℕ) (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (lo hi : Fin geometry.unknownCount → ℚ) : FiniteInput :=
  let A := packedArithmetic bits
  let parameters := A.parameters lo hi
  { xi := parameters geometry.xiIndex
    eta := parameters geometry.etaIndex
    amplitude := A.scalar parameters geometry.A.re
    endpoint := A.scalar parameters point
    roots := (FiniteFactory.roots geometry point).map parameters
    poles := (FiniteFactory.poles geometry point).map A.rational }

def finiteBalls (bits : ℕ) (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (j : ℕ) (c : ℚ) (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) : Ball×Ball×Ball :=
  let A := packedArithmetic bits
  let p := finiteInput bits geometry point lo hi
  let t := A.time a h
  let root := FiniteFactory.atRoot geometry point
  let pole := FiniteFactory.atPole geometry point
  let exponent := (4-1)+4*j-(4*(if pole then 1 else 0)+2*(if root then 1 else 0))
  let kernel := A.kernelAt geometry lo hi (p.path A 4 t)
  (p.momentNumerator A 2 j exponent (A.rational c) t kernel,
    p.denominator A pole 4 t,p.radicand A root 4 t)

def finiteLeafBalls (bits : ℕ) (geometry : GeometryFormat) (leaf : ValueLeaf geometry.unknownCount)
    (lo hi : Fin geometry.unknownCount → ℚ) (a h : ℚ) : Ball×Ball×Ball :=
  match leaf with
  | .reW q | .imW q => finiteBalls bits geometry q 1 1 lo hi a h
  | .V q => finiteBalls bits geometry q 2 (1/2) lo hi a h
  | _ => (Ball.zero,Ball.zero,Ball.zero)

def finiteLeafCheck (geometry : GeometryFormat) (leaf : ValueLeaf geometry.unknownCount)
    (lo hi : Fin geometry.unknownCount → ℚ) : Bool :=
  match leaf with
  | .reW q | .imW q | .V q => FiniteFactory.selectionCheck geometry q lo hi
  | _ => false

end CatalanCore.Uniform.Decay.Machine.Direct
