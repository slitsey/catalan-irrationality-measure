module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Layout
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsManifest
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.CurveSign
/-- One fixed, shared enclosure of inverse pi is an arithmetic constant,
not an extra integral query. -/
def piInverse (I : RatInterval) : RatInterval := ⟨I.hi⁻¹,I.lo⁻¹⟩
 theorem piInverse_contains (I : RatInterval) (hI : I.strictPositive=true) (hp : I.Contains Real.pi) :
    (piInverse I).Contains (Real.pi⁻¹) := by
  have hlo : 0<(I.lo:ℝ) := Rat.cast_pos.mpr (of_decide_eq_true hI)
  constructor
  · change ((I.hi⁻¹:ℚ):ℝ)≤Real.pi⁻¹
    rw [Rat.cast_inv]
    exact inv_anti₀ Real.pi_pos hp.2
  · change Real.pi⁻¹≤((I.lo⁻¹:ℚ):ℝ)
    rw [Rat.cast_inv]
    exact inv_anti₀ hlo hp.1
def valuesWithPi {m : ℕ} {α : Type*} (values : Fin m → α) (p : α) : Fin (m+1) → α :=
  Fin.lastCases p values
@[simp] theorem valuesWithPi_castSucc {m : ℕ} {α : Type*} (values : Fin m → α) (p : α) (i : Fin m) :
    valuesWithPi values p i.castSucc=values i := by simp [valuesWithPi]
@[simp] theorem valuesWithPi_last {m : ℕ} {α : Type*} (values : Fin m → α) (p : α) :
    valuesWithPi values p (Fin.last m)=p := by simp [valuesWithPi]
def exprSum {n m : ℕ} : List (Expr n m) → Expr n m
  | [] => .const 0
  | e::es => .add e (exprSum es)
 theorem exprSum_value {n m : ℕ} (es : List (Expr n m)) (x : Fin n → ℝ) (Y : Fin m → ℝ) :
    (exprSum es).value x Y=(es.map fun e=>e.value x Y).sum := by
  induction es with
  | nil => simp [exprSum,Expr.value]
  | cons e es ih => simpa only [exprSum,Expr.value,List.map_cons,List.sum_cons,ih]
structure ValuePoint {n : ℕ} (leaves : List (ValueLeaf n)) where
  q : Scalar n
  Vsite : Scalar n
  reW : Option (Fin leaves.length)
  imW : Option (Fin leaves.length)
  V : Fin leaves.length
  reW_query : ∀ i,reW=some i → leaves.get i=.reW q
  imW_query : ∀ i,imW=some i → leaves.get i=.imW q
  V_query : leaves.get V=.V Vsite
structure EndpointCode {n : ℕ} (D : ClassDRationalDesign) (leaves : List (ValueLeaf n)) (J : Scalar n) where
  pointCount : ℕ
  gapCount : ℕ
  bandCount : ℕ
  headCount : ℕ
  helperIndex : Helper D ≃ Fin headCount
  points : Fin pointCount → ValuePoint leaves
  junction : Fin pointCount
  junction_point : (points junction).q=J
  bankCut : Scalar n
  left : Fin pointCount → Bool
  bankLeft : Fin pointCount → Bool
  gapLo : Fin gapCount → Fin pointCount
  gapHi : Fin gapCount → Fin pointCount
  gapWeight : Fin gapCount → Expr n (leaves.length+1)
  bandLo : Fin bandCount → Fin pointCount
  bandHi : Fin bandCount → Fin pointCount
  bandBase : Fin bandCount → Expr n (leaves.length+1)
  heads : Fin headCount → Fin pointCount
  bandRe_present : ∀ i,(points (bandLo i)).reW.isSome=true
  bandLoIm_present : ∀ i,(points (bandLo i)).imW.isSome=true
  bandHiIm_present : ∀ i,(points (bandHi i)).imW.isSome=true
namespace EndpointCode
variable {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n} (c : EndpointCode D leaves J)
def rawV (i : Fin c.pointCount) : Expr n (leaves.length+1) := .integral (c.points i).V.castSucc
def rawReW (i : Fin c.pointCount) : Expr n (leaves.length+1) := match (c.points i).reW with
  | none => .const 0
  | some j => .integral j.castSucc
def rawImW (i : Fin c.pointCount) : Expr n (leaves.length+1) := match (c.points i).imW with
  | none => .const 0
  | some j => .integral j.castSucc
def physicalV (i : Fin c.pointCount) : Expr n (leaves.length+1) :=
  if c.left i then .add (.neg (c.rawV i)) (.mul (.const 2) (c.rawV c.junction)) else c.rawV i
def physicalU (i : Fin c.pointCount) : Expr n (leaves.length+1) :=
  if c.left i then .neg (c.rawReW i) else c.rawReW i
def primitivePhase (i : Fin c.pointCount) : Expr n (leaves.length+1) :=
  .mul (if c.bankLeft i then .neg (c.rawImW i) else c.rawImW i) (.integral (Fin.last leaves.length))
def expression : Expr n (leaves.length+1) :=
  .add (.add (.add (.mul (.const (-2)) (c.rawV c.junction))
    (exprSum (List.ofFn fun i : Fin c.gapCount => .mul (c.gapWeight i)
      (.add (c.physicalV (c.gapHi i)) (.neg (c.physicalV (c.gapLo i)))))))
    (exprSum (List.ofFn fun i : Fin c.bandCount => .add
      (.mul (c.bandBase i) (.add (c.physicalV (c.bandHi i)) (.neg (c.physicalV (c.bandLo i)))))
      (.neg (.mul (c.physicalU (c.bandLo i))
        (.add (c.primitivePhase (c.bandHi i)) (.neg (c.primitivePhase (c.bandLo i)))))))))
    (.neg (exprSum (List.ofFn fun i : Fin c.headCount =>
      .mul (.const 2) (.add (c.rawV (c.heads i))
        (.neg (c.rawV c.junction))))))
def leftGuard (i : Fin c.pointCount) : Guard n (leaves.length+1) :=
  if Signs.expressionEq (c.points i).q J then
    ⟨.const 0,if c.left i then .positive else .nonnegative⟩
  else if c.left i then ⟨.add (scalarExpr J) (.neg (scalarExpr (c.points i).q)),.positive⟩
    else ⟨.add (scalarExpr (c.points i).q) (.neg (scalarExpr J)),.nonnegative⟩
def pointGuards (i : Fin c.pointCount) : List (Guard n (leaves.length+1)) :=
  [c.leftGuard i,
   (if c.bankLeft i then ⟨.add (scalarExpr c.bankCut) (.neg (scalarExpr (c.points i).q)),.positive⟩
    else ⟨.add (scalarExpr (c.points i).q) (.neg (scalarExpr c.bankCut)),.nonnegative⟩)]

def classificationGuards : List (Guard n (leaves.length+1)) :=
  (List.finRange c.pointCount).flatMap c.pointGuards
/-- Only finite coordinate/list/coefficient identifications occur here.
No field, integral, sign, energy or rate identity is assumed. -/
structure Fits (N : Numbers D) (x : Fin n → ℝ) : Prop where
  junction : N.J=J.eval x
  bankCut : N.bankCut=c.bankCut.eval x
  gaps : N.gaps.Perm (List.ofFn (fun i : Fin c.gapCount =>
    (⟨(c.gapWeight i).value x (valuesWithPi (actualValues leaves N.toNumbersAlgebra x) Real.pi⁻¹),
      (c.points (c.gapLo i)).q.eval x,(c.points (c.gapHi i)).q.eval x⟩:Piece)))
  pointV : ∀ i,(c.points i).Vsite.eval x=(c.points i).q.eval x ∨
    ((c.points i).Vsite.eval x∈Set.Icc N.old.1 N.old.2 ∧
      (c.points i).q.eval x∈Set.Icc N.old.1 N.old.2)
  bands : N.bands=(if N.oldBand then
    [⟨N.old.1,N.old.2,1+2*nodeDensity N.data.e N.old.1,N.physicalU N.old.1⟩] else [])++List.ofFn (fun i : Fin c.bandCount =>
    (⟨(c.points (c.bandLo i)).q.eval x,(c.points (c.bandHi i)).q.eval x,
      (c.bandBase i).value x (valuesWithPi (actualValues leaves N.toNumbersAlgebra x) Real.pi⁻¹),
      N.physicalU ((c.points (c.bandLo i)).q.eval x)⟩:Energy.BandBlock))
  heads : ∀ h : Helper D,(c.points (c.heads (c.helperIndex h))).q.eval x= -((D.pole h.1).headRate:ℝ)
end EndpointCode
#print axioms piInverse_contains
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

