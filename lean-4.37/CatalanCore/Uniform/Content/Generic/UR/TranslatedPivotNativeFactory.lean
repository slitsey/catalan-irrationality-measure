module

import all CatalanCore.Uniform.Content.Machine.SparsePivotNative
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity
namespace GExpr.PivotDispatch

private def constructionPivotRecipe (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (slots : PivotFloorSlots) (kind : ArmHigherPivotKind) : PivotRecipe :=
  let k := if kind==.degreeOne then indexLiteral 2 else principalPeriodCode slots
  let t := if kind==.degreeOne then indexLiteral 2
    else if kind==.alternating then alternatingPeriodCode
    else if kind==.folded then
      .add currentIndex (.add (.field (slots.tail.getD 0)) (.neg (.mod (.field (slots.tail.getD 0)) 2)))
    else currentIndex
  ⟨armModeRankSuffix M,armModeRankMove M 1,armModeRankMove M (1/2),closedDebit D M,
    slots,k,t,kind==.degreeOne,D.shifts.contains (1/2)⟩

private structure ConstructionPivotLeaf where
  guard : Guard
  kind : ArmHigherPivotKind
  recipe : PivotRecipe

private def ConstructionPivotLeaf.reference (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (leaf : ConstructionPivotLeaf) : GExpr :=
  .choose leaf.guard (closedPivotSyntax D M leaf.kind) (closedLine (closedDebit D M) 0)

private structure ConstructionPivotMode where
  scalar : GExpr
  leaves : List ConstructionPivotLeaf
  pool : FloorPool

private def constructionPivotMode (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) : ConstructionPivotMode :=
  let scalar := (closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u)
  if closedStructured D && closedModeGuard D M then
    let s := armModeRankSuffix M
    let g := armModeRankMove M 1
    let hasHalf := D.shifts.contains (1/2)
    let hasFold := armHigherOrder D == 2 && hasHalf && decide (armModeRankMove M (1/2) ≠ g)
    let pool := includePivotConstants pool s g (armModeRankMove M (1/2)) (closedDebit D M)
    let prepared := preparePivotFloorSlots s g (armModeRankMove M (1/2))
      hasHalf hasFold (armHigherOrder D == 2) pool
    let slots := prepared.1
    let pool := prepared.2
    let leaf := fun guard kind => (⟨guard,kind,constructionPivotRecipe D M slots kind⟩ : ConstructionPivotLeaf)
    let w := closedWindow D M u
    let regular := Guard.and w
      (closedAtom (-Max.max (armHigherCountedLow D M) (Max.max (2*s) (1/12))) 1 true)
    let principal := leaf regular .principal
    let orderTwo := if armHigherOrder D == 2 then
      [leaf regular .degreeOne,
       leaf (.and regular (.integer (closedFloor 0 (g+1)) (closedFloor 0 (g+1+2*s)) true)) .alternating]
      else []
    let folded := if hasFold then
      [leaf (.and w (.and (closedAtom (-s/9) 1 true) (closedAtom (2*s) (-1) true))) .folded]
      else []
    ⟨scalar,principal::(orderTwo++folded),pool⟩
  else ⟨scalar,[],pool⟩

private theorem constructionPivotMode_scalar (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) :
    (constructionPivotMode D M u pool).scalar=
      ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u)) := by
  unfold constructionPivotMode
  split <;> rfl

private theorem constructionPivotMode_reference (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) :
    ((constructionPivotMode D M u pool).leaves.map (ConstructionPivotLeaf.reference D M))=
      closedPivotLeaves D M u := by
  unfold constructionPivotMode closedPivotLeaves
  dsimp only
  split_ifs <;> rfl

private theorem FloorPool.Carries.closedFloorQ (pool : FloorPool) (i : ℕ) (a b : ℚ)
    (h : pool.Carries i (AffineOperand.make true a b)) (values : ℕ → ℤ)
    (env : List ℤ) (x : ℚ) (hr : pool.Ready values env (x:ℝ)) :
    values i=closedIExprQ env x (closedFloor a b) := by
  have hv := FloorPool.Carries.value pool i (AffineOperand.make true a b) h values env (x:ℝ) hr
  rw [AffineOperand.make_reciprocal_cont] at hv
  have hcast : (a:ℝ)+(b:ℝ)*(x:ℝ)⁻¹=((a+b*x⁻¹:ℚ):ℝ) := by
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_inv]
  rw [hcast,Rat.floor_cast] at hv
  simpa only [closedIExprQ,closedFloor,closedAffineQ,Coeff.eval,ICoeff.eval,
    Int.cast_one,mul_one] using hv

private theorem constructionPivotRecipe_principal (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (slots : PivotFloorSlots) (kind : ArmHigherPivotKind) (pool : FloorPool)
    (hv : slots.Valid pool (armModeRankSuffix M) (armModeRankMove M 1) (armModeRankMove M (1/2)))
    (values : ℕ → ℤ) (x : ℚ) (hr : pool.Ready values [] (x:ℝ)) :
    (constructionPivotRecipe D M slots kind).principalCode.eval [] values=
      closedIExprQ [] x (closedPivotK M kind) := by
  have hf := FloorPool.Carries.closedFloorQ pool slots.principal 0 (1+armModeRankMove M 1) hv.1 values [] x hr
  by_cases hd : kind==ArmHigherPivotKind.degreeOne
  · simp only [constructionPivotRecipe,closedPivotK,hd,ite_true,IProgram.eval,indexLiteral,
      IndexForm.eval,closedIExprQ,closedInt,ICoeff.eval,List.getElem?_nil,Option.getD_none,
      mul_zero,add_zero]
  · simp only [constructionPivotRecipe,closedPivotK,hd,Bool.false_eq_true,ite_false,
      principalPeriodCode,IProgram.eval,indexLiteral,IndexForm.eval,closedIExprQ,closedInt,
      ICoeff.eval,List.getElem?_nil,Option.getD_none,mul_zero,add_zero,hf]

private theorem constructionPivotRecipe_total (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (slots : PivotFloorSlots) (kind : ArmHigherPivotKind) (pool : FloorPool)
    (hv : slots.Valid pool (armModeRankSuffix M) (armModeRankMove M 1) (armModeRankMove M (1/2)))
    (hfold : kind=.folded → slots.tail.isSome=true)
    (values : ℕ → ℤ) (K : ℤ) (x : ℚ) (hr : pool.Ready values [K] (x:ℝ)) :
    (constructionPivotRecipe D M slots kind).totalCode.eval [K] values=
      closedIExprQ [K] x (closedPivotT M kind) := by
  cases kind with
  | principal =>
      simp [constructionPivotRecipe,closedPivotT,currentIndex,IProgram.eval,IndexForm.eval,
        closedIExprQ,closedIndex,ICoeff.eval]
  | degreeOne =>
      simp [constructionPivotRecipe,closedPivotT,indexLiteral,IProgram.eval,IndexForm.eval,
        closedIExprQ,closedInt,ICoeff.eval]
  | alternating =>
      simp [constructionPivotRecipe,closedPivotT,alternatingPeriodCode,currentIndex,indexLiteral,
        IProgram.eval,IndexForm.eval,closedIExprQ,closedIndex,closedInt,ICoeff.eval]
  | folded =>
      cases hi : slots.tail with
      | none =>
          have hf := hfold rfl
          simp only [hi,Option.isSome_none,Bool.false_eq_true] at hf
      | some i =>
          have hc : pool.Carries i (AffineOperand.make true 0 (2*armModeRankSuffix M)) := by
            simpa only [hi] using hv.2.2.2.1
          have hf := FloorPool.Carries.closedFloorQ pool i 0 (2*armModeRankSuffix M) hc values [K] x hr
          simp [constructionPivotRecipe,closedPivotT,hi,currentIndex,indexLiteral,IProgram.eval,
            IndexForm.eval,closedIExprQ,closedIndex,ICoeff.eval] at hf ⊢
          rw [hf]

/- Rational interpretation below is proof data. The factory and Native runner
   never call it. It isolates casts from the reference syntax theorem. -/
private structure PivotShapeQ where
  mass : ℚ
  delta : ℚ
  exception : ℚ
  exceptionPrime : ℚ
  shared : ℚ

private def PivotShapeQ.real (a : PivotShapeQ) : ShapeValue :=
  ⟨a.mass,a.delta,a.exception,a.exceptionPrime,a.shared⟩

private def nativeLineQ (D : ℕ) (u v : ℤ) (x : ℚ) : ℚ :=
  (u:ℚ)/D+(v:ℚ)/D*x

private def nativeShapeQ (D : ℕ) (c : PivotConstants) (band : PivotBand) (x : ℚ) : PivotShapeQ :=
  let unit := nativeLineQ D 0 c.unit x
  let move := nativeLineQ D c.move 0 x
  let principal := nativeLineQ D (2*c.principalHalf) 0 x
  let finish := nativeLineQ D (2*c.foldHalf) 0 x
  let halfLeft := nativeLineQ D (-c.principalHalf)
    (if band.degreeOne then c.unit else band.principal*c.halfUnit) x
  let halfRight := nativeLineQ D c.foldHalf
    (if band.degreeOne then -c.unit else -band.total*c.halfUnit) x
  let mass := move+(if band.degreeOne then |halfLeft| else halfLeft)+|halfRight|
  let delta := |nativeLineQ D c.suffix (-band.delta*c.unit) x|
  let exception := if band.degreeOne then
    Max.max 0 (unit-Max.max 0 (nativeLineQ D (2*c.foldHalf) (-c.unit) x)) else 0
  let exceptionPrime := if band.degreeOne then
    Max.max 0 (Min.min unit finish-Max.max 0 (Max.max move (nativeLineQ D (2*c.foldHalf) (-c.unit) x))) else 0
  let shared := if band.degreeOne then
    Max.max 0 (Min.min unit (Min.min principal finish)-Max.max move (Max.max 0 (Max.max
      (nativeLineQ D (2*c.principalHalf) (-c.unit) x)
      (nativeLineQ D (2*c.foldHalf) (-c.unit) x)))) else 0
  ⟨mass,delta,exception,exceptionPrime,shared⟩

private theorem nativeShapeQ_cast (D : ℕ) (c : PivotConstants) (band : PivotBand) (x : ℚ) :
    shapeValue D c band (x:ℝ)=(nativeShapeQ D c band x).real := by
  cases hd : band.degreeOne <;>
    simp only [shapeValue,nativeShapeQ,PivotShapeQ.real,lineValue_atRat,nativeLineQ,hd,
      Bool.false_eq_true,ite_false,ite_true,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_abs,Rat.cast_max,Rat.cast_min,Rat.cast_zero]

private structure PivotTagQ where
  lower : ℚ
  upper : ℚ
  width : ℚ
  complement : ℚ
  lowerHalf : ℚ
  upperHalf : ℚ

private def PivotTagQ.real (a : PivotTagQ) : TagValue :=
  ⟨a.lower,a.upper,a.width,a.complement,a.lowerHalf,a.upperHalf⟩

private def nativeTagQ (D : ℕ) (c : PivotConstants) (band : PivotBand) (j : ℤ) (x : ℚ) : PivotTagQ :=
  let unit := nativeLineQ D 0 c.unit x
  let move := nativeLineQ D c.move 0 x
  let principal := 2*c.principalHalf
  let finish := 2*c.foldHalf
  let C := if band.degreeOne then j else if j<band.principal then band.principal-1 else band.principal
  let T := if band.degreeOne then j+1 else if j<band.principal then band.total
    else if j<band.total then band.total-1 else band.total+1
  let lower := Max.max move (Max.max 0 (Max.max
    (nativeLineQ D principal (-C*c.unit) x) (nativeLineQ D finish (-T*c.unit) x)))
  let upper := Min.min unit (Min.min
    (nativeLineQ D principal ((1-C)*c.unit) x) (nativeLineQ D finish ((1-T)*c.unit) x))
  let width := Max.max 0 (upper-lower)
  let presenceUpper := if j<band.principal then principal else finish
  let occupied := Max.max 0 (Min.min (nativeLineQ D presenceUpper 0 x)
      (nativeLineQ D 0 ((j+1)*c.unit) x)-Max.max move (nativeLineQ D 0 (j*c.unit) x))
  let presence := if j<band.principal then unit-occupied
    else if j<band.total then unit-occupied else occupied
  let seam := nativeLineQ D c.halfGap (c.halfUnit-band.sector*c.unit) x
  let lowerHalf := if band.hasHalf then Max.max 0 (Min.min upper seam-lower) else width
  let upperHalf := if band.hasHalf then Max.max 0 (upper-Max.max lower seam) else 0
  ⟨lower,upper,width,presence-width,lowerHalf,upperHalf⟩

private theorem nativeTagQ_cast (D : ℕ) (c : PivotConstants) (band : PivotBand) (j : ℤ) (x : ℚ) :
    tagValue D c band j (x:ℝ)=(nativeTagQ D c band j x).real := by
  unfold tagValue nativeTagQ PivotTagQ.real
  split_ifs <;>
    simp only [lineValue_atRat,nativeLineQ,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_max,Rat.cast_min,Rat.cast_zero]

private def nativeGainQ (band : PivotBand) (j : ℤ) (shape : PivotShapeQ) (tag : PivotTagQ) : ℚ :=
  let exceptional := band.degreeOne && j==1
  let f := if exceptional then shape.exception else 0
  let f' := if exceptional then shape.exceptionPrime else 0
  let common := 2*tag.width+tag.complement-shape.mass+f
  let solo := tag.width+f'
  if band.hasHalf then Max.max solo (Max.max (common-tag.lowerHalf) (common-tag.upperHalf))
  else Max.max solo common

private theorem nativeGainQ_cast (band : PivotBand) (j : ℤ) (shape : PivotShapeQ) (tag : PivotTagQ) :
    tagGainValue band j shape.real tag.real=(nativeGainQ band j shape tag:ℝ) := by
  by_cases he : (band.degreeOne && j==1)=true <;> by_cases hh : band.hasHalf=true <;>
    simp only [tagGainValue,nativeGainQ,PivotShapeQ.real,PivotTagQ.real,he,hh,
      Bool.false_eq_true,ite_false,ite_true,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_max,Rat.cast_min,
      Rat.cast_ofNat,Int.cast_ofNat,Rat.cast_zero]

private def referenceShapeQ (s g x : ℚ) (band : PivotBand) : PivotShapeQ :=
  let c := 1+g
  let d := 1+g+2*s
  let m := if band.degreeOne then g+(|2*x-c|+|d-2*x|)/2
    else g+((band.principal:ℚ)*x-c+|d-(band.total:ℚ)*x|)/2
  let F := if band.degreeOne then closedQWidth (Max.max 0 (d-x)) x else 0
  let F' := if band.degreeOne then closedQWidth (Max.max 0 (Max.max g (d-x))) (Min.min x d) else 0
  let P := if band.degreeOne then closedQWidth (Max.max 0 (Max.max g (Max.max (c-x) (d-x))))
    (Min.min x (Min.min c d)) else 0
  ⟨m,|s-x*(band.delta:ℚ)|,F,F',P⟩

private theorem nativeShapeQ_eq (D : ℕ) (c : PivotConstants) (band : PivotBand)
    (s g gh debit x : ℚ) (hc : c.Spec D s g gh debit) :
    nativeShapeQ D c band x=referenceShapeQ s g x band := by
  rcases hc with ⟨hu,hh,hg,hp,ht,hs,hgap,hdebit⟩
  have hunit : nativeLineQ D 0 c.unit x=x := by simp [nativeLineQ,hu]
  have hmove : nativeLineQ D c.move 0 x=g := by simp [nativeLineQ,hg]
  have hprincipal : nativeLineQ D (2*c.principalHalf) 0 x=1+g := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,mul_div_assoc,hp,Int.cast_zero,zero_div,zero_mul,add_zero]
    ring
  have hfinish : nativeLineQ D (2*c.foldHalf) 0 x=1+g+2*s := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,mul_div_assoc,ht,Int.cast_zero,zero_div,zero_mul,add_zero]
    ring
  have hprincipalMinus : nativeLineQ D (2*c.principalHalf) (-c.unit) x=1+g-x := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,neg_div,mul_div_assoc,hp,hu]
    ring
  have hfinishMinus : nativeLineQ D (2*c.foldHalf) (-c.unit) x=1+g+2*s-x := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,neg_div,mul_div_assoc,ht,hu]
    ring
  have hleftD : nativeLineQ D (-c.principalHalf) c.unit x=(2*x-(1+g))/2 := by
    simp only [nativeLineQ,Int.cast_neg,neg_div,hp,hu]
    ring
  have hrightD : nativeLineQ D c.foldHalf (-c.unit) x=(1+g+2*s-2*x)/2 := by
    simp only [nativeLineQ,Int.cast_neg,neg_div,ht,hu]
    ring
  have hleftN : nativeLineQ D (-c.principalHalf) (band.principal*c.halfUnit) x=
      ((band.principal:ℚ)*x-(1+g))/2 := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_neg,neg_div,mul_div_assoc,hp,hh]
    ring
  have hrightN : nativeLineQ D c.foldHalf (-band.total*c.halfUnit) x=
      (1+g+2*s-(band.total:ℚ)*x)/2 := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_neg,neg_div,mul_div_assoc,ht,hh]
    ring
  have hdelta : nativeLineQ D c.suffix (-band.delta*c.unit) x=s-x*(band.delta:ℚ) := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_neg,neg_div,mul_div_assoc,hs,hu]
    ring
  have habs2 : |(2:ℚ)|=2 := by norm_num
  cases hd : band.degreeOne <;>
    simp only [nativeShapeQ,referenceShapeQ,hd,Bool.false_eq_true,ite_false,ite_true,
      hunit,hmove,hprincipal,hfinish,hprincipalMinus,hfinishMinus,hleftD,hrightD,hleftN,hrightN,hdelta,
      abs_div,habs2,closedQWidth]
  · congr 1 <;> ring
  · congr 1
    · ring
    · rw [max_left_comm g 0]

private def referenceTagQ (s g gh x : ℚ) (band : PivotBand) (j : ℤ) : PivotTagQ :=
  let C := if band.degreeOne then j else if j<band.principal then band.principal-1 else band.principal
  let T := if band.degreeOne then j+1 else if j<band.principal then band.total
    else if j<band.total then band.total-1 else band.total+1
  let strip := closedQStrip g (1+g) (1+g+2*s) x C T
  let U := closedQWidth strip.1 strip.2
  let N := closedQPresence g (1+g) (1+g+2*s) x band.principal band.total j-U
  let seam := g-gh+(1/2-(band.sector:ℚ))*x
  let U0 := if band.hasHalf then closedQWidth strip.1 (Min.min strip.2 seam) else U
  let U1 := if band.hasHalf then closedQWidth (Max.max strip.1 seam) strip.2 else 0
  ⟨strip.1,strip.2,U,N,U0,U1⟩

private theorem nativeTagQ_eq (D : ℕ) (c : PivotConstants) (band : PivotBand)
    (s g gh debit x : ℚ) (hc : c.Spec D s g gh debit) (j : ℤ) :
    nativeTagQ D c band j x=referenceTagQ s g gh x band j := by
  rcases hc with ⟨hu,hh,hg,hp,ht,hs,hgap,hdebit⟩
  have hunit : nativeLineQ D 0 c.unit x=x := by simp [nativeLineQ,hu]
  have hmove : nativeLineQ D c.move 0 x=g := by simp [nativeLineQ,hg]
  have hprincipal : nativeLineQ D (2*c.principalHalf) 0 x=1+g := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,mul_div_assoc,hp,Int.cast_zero,zero_div,zero_mul,add_zero]
    ring
  have hfinish : nativeLineQ D (2*c.foldHalf) 0 x=1+g+2*s := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,mul_div_assoc,ht,Int.cast_zero,zero_div,zero_mul,add_zero]
    ring
  have hP (z : ℤ) : nativeLineQ D (2*c.principalHalf) (-z*c.unit) x=1+g-(z:ℚ)*x := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,neg_div,mul_div_assoc,hp,hu]
    ring
  have hT (z : ℤ) : nativeLineQ D (2*c.foldHalf) (-z*c.unit) x=1+g+2*s-(z:ℚ)*x := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,neg_div,mul_div_assoc,ht,hu]
    ring
  have hP' (z : ℤ) : nativeLineQ D (2*c.principalHalf) ((1-z)*c.unit) x=1+g-((z:ℚ)-1)*x := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_one,mul_div_assoc,hp,hu]
    ring
  have hT' (z : ℤ) : nativeLineQ D (2*c.foldHalf) ((1-z)*c.unit) x=1+g+2*s-((z:ℚ)-1)*x := by
    simp only [nativeLineQ,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_one,mul_div_assoc,ht,hu]
    ring
  have hU (z : ℤ) : nativeLineQ D 0 (z*c.unit) x=(z:ℚ)*x := by
    simp [nativeLineQ,Int.cast_mul,mul_div_assoc,hu]
  have hseam : nativeLineQ D c.halfGap (c.halfUnit-band.sector*c.unit) x=
      g-gh+(1/2-(band.sector:ℚ))*x := by
    simp only [nativeLineQ,Int.cast_sub,Int.cast_mul,sub_div,mul_div_assoc,hgap,hh,hu,mul_one]
  by_cases hj : j<band.principal <;>
    simp only [nativeTagQ,referenceTagQ,closedQStrip,closedQWidth,closedQPresence,hj,
      ite_true,ite_false,hunit,hmove,hprincipal,hfinish,hP,hT,hP',hT',hU,hseam,
      Int.cast_add,Int.cast_one,max_left_comm g 0]

private def nativeSlotPeriod (band : PivotBand) (slot : ℕ) : ℤ :=
  if band.degreeOne then if slot=0 then 1 else 2
  else if slot=0 then band.principal-1 else if slot=1 then band.total-1 else band.total

private def pivotSlots (band : PivotBand) : List ℕ := if band.degreeOne then [0,1] else [0,1,2]

private theorem periodKeys_slots (band : PivotBand) :
    periodKeys band=(pivotSlots band).map (nativeSlotPeriod band) := by
  cases h : band.degreeOne <;> simp [periodKeys,pivotSlots,nativeSlotPeriod,h]

private def referenceSlotTagQ (s g gh x : ℚ) (band : PivotBand)
    (kind : ArmHigherPivotKind) (slot : ℕ) : PivotTagQ :=
  let tag := closedQSolo g (1+g) (1+g+2*s) x kind band.principal band.total slot
  let j := tag.1
  let lo := tag.2.1
  let hi := tag.2.2
  let U := closedQWidth lo hi
  let N := closedQPresence g (1+g) (1+g+2*s) x band.principal band.total j-U
  let seam := g-gh+(1/2-(band.sector:ℚ))*x
  let U0 := if band.hasHalf then closedQWidth lo (Min.min hi seam) else U
  let U1 := if band.hasHalf then closedQWidth (Max.max lo seam) hi else 0
  ⟨lo,hi,U,N,U0,U1⟩

private theorem referenceTagQ_slot (s g gh x : ℚ) (band : PivotBand)
    (kind : ArmHigherPivotKind) (hkind : band.degreeOne=(kind==.degreeOne)) (slot : ℕ) :
    referenceTagQ s g gh x band (nativeSlotPeriod band slot)=referenceSlotTagQ s g gh x band kind slot := by
  unfold referenceTagQ referenceSlotTagQ closedQSolo nativeSlotPeriod
  dsimp only
  rw [← hkind]
  split_ifs <;> simp_all only [ite_true,ite_false]
  all_goals norm_num only

private theorem nativeSlotPeriod_source (s g x : ℚ) (band : PivotBand)
    (kind : ArmHigherPivotKind) (hkind : band.degreeOne=(kind==.degreeOne)) (slot : ℕ) :
    (closedQSolo g (1+g) (1+g+2*s) x kind band.principal band.total slot).1=
      nativeSlotPeriod band slot := by
  unfold closedQSolo nativeSlotPeriod
  rw [← hkind]
  split_ifs <;> rfl

private theorem nativeGainQ_slot (s g gh x : ℚ) (band : PivotBand)
    (kind : ArmHigherPivotKind) (hkind : band.degreeOne=(kind==.degreeOne))
    (shape : PivotShapeQ) (slot : ℕ) :
    nativeGainQ band (nativeSlotPeriod band slot) shape
        (referenceTagQ s g gh x band (nativeSlotPeriod band slot))=
      closedQTagGain g gh s x shape.mass shape.exception shape.exceptionPrime
        (g-gh+(1/2-(band.sector:ℚ))*x) band.hasHalf kind band.principal band.total slot := by
  rw [referenceTagQ_slot s g gh x band kind hkind slot]
  have hj := nativeSlotPeriod_source s g x band kind hkind slot
  unfold nativeGainQ referenceSlotTagQ closedQTagGain
  simp only [hj,← hkind]
  cases hh : band.hasHalf <;>
    simp only [hh,Bool.false_eq_true,ite_false,ite_true,zero_mul,one_mul,sub_zero,max_self]

private def nativePivotQ (D : ℕ) (c : PivotConstants) (band : PivotBand) (x : ℚ) : ℚ :=
  let shape := nativeShapeQ D c band x
  let gain := (periodKeys band).foldl
    (fun a j => Max.max a (nativeGainQ band j shape (nativeTagQ D c band j x)))
    (shape.delta+shape.shared)
  Min.min 0 (gain+nativeLineQ D c.debit 0 x)

private theorem nativePivotQ_cast (D : ℕ) (c : PivotConstants) (band : PivotBand) (x : ℚ) :
    pivotValue D c band (x:ℝ)=(nativePivotQ D c band x:ℝ) := by
  cases hd : band.degreeOne <;>
    simp only [pivotValue,nativePivotQ,periodKeys,hd,Bool.false_eq_true,ite_false,ite_true,
      List.foldl_cons,List.foldl_nil,nativeShapeQ_cast,nativeTagQ_cast,nativeGainQ_cast,
      lineValue_atRat,nativeLineQ,Rat.cast_min,Rat.cast_max,Rat.cast_add,Rat.cast_zero]
  all_goals simp only [PivotShapeQ.real]

private theorem nativePivotQ_slots (D : ℕ) (c : PivotConstants) (band : PivotBand)
    (s g gh debit x : ℚ) (hc : c.Spec D s g gh debit)
    (kind : ArmHigherPivotKind) (hkind : band.degreeOne=(kind==.degreeOne)) :
    nativePivotQ D c band x=
      Min.min 0 ((pivotSlots band).foldl (fun a slot => Max.max a
        (closedQTagGain g gh s x (referenceShapeQ s g x band).mass
          (referenceShapeQ s g x band).exception (referenceShapeQ s g x band).exceptionPrime
          (g-gh+(1/2-(band.sector:ℚ))*x) band.hasHalf kind band.principal band.total slot))
        ((referenceShapeQ s g x band).delta+(referenceShapeQ s g x band).shared)+debit) := by
  unfold nativePivotQ
  dsimp only
  rw [periodKeys_slots,List.foldl_map,nativeShapeQ_eq D c band s g gh debit x hc]
  simp only [nativeTagQ_eq D c band s g gh debit x hc,
    nativeGainQ_slot s g gh x band kind hkind,nativeLineQ,
    hc.2.2.2.2.2.2.2,Int.cast_zero,zero_div,zero_mul,add_zero]

private theorem nativePivotQ_source (D : ℕ) (c : PivotConstants) (band : PivotBand)
    (s g gh debit x : ℚ) (hc : c.Spec D s g gh debit) (hx : x≠0)
    (kind : ArmHigherPivotKind) (hkind : band.degreeOne=(kind==.degreeOne)) (k t : IExpr)
    (hK : band.principal=closedIExprQ [] x k)
    (hT : band.total=closedIExprQ [band.principal] x t)
    (hdelta : band.delta=⌊s/x+1/2⌋)
    (hsector : band.hasHalf=true → band.sector=⌊1/2+(g-gh)/x⌋) :
    nativePivotQ D c band x=
      closedExprQ [] x (closedPivotBodySyntaxCore s g gh debit band.hasHalf kind k t) := by
  have hseam (hh : band.hasHalf=true) :
      g-gh+(1/2-(band.sector:ℚ))*x=
        x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋:ℤ)) := by
    rw [hsector hh]
    field_simp [hx] <;> ring
  have hgain (m F F' : ℚ) (slot : ℕ) :
      closedQTagGain g gh s x m F F' (g-gh+(1/2-(band.sector:ℚ))*x)
          band.hasHalf kind band.principal band.total slot=
        closedQTagGain g gh s x m F F'
          (x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋:ℤ)))
          band.hasHalf kind band.principal band.total slot := by
    cases hh : band.hasHalf with
    | false => simp only [closedQTagGain,hh,Bool.false_eq_true,ite_false,zero_mul,sub_zero]
    | true => rw [hseam hh]
  have href := closedPivotBodySyntaxCore_Q s g gh debit band.hasHalf kind k t x hx
  dsimp only at href
  rw [← hK,← hT] at href
  rw [nativePivotQ_slots D c band s g gh debit x hc kind hkind]
  simpa only [referenceShapeQ,pivotSlots,hkind,hdelta,hgain] using href.symm

private theorem TypedPivotHeader.consumeCached_source_correct (D : ℕ) (hD : 0<D)
    (header : TypedPivotHeader) (values : ℕ → ℤ) (lo hi : NativePoint) (hlo : 0<lo.value)
    (E : GExpr)
    (hsource : ∀ q : ℚ, 0<q → lo.value<q → q<hi.value →
      nativePivotQ D header.constants (header.band [] values) q=closedExprQ [] q E) :
    GExpr.ChartCompile.Correct E [] lo.value hi.value
      ((header.consumeCached lo hi (header.prepareCached [] values lo hi)).map (FrozenForm.emit D)) := by
  have hfield := TypedPivotHeader.consumeCached_correct D hD header [] values lo hi
  apply correct_of_rational E [] lo.value hi.value hlo _ hfield.1
  intro q hq r hr hx
  have hw := hfield.1.active r hr (q:ℝ) hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  have hv := hfield.2 a ha (q:ℝ) hx
  have he := hsource q hq (Rat.cast_lt.mp hw.1) (Rat.cast_lt.mp hw.2)
  exact hv.trans ((nativePivotQ_cast D header.constants (header.band [] values) q).trans
    ((congrArg (fun z : ℚ => (z:ℝ)) he).trans (closedExprQ_cast E [] q).symm))

private theorem constructionPivotRecipe_source (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (slots : PivotFloorSlots) (kind : ArmHigherPivotKind) (pool : FloorPool)
    (hv : slots.Valid pool (armModeRankSuffix M) (armModeRankMove M 1) (armModeRankMove M (1/2)))
    (hhalf : slots.sector.isSome=D.shifts.contains (1/2))
    (hfold : kind=.folded → slots.tail.isSome=true)
    (den : ℕ) (hden : 0<den) (header : TypedPivotHeader)
    (hfinal : (constructionPivotRecipe D M slots kind).finalize? den=some header)
    (values : ℕ → ℤ) (x : ℚ) (hx : x≠0) (hr : pool.Ready values [] (x:ℝ)) :
    nativePivotQ den header.constants (header.band [] values) x=
      closedExprQ [] x (closedPivotSyntax D M kind) := by
  have hmeta := PivotRecipe.finalize?_spec (constructionPivotRecipe D M slots kind) den hden header hfinal
  rcases hmeta with ⟨hc,hslots,hk,ht,hdegree,hh⟩
  change header.constants.Spec den (armModeRankSuffix M) (armModeRankMove M 1)
    (armModeRankMove M (1/2)) (closedDebit D M) at hc
  change header.slots=slots at hslots
  change header.degreeOne=(kind==.degreeOne) at hdegree
  change header.hasHalf=D.shifts.contains (1/2) at hh
  have hK : (header.band [] values).principal=closedIExprQ [] x (closedPivotK M kind) := by
    change header.principalCode.eval [] values=_
    rw [hk]
    exact constructionPivotRecipe_principal D M slots kind pool hv values x hr
  have hT : (header.band [] values).total=
      closedIExprQ [(header.band [] values).principal] x (closedPivotT M kind) := by
    change header.totalCode.eval [(header.band [] values).principal] values=_
    rw [ht]
    exact constructionPivotRecipe_total D M slots kind pool hv hfold values
      (header.band [] values).principal x
      (FloorPool.ready_env pool values [] [(header.band [] values).principal] (x:ℝ) hr)
  have hdelta : (header.band [] values).delta=⌊armModeRankSuffix M/x+1/2⌋ := by
    change values header.slots.delta=_
    rw [hslots]
    have hf := FloorPool.Carries.closedFloorQ pool slots.delta (1/2) (armModeRankSuffix M)
      hv.2.1 values [] x hr
    have he : (1/2:ℚ)+armModeRankSuffix M*x⁻¹=armModeRankSuffix M/x+1/2 := by
      simp only [div_eq_mul_inv]
      ring
    simpa only [closedIExprQ,closedFloor,closedAffineQ,Coeff.eval,ICoeff.eval,
      Int.cast_one,mul_one,he] using hf
  have hsector : (header.band [] values).hasHalf=true →
      (header.band [] values).sector=⌊1/2+(armModeRankMove M 1-armModeRankMove M (1/2))/x⌋ := by
    intro hhas
    have hsome : slots.sector.isSome=true := hhalf.trans (hh.symm.trans hhas)
    cases hi : slots.sector with
    | none => simp only [hi,Option.isSome_none,Bool.false_eq_true] at hsome
    | some i =>
        have hcarry : pool.Carries i
            (AffineOperand.make true (1/2) (armModeRankMove M 1-armModeRankMove M (1/2))) := by
          simpa only [hi] using hv.2.2.1
        have hf := FloorPool.Carries.closedFloorQ pool i (1/2)
          (armModeRankMove M 1-armModeRankMove M (1/2)) hcarry values [] x hr
        change (match header.slots.sector with | none => 0 | some i => values i)=_
        rw [hslots,hi]
        simpa only [closedIExprQ,closedFloor,closedAffineQ,Coeff.eval,ICoeff.eval,
          Int.cast_one,mul_one,div_eq_mul_inv] using hf
  have hout := nativePivotQ_source den header.constants (header.band [] values)
    (armModeRankSuffix M) (armModeRankMove M 1) (armModeRankMove M (1/2)) (closedDebit D M) x
    hc hx kind hdegree (closedPivotK M kind) (closedPivotT M kind) hK hT hdelta hsector
  change nativePivotQ den header.constants (header.band [] values) x=
    closedExprQ [] x (closedPivotBodySyntaxCore (armModeRankSuffix M) (armModeRankMove M 1)
      (armModeRankMove M (1/2)) (closedDebit D M) header.hasHalf kind
      (closedPivotK M kind) (closedPivotT M kind)) at hout
  simpa only [closedPivotSyntax,hh] using hout

private theorem constructionPivotRecipe_correct (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (slots : PivotFloorSlots) (kind : ArmHigherPivotKind) (pool : FloorPool)
    (hv : slots.Valid pool (armModeRankSuffix M) (armModeRankMove M 1) (armModeRankMove M (1/2)))
    (hhalf : slots.sector.isSome=D.shifts.contains (1/2))
    (hfold : kind=.folded → slots.tail.isSome=true)
    (den : ℕ) (hden : 0<den) (header : TypedPivotHeader)
    (hfinal : (constructionPivotRecipe D M slots kind).finalize? den=some header)
    (values : ℕ → ℤ) (lo hi : NativePoint) (hlo : 0<lo.value)
    (hready : ∀ q : ℚ, lo.value<q → q<hi.value → pool.Ready values [] (q:ℝ)) :
    GExpr.ChartCompile.Correct (closedPivotSyntax D M kind) [] lo.value hi.value
      ((header.consumeCached lo hi (header.prepareCached [] values lo hi)).map (FrozenForm.emit den)) := by
  apply TypedPivotHeader.consumeCached_source_correct den hden header values lo hi hlo
  intro q hq hql hqh
  exact constructionPivotRecipe_source D M slots kind pool hv hhalf hfold den hden header hfinal
    values q hq.ne' (hready q hql hqh)

private theorem includePivotConstants_coherent (pool : FloorPool) (hp : pool.Coherent)
    (s g gh debit : ℚ) : (includePivotConstants pool s g gh debit).Coherent := by
  have h (qs : List ℚ) (p : FloorPool) (hp : p.Coherent) :
      (includeConstantList p qs).Coherent := by
    induction qs generalizing p with
    | nil => exact hp
    | cons q qs ih => exact ih (p.includeCoeff (NativeCoeff.make q ⟨1,0,0,0⟩)) hp
  exact h (pivotConstantArguments s g gh debit) pool hp

private theorem internFloor_denominator (a : AffineOperand) (pool : FloorPool) :
    (internFloor a pool).2.denominator=pool.denominator := by
  unfold internFloor
  split <;> rfl

private theorem preparePivotFloorSlots_denominator (s g gh : ℚ) (hasHalf hasFold hasAlternating : Bool)
    (pool : FloorPool) :
    (preparePivotFloorSlots s g gh hasHalf hasFold hasAlternating pool).2.denominator=pool.denominator := by
  cases hasHalf <;> cases hasFold <;> cases hasAlternating <;>
    simp only [preparePivotFloorSlots,Bool.false_eq_true,ite_false,ite_true,internFloor_denominator]

private def ConstructionPivotLeaf.Valid (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (pool : FloorPool) (leaf : ConstructionPivotLeaf) : Prop :=
  leaf.recipe=constructionPivotRecipe D M leaf.recipe.slots leaf.kind ∧
  leaf.recipe.slots.Valid pool (armModeRankSuffix M) (armModeRankMove M 1) (armModeRankMove M (1/2)) ∧
  leaf.recipe.slots.sector.isSome=D.shifts.contains (1/2) ∧
  (leaf.kind=.folded → leaf.recipe.slots.tail.isSome=true)

attribute [local irreducible] preparePivotFloorSlots includePivotConstants

private theorem constructionPivotMode_valid (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (hp : pool.Coherent) :
    let result := constructionPivotMode D M u pool
    result.pool.Coherent ∧ ∀ leaf∈result.leaves, ConstructionPivotLeaf.Valid D M result.pool leaf := by
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let gh := armModeRankMove M (1/2)
  let hasHalf := D.shifts.contains (1/2)
  let hasFold := armHigherOrder D == 2 && hasHalf && decide (gh≠g)
  let coeffs := includePivotConstants pool s g gh (closedDebit D M)
  let prepared := preparePivotFloorSlots s g gh hasHalf hasFold (armHigherOrder D == 2) coeffs
  have hcoeffs : coeffs.Coherent := includePivotConstants_coherent pool hp s g gh (closedDebit D M)
  have hpool : prepared.2.Coherent := preparePivotFloorSlots_coherent s g gh hasHalf hasFold
    (armHigherOrder D == 2) coeffs hcoeffs
  have hvalid := preparePivotFloorSlots_valid s g gh hasHalf hasFold (armHigherOrder D == 2) coeffs hcoeffs
  have hflags := preparePivotFloorSlots_flags s g gh hasHalf hasFold (armHigherOrder D == 2) coeffs
  have hleaf (guard : Guard) (kind : ArmHigherPivotKind) (hf : kind=.folded → hasFold=true) :
      ConstructionPivotLeaf.Valid D M prepared.2
        ⟨guard,kind,constructionPivotRecipe D M prepared.1 kind⟩ :=
    ⟨rfl,hvalid,hflags.1,fun h => hflags.2.1.trans (hf h)⟩
  unfold constructionPivotMode
  split
  · refine ⟨hpool,?_⟩
    intro leaf hm
    simp only [List.mem_cons,List.mem_append] at hm
    rcases hm with rfl | hm | hm
    · exact hleaf _ .principal (by intro h; cases h)
    · split at hm
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl
        · exact hleaf _ .degreeOne (by intro h; cases h)
        · exact hleaf _ .alternating (by intro h; cases h)
      · simp only [List.not_mem_nil] at hm
    · split at hm
      · rename_i hfold
        simp only [List.mem_singleton] at hm
        subst leaf
        exact hleaf _ .folded (fun _ => hfold)
      · simp only [List.not_mem_nil] at hm
  · exact ⟨hp,by intro leaf hm; simp only [List.not_mem_nil] at hm⟩

private theorem constructionPivotMode_constants_den (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (leaf : ConstructionPivotLeaf)
    (hm : leaf∈(constructionPivotMode D M u pool).leaves) (q : ℚ)
    (hq : q∈pivotConstantArguments (armModeRankSuffix M) (armModeRankMove M 1)
      (armModeRankMove M (1/2)) (closedDebit D M)) :
    q.den ∣ (constructionPivotMode D M u pool).pool.denominator := by
  by_cases ha : (closedStructured D && closedModeGuard D M)=true
  · simpa only [constructionPivotMode,ha,ite_true,preparePivotFloorSlots_denominator] using
      includePivotConstants_den pool (armModeRankSuffix M) (armModeRankMove M 1)
        (armModeRankMove M (1/2)) (closedDebit D M) q hq
  · simp only [constructionPivotMode,ha,Bool.false_eq_true,ite_false,List.not_mem_nil] at hm

private theorem PivotRecipe.finalize?_exists (recipe : PivotRecipe) (D : ℕ)
    (hd : ∀ q∈pivotConstantArguments recipe.suffix recipe.move recipe.halfMove recipe.debit, q.den ∣ D) :
    ∃ header, recipe.finalize? D=some header := by
  obtain ⟨c,hc⟩ := preparePivotConstants?_exists D recipe.suffix recipe.move recipe.halfMove recipe.debit hd
  exact ⟨⟨c,recipe.slots,recipe.principalCode,recipe.totalCode,recipe.degreeOne,recipe.hasHalf⟩,
    by simp only [PivotRecipe.finalize?,hc,Option.bind_eq_bind',Option.bind_some]; rfl⟩

private theorem ConstructionPivotLeaf.parameters (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (pool : FloorPool) (leaf : ConstructionPivotLeaf) (h : ConstructionPivotLeaf.Valid D M pool leaf) :
    leaf.recipe.suffix=armModeRankSuffix M ∧ leaf.recipe.move=armModeRankMove M 1 ∧
      leaf.recipe.halfMove=armModeRankMove M (1/2) ∧ leaf.recipe.debit=closedDebit D M :=
  ⟨congrArg PivotRecipe.suffix h.1,congrArg PivotRecipe.move h.1,
    congrArg PivotRecipe.halfMove h.1,congrArg PivotRecipe.debit h.1⟩

private theorem constructionPivotMode_finalize_exists (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (hp : pool.Coherent) (leaf : ConstructionPivotLeaf)
    (hm : leaf∈(constructionPivotMode D M u pool).leaves) :
    ∃ header, leaf.recipe.finalize? (constructionPivotMode D M u pool).pool.denominator=some header := by
  have hvalid := (constructionPivotMode_valid D M u pool hp).2 leaf hm
  rcases ConstructionPivotLeaf.parameters D M _ leaf hvalid with ⟨hs,hg,hh,hd⟩
  apply PivotRecipe.finalize?_exists
  intro q hq
  apply constructionPivotMode_constants_den D M u pool leaf hm q
  simpa only [hs,hg,hh,hd] using hq

private theorem constructionPivotMode_leaf_correct (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (hp : pool.Coherent) (leaf : ConstructionPivotLeaf)
    (hm : leaf∈(constructionPivotMode D M u pool).leaves) (header : TypedPivotHeader)
    (hfinal : leaf.recipe.finalize? (constructionPivotMode D M u pool).pool.denominator=some header)
    (values : ℕ → ℤ) (lo hi : NativePoint) (hlo : 0<lo.value)
    (hready : ∀ q : ℚ, lo.value<q → q<hi.value →
      (constructionPivotMode D M u pool).pool.Ready values [] (q:ℝ)) :
    GExpr.ChartCompile.Correct (closedPivotSyntax D M leaf.kind) [] lo.value hi.value
      ((header.consumeCached lo hi (header.prepareCached [] values lo hi)).map
        (FrozenForm.emit (constructionPivotMode D M u pool).pool.denominator)) := by
  have hv := (constructionPivotMode_valid D M u pool hp).2 leaf hm
  apply constructionPivotRecipe_correct D M leaf.recipe.slots leaf.kind _ hv.2.1 hv.2.2.1 hv.2.2.2
    _ (constructionPivotMode D M u pool).pool.denPositive header _ values lo hi hlo hready
  rw [← hv.1]
  exact hfinal

private structure FinalPivotLeaf where
  guard : Guard
  kind : ArmHigherPivotKind
  header : TypedPivotHeader

private def ConstructionPivotLeaf.finalize? (leaf : ConstructionPivotLeaf) (den : ℕ) : Option FinalPivotLeaf := do
  let header ← leaf.recipe.finalize? den
  header.withMaterialized fun header => some ⟨leaf.guard,leaf.kind,header⟩

private def FinalPivotLeaf.run (leaf : FinalPivotLeaf) (values : ℕ → ℤ) (lo hi : NativePoint) : FieldChart :=
  leaf.header.runChecked [] values lo hi

private theorem ConstructionPivotLeaf.finalize?_eq (leaf : ConstructionPivotLeaf) (den : ℕ) :
    leaf.finalize? den=(leaf.recipe.finalize? den).map (fun header => ⟨leaf.guard,leaf.kind,header⟩) := by
  cases h : leaf.recipe.finalize? den <;>
    simp only [ConstructionPivotLeaf.finalize?,h,Option.bind_eq_bind',Option.bind_none,Option.bind_some,
      TypedPivotHeader.withMaterialized_eq,Option.map_none,Option.map_some]

private theorem constructionPivotMode_final_correct (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (hp : pool.Coherent) (leaf : ConstructionPivotLeaf)
    (hm : leaf∈(constructionPivotMode D M u pool).leaves) (final : FinalPivotLeaf)
    (hf : leaf.finalize? (constructionPivotMode D M u pool).pool.denominator=some final)
    (values : ℕ → ℤ) (lo hi : NativePoint) (hlo : 0<lo.value)
    (hready : ∀ q : ℚ, lo.value<q → q<hi.value →
      (constructionPivotMode D M u pool).pool.Ready values [] (q:ℝ)) :
    final.guard=leaf.guard ∧ final.kind=leaf.kind ∧
    GExpr.ChartCompile.Correct (closedPivotSyntax D M leaf.kind) [] lo.value hi.value
      ((final.run values lo hi).map (FrozenForm.emit (constructionPivotMode D M u pool).pool.denominator)) := by
  rw [ConstructionPivotLeaf.finalize?_eq] at hf
  cases h : leaf.recipe.finalize? (constructionPivotMode D M u pool).pool.denominator with
  | none => simp only [h,Option.map_none,reduceCtorEq] at hf
  | some header =>
      have he : (⟨leaf.guard,leaf.kind,header⟩ : FinalPivotLeaf)=final := by
        simpa only [h,Option.map_some,Option.some.injEq] using hf
      subst final
      refine ⟨rfl,rfl,?_⟩
      simp only [FinalPivotLeaf.run,TypedPivotHeader.runChecked_eq]
      exact constructionPivotMode_leaf_correct D M u pool hp leaf hm header h values lo hi hlo hready

private theorem ConstructionPivotLeaf.finalize?_fields (leaf : ConstructionPivotLeaf) (den : ℕ)
    (final : FinalPivotLeaf) (hf : leaf.finalize? den=some final) :
    final.guard=leaf.guard ∧ final.kind=leaf.kind := by
  rw [ConstructionPivotLeaf.finalize?_eq] at hf
  cases h : leaf.recipe.finalize? den with
  | none => simp only [h,Option.map_none,reduceCtorEq] at hf
  | some header =>
      have he : (⟨leaf.guard,leaf.kind,header⟩ : FinalPivotLeaf)=final := by
        simpa only [h,Option.map_some,Option.some.injEq] using hf
      subst final
      exact ⟨rfl,rfl⟩

private def finalizePivotLeaves? (den : ℕ) : List ConstructionPivotLeaf → Option (List FinalPivotLeaf)
  | [] => some []
  | leaf::leaves => do
      let final ← leaf.finalize? den
      let rest ← finalizePivotLeaves? den leaves
      pure (final::rest)

private theorem finalizePivotLeaves?_exists (den : ℕ) (leaves : List ConstructionPivotLeaf)
    (h : ∀ leaf∈leaves, ∃ final, leaf.finalize? den=some final) :
    ∃ finals, finalizePivotLeaves? den leaves=some finals := by
  induction leaves with
  | nil => exact ⟨[],rfl⟩
  | cons leaf leaves ih =>
      obtain ⟨final,hf⟩ := h leaf List.mem_cons_self
      obtain ⟨rest,hr⟩ := ih (fun a ha => h a (List.mem_cons_of_mem leaf ha))
      exact ⟨final::rest,by simp only [finalizePivotLeaves?,hf,hr,
        Option.bind_eq_bind',Option.bind_some]; rfl⟩

private theorem finalizePivotLeaves?_mem (den : ℕ) (leaves : List ConstructionPivotLeaf)
    (finals : List FinalPivotLeaf) (h : finalizePivotLeaves? den leaves=some finals) :
    ∀ final∈finals, ∃ leaf∈leaves, leaf.finalize? den=some final := by
  induction leaves generalizing finals with
  | nil =>
      have he : ([] : List FinalPivotLeaf)=finals := Option.some.inj h
      subst finals
      simp only [List.not_mem_nil,false_implies,implies_true]
  | cons leaf leaves ih =>
      cases hf : leaf.finalize? den with
      | none => simp [finalizePivotLeaves?,hf] at h
      | some final =>
          cases hr : finalizePivotLeaves? den leaves with
          | none => simp [finalizePivotLeaves?,hf,hr] at h
          | some rest =>
              have he : final::rest=finals := by simpa [finalizePivotLeaves?,hf,hr] using h
              subst finals
              intro a ha
              rcases List.mem_cons.mp ha with rfl | ha
              · exact ⟨leaf,List.mem_cons_self,hf⟩
              · obtain ⟨b,hb,hba⟩ := ih rest hr a ha
                exact ⟨b,List.mem_cons_of_mem leaf hb,hba⟩

private def FinalPivotLeaf.reference (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (leaf : FinalPivotLeaf) : GExpr :=
  .choose leaf.guard (closedPivotSyntax D M leaf.kind) (closedLine (closedDebit D M) 0)

private theorem finalizePivotLeaves?_reference (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (den : ℕ) (leaves : List ConstructionPivotLeaf) (finals : List FinalPivotLeaf)
    (h : finalizePivotLeaves? den leaves=some finals) :
    finals.map (FinalPivotLeaf.reference D M)=leaves.map (ConstructionPivotLeaf.reference D M) := by
  induction leaves generalizing finals with
  | nil =>
      have he : ([] : List FinalPivotLeaf)=finals := Option.some.inj h
      subst finals
      rfl
  | cons leaf leaves ih =>
      cases hf : leaf.finalize? den with
      | none => simp [finalizePivotLeaves?,hf] at h
      | some final =>
          cases hr : finalizePivotLeaves? den leaves with
          | none => simp [finalizePivotLeaves?,hf,hr] at h
          | some rest =>
              have he : final::rest=finals := by simpa [finalizePivotLeaves?,hf,hr] using h
              subst finals
              have hfields := ConstructionPivotLeaf.finalize?_fields leaf den final hf
              simp only [List.map_cons,ih rest hr,FinalPivotLeaf.reference,
                ConstructionPivotLeaf.reference,hfields.1,hfields.2]

private structure FinalPivotMode where
  scalar : GExpr
  leaves : List FinalPivotLeaf
  pool : FloorPool

private def constructionPivotMode? (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) : Option FinalPivotMode := do
  let raw := constructionPivotMode D M u pool
  let leaves ← finalizePivotLeaves? raw.pool.denominator raw.leaves
  pure ⟨raw.scalar,leaves,raw.pool⟩

private theorem constructionPivotMode?_exists (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (hp : pool.Coherent) :
    ∃ final, constructionPivotMode? D M u pool=some final := by
  have h (leaf : ConstructionPivotLeaf) (hm : leaf∈(constructionPivotMode D M u pool).leaves) :
      ∃ final, leaf.finalize? (constructionPivotMode D M u pool).pool.denominator=some final := by
    obtain ⟨header,hh⟩ := constructionPivotMode_finalize_exists D M u pool hp leaf hm
    exact ⟨⟨leaf.guard,leaf.kind,header⟩,by
      simp only [ConstructionPivotLeaf.finalize?_eq,hh,Option.map_some]⟩
  obtain ⟨leaves,hl⟩ := finalizePivotLeaves?_exists _ _ h
  exact ⟨⟨(constructionPivotMode D M u pool).scalar,leaves,(constructionPivotMode D M u pool).pool⟩,
    by simp only [constructionPivotMode?,hl,Option.bind_eq_bind',Option.bind_some]; rfl⟩

private def FinalPivotMode.reference (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (mode : FinalPivotMode) : GExpr :=
  let E := mode.leaves.foldl (fun acc leaf => .max acc (leaf.reference D M)) mode.scalar
  if closedEntryPresent D M then
    .choose (closedAtom (armModeRankSuffix M/128) (-1) true) (closedLine (closedDebit D M) 0) E
  else E

private theorem constructionPivotMode?_reference (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (final : FinalPivotMode) (h : constructionPivotMode? D M u pool=some final) :
    final.reference D M=translatedClosedModeTemplate D M u := by
  cases hl : finalizePivotLeaves? (constructionPivotMode D M u pool).pool.denominator
      (constructionPivotMode D M u pool).leaves with
  | none => simp [constructionPivotMode?,hl] at h
  | some leaves =>
      have he : (⟨(constructionPivotMode D M u pool).scalar,leaves,
          (constructionPivotMode D M u pool).pool⟩ : FinalPivotMode)=final := by
        simpa [constructionPivotMode?,hl] using h
      subst final
      have href := (finalizePivotLeaves?_reference D M _ _ leaves hl).trans
        (constructionPivotMode_reference D M u pool)
      have hfold := congrArg (fun es : List GExpr => es.foldl GExpr.max ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u))) href
      simp only [List.foldl_map] at hfold
      simpa only [FinalPivotMode.reference,translatedClosedModeTemplate,
        constructionPivotMode_scalar,hfold] using
        (rfl : translatedClosedModeTemplate D M u=translatedClosedModeTemplate D M u)

private theorem constructionPivotMode?_pool (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (final : FinalPivotMode) (h : constructionPivotMode? D M u pool=some final) :
    final.pool=(constructionPivotMode D M u pool).pool := by
  cases hl : finalizePivotLeaves? (constructionPivotMode D M u pool).pool.denominator
      (constructionPivotMode D M u pool).leaves with
  | none => simp [constructionPivotMode?,hl] at h
  | some leaves =>
      have he : (⟨(constructionPivotMode D M u pool).scalar,leaves,
          (constructionPivotMode D M u pool).pool⟩ : FinalPivotMode)=final := by
        simpa [constructionPivotMode?,hl] using h
      subst final
      rfl

private theorem constructionPivotMode?_leaf_correct (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (hp : pool.Coherent) (final : FinalPivotMode)
    (hf : constructionPivotMode? D M u pool=some final) (leaf : FinalPivotLeaf) (hm : leaf∈final.leaves)
    (values : ℕ → ℤ) (lo hi : NativePoint) (hlo : 0<lo.value)
    (hready : ∀ q : ℚ, lo.value<q → q<hi.value → final.pool.Ready values [] (q:ℝ)) :
    GExpr.ChartCompile.Correct (closedPivotSyntax D M leaf.kind) [] lo.value hi.value
      ((leaf.run values lo hi).map (FrozenForm.emit final.pool.denominator)) := by
  cases hl : finalizePivotLeaves? (constructionPivotMode D M u pool).pool.denominator
      (constructionPivotMode D M u pool).leaves with
  | none => simp [constructionPivotMode?,hl] at hf
  | some leaves =>
      have he : (⟨(constructionPivotMode D M u pool).scalar,leaves,
          (constructionPivotMode D M u pool).pool⟩ : FinalPivotMode)=final := by
        simpa [constructionPivotMode?,hl] using hf
      subst final
      obtain ⟨raw,hraw,hfinal⟩ := finalizePivotLeaves?_mem _ _ leaves hl leaf hm
      have hc := constructionPivotMode_final_correct D M u pool hp raw hraw leaf hfinal values lo hi hlo hready
      simpa only [hc.2.1] using hc.2.2

/- The outer assembler may extend the same pool with guard operands and choose
   lcm(body denominator, guard denominator). Recipes finalize only afterwards. -/
private theorem constructionPivotMode_finalize_exists_at (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (hp : pool.Coherent) (den : ℕ)
    (hden : (constructionPivotMode D M u pool).pool.denominator ∣ den) :
    ∃ leaves, finalizePivotLeaves? den (constructionPivotMode D M u pool).leaves=some leaves := by
  apply finalizePivotLeaves?_exists
  intro leaf hm
  have hv := (constructionPivotMode_valid D M u pool hp).2 leaf hm
  rcases ConstructionPivotLeaf.parameters D M _ leaf hv with ⟨hs,hg,hh,hd⟩
  obtain ⟨header,hheader⟩ := PivotRecipe.finalize?_exists leaf.recipe den (by
    intro q hq
    have hq' : q∈pivotConstantArguments (armModeRankSuffix M) (armModeRankMove M 1)
        (armModeRankMove M (1/2)) (closedDebit D M) := by simpa only [hs,hg,hh,hd] using hq
    exact (constructionPivotMode_constants_den D M u pool leaf hm q hq').trans hden)
  exact ⟨⟨leaf.guard,leaf.kind,header⟩,by
    simp only [ConstructionPivotLeaf.finalize?_eq,hheader,Option.map_some]⟩

private theorem constructionPivotMode_final_correct_at (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (pool : FloorPool) (hp : pool.Coherent) (den : ℕ) (hden : 0<den)
    (leaves : List FinalPivotLeaf)
    (hf : finalizePivotLeaves? den (constructionPivotMode D M u pool).leaves=some leaves)
    (leaf : FinalPivotLeaf) (hm : leaf∈leaves) (values : ℕ → ℤ)
    (lo hi : NativePoint) (hlo : 0<lo.value)
    (hready : ∀ q : ℚ, lo.value<q → q<hi.value →
      (constructionPivotMode D M u pool).pool.Ready values [] (q:ℝ)) :
    GExpr.ChartCompile.Correct (closedPivotSyntax D M leaf.kind) [] lo.value hi.value
      ((leaf.run values lo hi).map (FrozenForm.emit den)) := by
  obtain ⟨raw,hraw,hfinal⟩ := finalizePivotLeaves?_mem _ _ leaves hf leaf hm
  have hv := (constructionPivotMode_valid D M u pool hp).2 raw hraw
  rw [ConstructionPivotLeaf.finalize?_eq] at hfinal
  cases hh : raw.recipe.finalize? den with
  | none => simp only [hh,Option.map_none,reduceCtorEq] at hfinal
  | some header =>
      have he : (⟨raw.guard,raw.kind,header⟩ : FinalPivotLeaf)=leaf := by
        simpa only [hh,Option.map_some,Option.some.injEq] using hfinal
      subst leaf
      simp only [FinalPivotLeaf.run,TypedPivotHeader.runChecked_eq]
      apply constructionPivotRecipe_correct D M raw.recipe.slots raw.kind _ hv.2.1 hv.2.2.1 hv.2.2.2
        den hden header _ values lo hi hlo hready
      rw [← hv.1]
      exact hh

#print axioms constructionPivotMode?_reference
#print axioms constructionPivotMode?_leaf_correct
#print axioms constructionPivotMode_finalize_exists_at
#print axioms constructionPivotMode_final_correct_at

end GExpr.PivotDispatch
end CatalanCore.Uniform.Content.Generic.UR
