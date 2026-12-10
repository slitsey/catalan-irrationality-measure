module

public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateScalarBounds
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateFoldImbalance
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedType
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateWF
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPrincipalAdmission
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherAlternatingAdmission
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherDegreeOneAdmission
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateFoldImbalance

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity

/- The reference expression contains only fixed shape/tag slots. Geometry walks,
   hulls, residual coordinate vectors and Family are absent from its evaluator. -/
private def closedLine (a b : ℚ) : GExpr := .affine ⟨a,.constant 1⟩ ⟨b,.constant 1⟩
private def closedZero : GExpr := closedLine 0 0
private def closedSub (a b : GExpr) : GExpr := .add a (.scale (-1) b)
private def closedAbs (a : GExpr) : GExpr := .max a (.scale (-1) a)
private def closedWidth (lo hi : GExpr) : GExpr := .max closedZero (closedSub hi lo)
private def closedAtom (a b : ℚ) (strict : Bool) : Guard :=
  .affine ⟨.physical,⟨a,.constant 1⟩,⟨b,.constant 1⟩,⟨0,.constant 1⟩⟩ strict
private def closedFloor (a b : ℚ) : IExpr := .floor ⟨.reciprocal,⟨a,.constant 1⟩,⟨b,.constant 1⟩,⟨0,.constant 1⟩⟩
private def closedBind (a : IExpr) (E : GExpr) : GExpr := .sum a a E
private def closedInt (a : ℤ) : IExpr := .coefficient (.constant a)
private def closedIndex (i : ℕ) : IExpr := .coefficient (.index i)
private def closedNegIndex (i : ℕ) : ICoeff := .mul (.constant (-1)) (.index i)
private def closedIndexX (i : ℕ) : GExpr := .affine ⟨0,.constant 1⟩ ⟨1,.index i⟩
private def closedCeilStripLo (c : ℚ) (i : ℕ) : GExpr :=
  .affine ⟨c,.constant 1⟩ ⟨1,closedNegIndex i⟩
private def closedCeilStripHi (c : ℚ) (i : ℕ) : GExpr :=
  .affine ⟨c,.constant 1⟩ ⟨1,.add (.constant 1) (closedNegIndex i)⟩
private def closedLower (g : ℚ) (a b : GExpr) : GExpr :=
  .max (closedLine g 0) (.max closedZero (.max a b))
private def closedUpper (a b : GExpr) : GExpr := .min (closedLine 0 1) (.min a b)

private def closedDebit (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℚ :=
  -((armHigherOrder D : ℚ)+1)*(1+armModeRankSuffix M)

private def closedQWidth (lo hi : ℚ) : ℚ := max 0 (hi-lo)
private def closedQStrip (g c d x : ℚ) (C D : ℤ) : ℚ × ℚ :=
  (max 0 (max g (max (c-C*x) (d-D*x))), min x (min (c-(C-1)*x) (d-(D-1)*x)))

private def closedQSolo (g c d x : ℚ) (kind : ArmHigherPivotKind)
    (K T : ℤ) (slot : ℕ) : ℤ × (ℚ × ℚ) :=
  if kind == .degreeOne then
    if slot=0 then (1,closedQStrip g c d x 1 2)
    else (2,closedQStrip g c d x 2 3)
  else
    let j := if slot=0 then K-1 else if slot=1 then T-1 else T
    (j, if j<K then closedQStrip g c d x (K-1) T
      else if j<T then closedQStrip g c d x K (T-1)
      else closedQStrip g c d x K (T+1))

private def closedQPresence (g c d x : ℚ) (K T j : ℤ) : ℚ :=
  let w (upper : ℚ) := closedQWidth (max g (j*x)) (min upper ((j+1)*x))
  if j<K then x-w c else if j<T then x-w d else w d

private def closedQTagGain (g gh s x m F F' seam : ℚ) (hasHalf : Bool)
    (kind : ArmHigherPivotKind) (K T : ℤ) (slot : ℕ) : ℚ :=
  let tag := closedQSolo g (1+g) (1+g+2*s) x kind K T slot
  let j := tag.1
  let lo := tag.2.1
  let hi := tag.2.2
  let U := closedQWidth lo hi
  let U0 := if hasHalf then closedQWidth lo (min hi seam) else U
  let U1 := if hasHalf then closedQWidth (max lo seam) hi else 0
  let N := closedQPresence g (1+g) (1+g+2*s) x K T j-U
  let f := if kind == .degreeOne && j==1 then F else 0
  let f' := if kind == .degreeOne && j==1 then F' else 0
  let b : ℚ := if hasHalf then 1 else 0
  max (U+f') (max (2*U+N-m+f-b*U0) (2*U+N-m+f-b*U1))

/-- The paper's fixed-tag rational charge, independently of its GExpr encoding. -/
def translatedClosedPivotValue (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) : ℚ :=
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let gh := armModeRankMove M (1/2)
  let c := 1+g
  let d := c+2*s
  let K : ℤ := Q.principalPeriods
  let T : ℤ := Q.principalPeriods+Q.alternatingPeriods
  let degree := Q.kind == .degreeOne
  let m := if degree then g+(abs (2*x-c)+abs (d-2*x))/2
    else g+(K*x-c+abs (d-T*x))/2
  let F := if degree then closedQWidth (max 0 (d-x)) x else 0
  let F' := if degree then closedQWidth (max 0 (max g (d-x))) (min x d) else 0
  let P := if degree then closedQWidth (max 0 (max g (max (c-x) (d-x))))
      (min x (min c d)) else 0
  let delta := abs (s-x*(⌊s/x+1/2⌋ : ℤ))
  let seam := x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋ : ℤ))
  let slots := if degree then [0,1] else [0,1,2]
  let gain := slots.foldl (fun a slot => max a
    (closedQTagGain g gh s x m F F' seam (D.shifts.contains (1/2)) Q.kind K T slot)) (delta+P)
  min 0 (gain+closedDebit D M)

/-- The mathematical peer input contains no template or compiler obligations. -/
def TranslatedClosedPivotIdentity (Family : TranslatedPivotFamily) : Prop :=
  ∀ (D : TranslatedArmDesign), D.Covers → ∀ M ∈ D.modes,
    ∀ (u : ℕ), u ∈ lownerArmUnits D.shifts →
    ∀ (x : ℚ), 0 < x → ∀ Q ∈ armHigherPivots D M u x,
    armHigherPivotAdmitted D M u x Q →
    (Family D M u x Q).foldl
      (fun a v => max a (-armHigherPivotCharge D M u x Q v.1 v.2))
      (-((armHigherOrder D : ℚ)+1)*(1+armModeRankSuffix M)) =
        translatedClosedPivotValue D M u x Q

/- Every tag body has environment [j,T,K,...]. The current solo strip's C,D
   are ICoeff literals, so no period is traversed or searched. -/
private def closedICLine (c : ℚ) (k : ICoeff) : GExpr := .affine ⟨c,.constant 1⟩ ⟨1,k⟩
private def closedICNeg (a : ICoeff) : ICoeff := .mul (.constant (-1)) a
private def closedICSubOne (a : ICoeff) : ICoeff := .add a (.constant (-1))
private def closedICAddOne (a : ICoeff) : ICoeff := .add a (.constant 1)

private def closedSoloSyntax (g c d : ℚ) (C D : ICoeff) : GExpr × GExpr :=
  (closedLower g (closedICLine c (closedICNeg C)) (closedICLine d (closedICNeg D)),
   closedUpper (closedICLine c (closedICNeg (closedICSubOne C)))
     (closedICLine d (closedICNeg (closedICSubOne D))))

private def closedPresenceSyntax (g c d : ℚ) : GExpr :=
  let w (upper : ℚ) := closedWidth
    (.max (closedLine g 0) (closedIndexX 0))
    (.min (closedLine upper 0) (closedICLine 0 (closedICAddOne (.index 0))))
  .choose (.integer (closedIndex 0) (closedIndex 2) true)
    (closedSub (closedLine 0 1) (w c))
    (.choose (.integer (closedIndex 0) (closedIndex 1) true)
      (closedSub (closedLine 0 1) (w d)) (w d))

private def closedTagEnds (g c d : ℚ) (degree : Bool) (slot : ℕ) : GExpr×GExpr :=
  if degree then closedSoloSyntax g c d
      (.constant (if slot=0 then 1 else 2)) (.constant (if slot=0 then 2 else 3))
  else
    let A := closedSoloSyntax g c d (closedICSubOne (.index 2)) (.index 1)
    let B := closedSoloSyntax g c d (.index 2) (closedICSubOne (.index 1))
    let C := closedSoloSyntax g c d (.index 2) (closedICAddOne (.index 1))
    let select (a b c : GExpr) := .choose (.integer (closedIndex 0) (closedIndex 2) true) a
      (.choose (.integer (closedIndex 0) (closedIndex 1) true) b c)
    (select A.1 B.1 C.1, select A.2 B.2 C.2)

/- The paper's gain, max(U+F', 2U+N-m+F-U₀, 2U+N-m+F-U₁) with N = P-U, written
   without repeated copies of the strip width: U₀+U₁ = U for every seam, so the
   two seam terms are P-m+F+U₁ and P-m+F+U₀. (GExpr has no sharing; each copy
   would be recompiled on every floor band.) -/
private def closedGainSyntax (hasHalf : Bool) (U P m F F' U0 U1 : GExpr) : GExpr :=
  .max (.add (.add U0 U1) F') (.add (.add (closedSub P m) F) (if hasHalf then .max U0 U1 else U))


private def closedMassSyntax (g c d : ℚ) (degree : Bool) : GExpr :=
  if degree then .add (closedLine g 0) (.scale (1/2)
      (.add (closedAbs (closedLine (-c) 2)) (closedAbs (closedLine d (-2)))))
  else .add (closedLine g 0) (.scale (1/2)
      (.add (closedICLine (-c) (.index 2)) (closedAbs (closedICLine d (closedNegIndex 1)))))
private def closedTagSyntaxCore (s g gh : ℚ) (hasHalf : Bool)
    (kind : ArmHigherPivotKind) (slot : ℕ) : GExpr :=
  let c := 1+g
  let d := c+2*s
  let degree := kind == .degreeOne
  let ends := closedTagEnds g c d degree slot
  let U := closedWidth ends.1 ends.2
  let seam : GExpr := .residue ⟨⟨1/2,.constant 1⟩,⟨g-gh,.constant 1⟩,⟨0,.constant 1⟩⟩
  let U0 := if hasHalf then closedWidth ends.1 (.min ends.2 seam) else U
  let U1 := if hasHalf then closedWidth (.max ends.1 seam) ends.2 else closedZero
  let m := closedMassSyntax g c d degree
  let F := if degree && slot=0 then closedWidth (.max closedZero (closedLine d (-1)))
      (closedLine 0 1) else closedZero
  let F' := if degree && slot=0 then closedWidth
      (.max closedZero (.max (closedLine g 0) (closedLine d (-1))))
      (.min (closedLine 0 1) (closedLine d 0)) else closedZero
  closedGainSyntax hasHalf U (closedPresenceSyntax g c d) m F F' U0 U1

private def closedTagSyntax (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (kind : ArmHigherPivotKind) (slot : ℕ) : GExpr :=
  closedTagSyntaxCore (armModeRankSuffix M) (armModeRankMove M 1) (armModeRankMove M (1/2))
    (D.shifts.contains (1/2)) kind slot
private def closedTagIndex (degree : Bool) (slot : ℕ) : IExpr :=
  if degree then closedInt (if slot=0 then 1 else 2)
  else if slot=0 then .add (closedIndex 1) (closedInt (-1))
  else if slot=1 then .add (closedIndex 0) (closedInt (-1)) else closedIndex 0
private def closedDeltaSyntax (s : ℚ) : GExpr :=
  closedAbs (closedSub (.residue ⟨⟨1/2,.constant 1⟩,⟨s,.constant 1⟩,⟨0,.constant 1⟩⟩)
    (closedLine 0 (1/2)))

private def closedSharedGainSyntax (g c d : ℚ) (degree : Bool) : GExpr :=
  if degree then closedWidth (closedLower g (closedLine c (-1)) (closedLine d (-1)))
    (closedUpper (closedLine c 0) (closedLine d 0)) else closedZero
private def closedPivotBodySyntaxCore (s g gh L : ℚ) (hasHalf : Bool)
    (kind : ArmHigherPivotKind) (k t : IExpr) : GExpr :=
  let c := 1+g
  let d := c+2*s
  let degree := kind==.degreeOne
  let delta := closedDeltaSyntax s
  let P := closedSharedGainSyntax g c d degree
  let slots := if degree then [0,1] else [0,1,2]
  let tag := closedTagIndex degree
  let gains : GExpr := slots.foldl (fun E slot => .max E (closedBind (tag slot)
    (closedTagSyntaxCore s g gh hasHalf kind slot))) (.add delta P)
  closedBind k (closedBind t (.min closedZero (.add gains (closedLine L 0))))


private def closedPivotK (M : TranslatedArmMode) (kind : ArmHigherPivotKind) : IExpr :=
  if kind==.degreeOne then closedInt 2
  else .add (closedFloor 0 (1+armModeRankMove M 1)) (closedInt 1)

private def closedPivotT (M : TranslatedArmMode) (kind : ArmHigherPivotKind) : IExpr :=
  if kind==.degreeOne then closedInt 2
  else if kind==.alternating then .add (closedIndex 0) (closedInt 2)
  else if kind==.folded then
    let f := closedFloor 0 (2*armModeRankSuffix M)
    .add (closedIndex 0) (.add f (.neg (.mod f 2)))
  else closedIndex 0
private def closedPivotSyntax (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (kind : ArmHigherPivotKind) : GExpr :=
  closedPivotBodySyntaxCore (armModeRankSuffix M) (armModeRankMove M 1)
    (armModeRankMove M (1/2)) (closedDebit D M) (D.shifts.contains (1/2)) kind
    (closedPivotK M kind) (closedPivotT M kind)
private def closedLengthAfter (s : ℚ) (y : GExpr) : GExpr :=
  .add (.max closedZero (closedSub (closedLine 1 0) (.max closedZero y)))
    (.max closedZero (closedSub (closedLine (1+2*s) 0) (.max closedZero y)))

private def closedPolar (D : TranslatedArmDesign) (M : TranslatedArmMode) : GExpr :=
  let unit := closedLengthAfter (armModeRankSuffix M) (closedLine (-armModeRankMove M 1) 1)
  let half := closedLengthAfter (armModeRankSuffix M) (closedLine (-armModeRankMove M (1/2)) (1/2))
  let middle := if D.shifts.contains (1/2) then .max closedZero (closedSub half unit) else closedZero
  .scale (-1) (.add (.scale ((armHigherOrder D : ℚ)+1) unit) middle)

private def closedStructured (D : TranslatedArmDesign) : Bool := by
  letI : Decidable (armHigherStructuredSupport D) := by unfold armHigherStructuredSupport; infer_instance
  exact decide (armHigherStructuredSupport D)

private def closedModeGuard (D : TranslatedArmDesign) (M : TranslatedArmMode) : Bool :=
  decide (M.Covers D.shifts)

private def closedEntryPresent (D : TranslatedArmDesign) (M : TranslatedArmMode) : Bool :=
  (armHigherOrder D == 2 || armHigherOrder D == 3) && closedModeGuard D M

private def closedWindow (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) : Guard :=
  .and (closedAtom 0 1 true) (closedAtom (armHigherSupportEnd D M u) (-1) false)

private def closedScalar (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) : GExpr :=
  let v := (u : ZMod (armConductor D)).val
  let L := closedLine (closedDebit D M) 0
  let w := closedWindow D M v
  let polar := closedStructured D && closedModeGuard D M
  let leaves : List GExpr :=
    (if closedEntryPresent D M then
      [.choose (.and w (closedAtom (armHigherCountedLow D M) (-1) true)) L L] else []) ++
    (if polar then [.choose w (closedPolar D M) L,
      .choose (.and w (closedAtom (-(armModeRankSuffix M)/64) 1 true))
        (translatedImbalanceExpr D M) L] else []) ++
    (if polar && armHigherOrder D == 2 &&
        decide ((1/2 : ℚ) ∉ D.shifts ∨ armModeRankMove M (1/2)=armModeRankMove M 1) then
      [.choose (.and w (.and (closedAtom (-(armModeRankSuffix M)/9) 1 true)
        (closedAtom (2*armModeRankSuffix M) (-1) true))) (translatedFoldExpr D M) L] else [])
  leaves.foldl GExpr.max (translatedCountedTemplate D M u)

private def closedPivotLeaves (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) : List GExpr :=
  if closedStructured D && closedModeGuard D M then
    let s := armModeRankSuffix M
    let g := armModeRankMove M 1
    let L := closedLine (closedDebit D M) 0
    let w := closedWindow D M u
    let regular : Guard := .and w (closedAtom (-max (armHigherCountedLow D M) (max (2*s) (1/12))) 1 true)
    let principal : GExpr := .choose regular (closedPivotSyntax D M .principal) L
    let orderTwo : List GExpr := if armHigherOrder D == 2 then
      [.choose regular (closedPivotSyntax D M .degreeOne) L,
       .choose (.and regular (.integer (closedFloor 0 (g+1)) (closedFloor 0 (g+1+2*s)) true))
         (closedPivotSyntax D M .alternating) L] else []
    let folded : List GExpr := if armHigherOrder D == 2 && D.shifts.contains (1/2) &&
        decide (armModeRankMove M (1/2) ≠ g) then
      [.choose (.and w (.and (closedAtom (-s/9) 1 true) (closedAtom (2*s) (-1) true)))
        (closedPivotSyntax D M .folded) L] else []
    principal :: (orderTwo ++ folded)
  else []

/- The unit-assignment charge (UNIT-ASSIGNMENT-DESIGN 1.2, 1.5): closed widths only, one
   period body per representative floor, δ folded; the body binds its period at index 0. -/
private def closedUnitOverlap (a b : ℚ) (t : ICoeff) : GExpr :=
  closedWidth (.max closedZero (closedICLine a (closedICNeg t)))
    (.min (closedLine 0 1) (closedICLine b (closedICNeg t)))
private def closedUnitReach (c d g : ℚ) (t : ICoeff) : GExpr :=
  closedWidth (.max closedZero (closedICLine c (closedICNeg t)))
    (.min (closedLine 0 1) (.min (closedICLine d (closedICNeg t))
      (closedICLine g (closedICAddOne (closedICNeg t)))))
private def closedUnitW (lo c lslope g : ℚ) : GExpr :=
  closedWidth (.max (closedLine g 0) (closedLine lo lslope))
    (.min (closedLine 0 1) (closedLine c 0))
private def closedUnitPeriodSyntax (H s g : ℚ) : GExpr :=
  let c := g+1
  let d := g+1+2*s
  let S := 1+s
  let t : ICoeff := .index 0
  let W0 := closedUnitW d c (-1) g
  let W1 := closedUnitW c c (-1) g
  let O0 := closedWidth (closedLine g 0) (.min (closedLine 0 1) (closedLine c 0))
  let R := closedUnitReach c d g t
  let P := closedUnitOverlap g d t
  .choose (.integer (closedIndex 0) (closedInt 0) false)
    (.add (closedSub (closedSub (closedSub (closedLine ((H+1)*S) 0) R) W1) W0)
      (.scale (H-1) (.min closedZero (closedSub (closedSub (closedLine S 0) P) O0))))
    (.add (closedSub (closedLine ((H+1)*S) 0) R)
      (.scale (H-1) (.min closedZero (closedSub (closedLine S 0) P))))
/-- The negated unit charge: -min(L0, period ⌊g/x⌋, period ⌊c/x⌋, period ⌊d/x⌋). -/
private def closedUnitSyntax (H s g : ℚ) : GExpr :=
  let c := g+1
  let d := g+1+2*s
  .scale (-1) (.min (.min (.min
      (closedSub (closedLine (H*(1+s)+1) 0) (closedUnitW d c (-1) g))
      (closedBind (closedFloor 0 g) (closedUnitPeriodSyntax H s g)))
      (closedBind (closedFloor 0 c) (closedUnitPeriodSyntax H s g)))
      (closedBind (closedFloor 0 d) (closedUnitPeriodSyntax H s g)))
private def closedUnitPresent (D : TranslatedArmDesign) (M : TranslatedArmMode) : Bool :=
  closedStructured D && armHigherUnitOnly D && closedModeGuard D M
private def closedUnitLeaves (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    List GExpr :=
  if closedUnitPresent D M then
    [.choose (.and (closedWindow D M u) (closedAtom (-armHigherUnitCutoff D M) 1 true))
      (closedUnitSyntax (armHigherOrder D) (armModeRankSuffix M) (armModeRankMove M 1))
      (closedLine (closedDebit D M) 0)]
  else []

/-- One counted base; every inactive non-counted leaf uses the proved debit.  The unit
leaf sits in the scalar base, below the pivot leaves, so the pivot peel is undisturbed. -/
def translatedClosedModeTemplate (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : GExpr :=
  let E := (closedPivotLeaves D M u).foldl GExpr.max
    ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u))
  if closedEntryPresent D M then
    .choose (closedAtom (armModeRankSuffix M/128) (-1) true) (closedLine (closedDebit D M) 0) E
  else E

/-- Closed reciprocal threshold, read solely from the descriptor modes. -/
def translatedClosedStart (D : TranslatedArmDesign) : ℕ :=
  1+D.modes.foldl (fun n M => max n
    (if 0<armModeRankSuffix M then ⌈128/armModeRankSuffix M⌉₊ else 1)) 0

private def closedModeWithOffset (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) : GExpr :=
  .add (translatedClosedModeTemplate D M u) (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩ ⟨-(armHigherDebit D M : ℚ),.constant 1⟩)

private def closedDecoded (D : TranslatedArmDesign) (u : ℕ) : GExpr :=
  match D.modes.map (fun M => closedModeWithOffset D M u) with
  | [] => closedZero
  | E::Es => Es.foldl GExpr.min E

/-- The zero period marker retains the decoded expression exactly once. -/
def translatedClosedTemplate (P : PointForm) (u : ℕ) : GExpr :=
  match translatedDesignOfPoint? P with
  | none => closedZero
  | some D => .add (closedDecoded D u)
      (.choose (translatedPeriodGuard (translatedClosedStart D)) closedZero closedZero)

private theorem closedPresent_admitted (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q ∈ armHigherPivots D M u x) :
    armHigherPivotAdmitted D M u x Q := by
  classical
  unfold armHigherPivots at hQ
  split at hQ
  · rename_i hSetup
    have hSupport := hSetup.1
    have hx := hSetup.2.2.1
    have hmid : ∀ I ∈ armHigherResidueCells D M u x,
        0 ≤ armHigherCellMid I ∧ armHigherCellMid I < x := by
      intro I hI
      obtain ⟨hl,hw,hu⟩ := armHigherResidueCells_bounds D M u hx hI
      unfold armHigherCellMid
      constructor <;> linarith
    dsimp only at hQ
    rcases List.mem_append.mp hQ with hr | hf
    · split at hr
      · rcases List.mem_append.mp hr with hp | hr
        · simp only [List.mem_singleton] at hp
          subst Q
          exact cl02PrincipalAdmission D M u x _
        · split at hr
          · rename_i hH
            rcases List.mem_append.mp hr with hd | ha
            · simp only [List.mem_singleton] at hd
              subst Q
              exact armHigherDegreeOne_admitted D M u x hSupport hH
            · split at ha
              · simp only [List.mem_singleton] at ha
                subst Q
                exact armHigherAlternatingPivot_admitted D M u x _ _ hSupport hH hx
              · simp at ha
          · simp at hr
      · simp at hr
    · split at hf
      · rename_i hfGuard
        simp only [List.mem_singleton] at hf
        subst Q
        exact armHigherFoldPivot_admitted D M u x _ _ hSupport hfGuard.1 hx hmid
      · simp at hf
  · simp at hQ

private theorem closedAffine_interp (a : Affine) (h : ∀ env, a.offset.eval env=0)
    (env : List ℤ) (n p : ℕ) :
    a.disc env n p = a.cont env ((p : ℝ)/n) := by
  cases hc : a.coord <;> simp [Affine.disc,Affine.cont,h,hc,inv_div]

private theorem closedIExpr_interp (a : IExpr) (h : TranslatedIExprExactSites a)
    (env : List ℤ) (n p : ℕ) :
    a.disc env n p = a.cont env ((p : ℝ)/n) := by
  induction a with
  | coefficient c => rfl
  | floor a => simp only [IExpr.disc,IExpr.cont,closedAffine_interp a h]
  | add a b iha ihb => simp only [IExpr.disc,IExpr.cont,iha h.1,ihb h.2]
  | neg a ih => simp only [IExpr.disc,IExpr.cont,ih h]
  | mul a b iha ihb => simp only [IExpr.disc,IExpr.cont,iha h.1,ihb h.2]
  | mod a m ih => simp only [IExpr.disc,IExpr.cont,ih h]

private theorem closedGuard_interp (g : Guard) (h : TranslatedGuardExactSites g)
    (env : List ℤ) (n p : ℕ) :
    g.disc env n p ↔ g.cont env ((p : ℝ)/n) := by
  induction g with
  | affine a strict => simp only [Guard.disc,Guard.cont,closedAffine_interp a h]
  | integer a b strict => simp only [Guard.disc,Guard.cont,closedIExpr_interp a h.1,
      closedIExpr_interp b h.2]
  | and a b iha ihb => exact and_congr (iha h.1) (ihb h.2)
  | or a b iha ihb => exact or_congr (iha h.1) (ihb h.2)
  | not a ih => exact not_congr (ih h)

private theorem closedLine_cont (a b : ℚ) (env : List ℤ) (x : ℝ) :
    (closedLine a b).contAt env x = (a : ℝ)+(b : ℝ)*x := by
  simp [closedLine,GExpr.contAt,Coeff.eval,ICoeff.eval]

private theorem closedBind_cont (f : IExpr) (E : GExpr) (env : List ℤ) (x : ℝ) :
    (closedBind f E).contAt env x = E.contAt (f.cont env x::env) x := by
  have he (k : ℤ) : GExpr.indices k k=[k] := by
    simp [GExpr.indices,show k+1-k=1 by omega]
  simp [closedBind,GExpr.contAt,he]

private def ClosedScaleSites : GExpr → Prop
  | .affine _ _ o => ∀ env, o.eval env=0
  | .integer a => TranslatedIExprExactSites a
  | .add a b | .min a b | .max a b => ClosedScaleSites a ∧ ClosedScaleSites b
  | .scale _ a | .indexScale _ a | .labels _ a => ClosedScaleSites a
  | .choose g a b => TranslatedGuardExactSites g ∧ ClosedScaleSites a ∧ ClosedScaleSites b
  | .sum lo hi body => TranslatedIExprExactSites lo ∧ TranslatedIExprExactSites hi ∧ ClosedScaleSites body
  | .residue a => ∀ env, a.offset.eval env=0

private theorem closedScaleSites_exact {E : GExpr} (h : ClosedScaleSites E) :
    TranslatedGExprExactSites E := by
  induction E with
  | affine _ _ _ => trivial
  | integer _ => exact h
  | add a b iha ihb | min a b iha ihb | max a b iha ihb => exact ⟨iha h.1,ihb h.2⟩
  | scale c a ih | indexScale c a ih | labels c a ih => exact ih h
  | choose g a b iha ihb => exact ⟨h.1,iha h.2.1,ihb h.2.2⟩
  | sum lo hi body ih => exact ⟨h.1,h.2.1,ih h.2.2⟩
  | residue _ => exact h

private theorem closedListSum_mul {α : Type*} (xs : List α) (f : α → ℝ) (a : ℝ) :
    (xs.map (fun i => a*f i)).sum = a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem closedExpr_scaled (E : GExpr) (h : ClosedScaleSites E)
    (env : List ℤ) (n p : ℕ) (hn : 0<n) :
    E.discAt env n p = (n:ℝ)*E.contAt env ((p:ℝ)/n) := by
  classical
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  induction E generalizing env with
  | affine a b o =>
    simp only [GExpr.discAt,GExpr.contAt,h env,Rat.cast_zero,add_zero]
    field_simp
  | integer a => simp only [GExpr.discAt,GExpr.contAt,closedIExpr_interp a h]
  | add a b iha ihb => simp only [GExpr.discAt,GExpr.contAt,iha h.1,ihb h.2,mul_add]
  | scale c a ih => simp only [GExpr.discAt,GExpr.contAt,ih h]; ring
  | indexScale c a ih => simp only [GExpr.discAt,GExpr.contAt,ih h]; ring
  | min a b iha ihb =>
    simp only [GExpr.discAt,GExpr.contAt,iha h.1,ihb h.2]
    exact (mul_min_of_nonneg _ _ (Nat.cast_nonneg n)).symm
  | max a b iha ihb =>
    simp only [GExpr.discAt,GExpr.contAt,iha h.1,ihb h.2]
    exact (mul_max_of_nonneg _ _ (Nat.cast_nonneg n)).symm
  | choose g a b iha ihb =>
    simp only [GExpr.discAt,GExpr.contAt,closedGuard_interp g h.1,iha h.2.1,ihb h.2.2,mul_ite]
  | sum lo hi body ih =>
    simp only [GExpr.discAt,GExpr.contAt,closedIExpr_interp lo h.1,closedIExpr_interp hi h.2.1]
    simp_rw [ih h.2.2]
    exact closedListSum_mul _ _ _
  | labels order body ih =>
    simp only [GExpr.discAt,GExpr.contAt]
    simp_rw [ih h]
    exact closedListSum_mul _ _ _
  | residue a =>
    have he : a.disc env n p = a.cont env ((p:ℝ)/n) :=
      closedAffine_interp a.toAffine h env n p
    simp only [GExpr.discAt,GExpr.contAt,he]
    field_simp

private theorem closedCounted_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    ClosedScaleSites (translatedCountedTemplate D M u) := by
  have hInterval (t : GuardedAffineInterval) : ClosedScaleSites (affineGInterval t) := by
    repeat' first | constructor | intro env | (simp [Coeff.eval,ICoeff.eval])
  unfold translatedCountedTemplate armGSum
  generalize (armModeClassTerms D M (u : ZMod (armConductor D)).val) = ts
  induction ts with
  | nil => intro env; simp [Coeff.eval,ICoeff.eval]
  | cons t ts ih => exact ⟨hInterval t,ih⟩

private theorem closedImbalance_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    ClosedScaleSites (translatedImbalanceExpr D M) := by
  unfold translatedImbalanceExpr
  repeat' first | constructor | intro env | split | (simp [Coeff.eval,ICoeff.eval])

private theorem closedFold_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    ClosedScaleSites (translatedFoldExpr D M) := by
  unfold translatedFoldExpr
  repeat' first | constructor | intro env | split | (simp [Coeff.eval,ICoeff.eval])

private theorem closedPolar_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    ClosedScaleSites (closedPolar D M) := by
  unfold closedPolar
  repeat' first | constructor | intro env | split | (simp [Coeff.eval,ICoeff.eval])

private theorem closedPivot_sites (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (kind : ArmHigherPivotKind) : ClosedScaleSites (closedPivotSyntax D M kind) := by
  cases kind <;> dsimp only [closedPivotSyntax]
  all_goals repeat' first | constructor | intro env | split | (simp [Coeff.eval,ICoeff.eval])

private theorem closedMaxFold_sites (xs : List GExpr) (A : GExpr) (hA : ClosedScaleSites A)
    (hxs : ∀ E∈xs, ClosedScaleSites E) : ClosedScaleSites (xs.foldl GExpr.max A) := by
  induction xs generalizing A with
  | nil => exact hA
  | cons E xs ih =>
    exact ih (.max A E) ⟨hA,hxs E List.mem_cons_self⟩
      (fun F hF => hxs F (List.mem_cons_of_mem _ hF))

private theorem closedScalar_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    ClosedScaleSites (closedScalar D M u) := by
  unfold closedScalar
  apply closedMaxFold_sites _ _ (closedCounted_sites D M u)
  intro E hE
  split_ifs at hE
  all_goals simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hE
  all_goals repeat' (rcases hE with hE | hE)
  all_goals try subst E
  all_goals refine ⟨?_,?_,?_⟩
  all_goals first
    | exact closedPolar_sites D M
    | exact closedImbalance_sites D M
    | exact closedFold_sites D M
    | (repeat' first | constructor | intro env | (simp [Coeff.eval,ICoeff.eval]))

private theorem closedAtom_cont (a b : ℚ) (strict : Bool) (env : List ℤ) (x : ℝ) :
    (closedAtom a b strict).cont env x ↔
      if strict then 0<(a:ℝ)+(b:ℝ)*x else 0≤(a:ℝ)+(b:ℝ)*x := by
  simp [closedAtom,Guard.cont,Affine.cont,Coeff.eval,ICoeff.eval]

private theorem closedWindow_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (closedWindow D M u).cont env x ↔ 0<x ∧ x≤(armHigherSupportEnd D M u:ℝ) := by
  simp only [closedWindow,Guard.cont,closedAtom_cont,Bool.false_eq_true,ite_true,ite_false,
    Rat.cast_zero,Rat.cast_one,Rat.cast_neg,zero_add,one_mul,neg_mul]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩

private theorem closedPolar_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (env : List ℤ) (x : ℝ) :
    (closedPolar D M).contAt env x=armHigherPolar D M u x := by
  unfold closedPolar armHigherPolar
  split <;> simp [closedLengthAfter,closedZero,closedSub,closedLine,GExpr.contAt,Coeff.eval,ICoeff.eval]
    <;> ring_nf <;> simp

private theorem closedMaxFold_cont (xs : List GExpr) (A : GExpr) (env : List ℤ) (x : ℝ) :
    (xs.foldl GExpr.max A).contAt env x =
      xs.foldl (fun a E => max a (E.contAt env x)) (A.contAt env x) := by
  induction xs generalizing A with
  | nil => rfl
  | cons E xs ih => simpa only [List.foldl_cons,GExpr.contAt] using ih (.max A E)

private theorem closedPivotLeaves_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (E : GExpr) (hE : E∈closedPivotLeaves D M u) : ClosedScaleSites E := by
  unfold closedPivotLeaves at hE
  dsimp only at hE
  split_ifs at hE
  all_goals simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hE
  all_goals repeat' (rcases hE with hE | hE)
  all_goals try subst E
  all_goals repeat' first
    | exact closedPivot_sites D M _
    | constructor
    | intro env
    | (simp [Coeff.eval,ICoeff.eval])

private theorem closedUnit_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (E : GExpr) (hE : E∈closedUnitLeaves D M u) : ClosedScaleSites E := by
  unfold closedUnitLeaves at hE
  split_ifs at hE
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hE
  all_goals try subst E
  all_goals repeat' first
    | constructor
    | intro env
    | (simp [Coeff.eval,ICoeff.eval])

private theorem closedMode_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    ClosedScaleSites (translatedClosedModeTemplate D M u) := by
  have hRaw := closedMaxFold_sites (closedPivotLeaves D M u)
    ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u))
    (closedMaxFold_sites (closedUnitLeaves D M u) (closedScalar D M u)
      (closedScalar_sites D M u) (closedUnit_sites D M u))
    (closedPivotLeaves_sites D M u)
  unfold translatedClosedModeTemplate
  split
  · exact ⟨by intro env; simp [closedAtom,Coeff.eval,ICoeff.eval],
      (by intro env; simp [closedLine,Coeff.eval,ICoeff.eval]),hRaw⟩
  · exact hRaw

private theorem closedCounted_core (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (X : ℚ) (hX : 0<X) : GExprCore (translatedCountedTemplate D M u) X := by
  apply GExprCore.sum X hX
  intro E hE
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hE
  exact affineGInterval_core X hX t

private theorem closedStructured_iff (D : TranslatedArmDesign) :
    closedStructured D=true ↔ armHigherStructuredSupport D := by
  letI : Decidable (armHigherStructuredSupport D) := by
    unfold armHigherStructuredSupport
    infer_instance
  change decide (armHigherStructuredSupport D)=true ↔ armHigherStructuredSupport D
  simp only [decide_eq_true_eq]

private theorem closedMode_core (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) (X : ℚ) (hX : 0<X) :
    GExprCore (translatedClosedModeTemplate D M u) X := by
  classical
  have hm := hD.2.2.2.2.2 M hM
  by_cases hEntry : closedEntryPresent D M=true
  · have hs : 0<armModeRankSuffix M := armModeRankSuffix_pos M hm
    let b : ℚ := armModeRankSuffix M/128
    have hb : 0<b := div_pos hs (by norm_num)
    let raw := (closedPivotLeaves D M u).foldl GExpr.max
      ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u))
    have hTie := translatedGExpr_ties_of_exactSites _ (closedScaleSites_exact (closedMode_sites D M u)) X []
    refine ⟨hTie,?_,?_⟩
    · intro t ht
      obtain ⟨N,hN⟩ := translatedGExpr_compact (translatedClosedModeTemplate D M u) [] t (X:ℝ) ht
      exact ⟨N,fun K hK x htx hxX => translatedGExpr_floorBound_mono _ hK [] x (hN x htx hxX)⟩
    · obtain ⟨C,hC,hRaw⟩ := translatedGExpr_cont_compact raw [] (b:ℝ) (X:ℝ) (Rat.cast_pos.mpr hb)
      refine ⟨max |(closedDebit D M:ℝ)| C,(abs_nonneg _).trans (le_max_left _ _),?_⟩
      intro x hx hxX
      unfold translatedClosedModeTemplate GExpr.cont
      rw [if_pos hEntry]
      change |if (closedAtom b (-1) true).cont [] x then
        (closedLine (closedDebit D M) 0).contAt [] x else raw.contAt [] x|≤_
      by_cases hg : (closedAtom b (-1) true).cont [] x
      · rw [if_pos hg,closedLine_cont]
        simpa using le_max_left |(closedDebit D M:ℝ)| C
      · rw [if_neg hg]
        have hbx : (b:ℝ)≤x := by
          have h := hg
          rw [closedAtom_cont] at h
          simp only [if_true,Rat.cast_neg,Rat.cast_one,neg_mul,one_mul] at h
          linarith
        exact (hRaw x hbx hxX).trans (le_max_right _ _)
  · have hOrd : ¬(armHigherOrder D=2 ∨ armHigherOrder D=3) := by
      intro h
      rcases h with h | h <;> simp [closedEntryPresent,closedModeGuard,hm,h] at hEntry
    have hStruct : closedStructured D=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hOrd ((closedStructured_iff D).mp h).1
    simpa [translatedClosedModeTemplate,closedPivotLeaves,closedUnitLeaves,closedUnitPresent,
      closedScalar,hEntry,hStruct] using closedCounted_core D M u X hX

private theorem closedLower_cont (a : ℚ) (env : List ℤ) (x : ℝ) :
    (closedAtom (-a) 1 true).cont env x ↔ (a:ℝ)<x := by
  simp only [closedAtom_cont,ite_true,Rat.cast_neg,Rat.cast_one,one_mul]
  constructor <;> intro h <;> linarith

private theorem closedUpper_cont (a : ℚ) (strict : Bool) (env : List ℤ) (x : ℝ) :
    (closedAtom a (-1) strict).cont env x ↔ if strict then x<(a:ℝ) else x≤(a:ℝ) := by
  cases strict <;>
    simp only [closedAtom_cont,Bool.false_eq_true,ite_false,ite_true,
      Rat.cast_neg,Rat.cast_one,neg_mul,one_mul] <;>
    constructor <;> intro h <;> linarith

private theorem closedTwoFillers (b L a c : ℝ) (hL : L≤b) (P Q : Prop) [Decidable P] [Decidable Q] :
    max (max b (if P then a else L)) (if Q then c else L) =
      max b (max (if P then a else b) (if Q then c else b)) := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;>
    simp only [hp,hq,ite_true,ite_false] <;> grind [max_def]

private theorem closedThreeFillers (b L a c d : ℝ) (hL : L≤b) (P Q R : Prop)
    [Decidable P] [Decidable Q] [Decidable R] :
    max (max (max b (if P then a else L)) (if Q then c else L)) (if R then d else L) =
      max b (max (if P then a else b) (max (if Q then c else b) (if R then d else b))) := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;>
    simp only [hp,hq,hr,ite_true,ite_false] <;> grind [max_def]

private theorem closedEntry_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℝ) : armHigherEntry D M u x=(closedDebit D M:ℝ) := by
  simp [armHigherEntry,closedDebit]

private theorem closedScalar_cont (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (x : ℝ) (hx : 0<x) :
    (closedScalar D M u).cont x=armHigherDensity D M (u:ZMod (armConductor D)) x := by
  classical
  let v := (u:ZMod (armConductor D)).val
  let b := armModeDensity D M (u:ZMod (armConductor D)) x
  let L := (closedDebit D M:ℝ)
  have hm := hD.2.2.2.2.2 M hM
  have hMode : closedModeGuard D M=true := by simp [closedModeGuard,hm]
  have hBase : (translatedCountedTemplate D M u).contAt [] x=b := translatedCountedTemplate_cont D M u x
  have hL : L≤b := by
    have h := translatedCountedTemplate_floor D hD M hM u hu x hx
    rw [translatedCountedTemplate_cont] at h
    simpa only [L,b,closedDebit,Rat.cast_neg,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,
      Rat.cast_one,neg_mul] using h
  have hEntryLe : (if armHigherEntryGuard D M v x then armHigherEntry D M v x else b)≤b := by
    split
    · simpa only [closedEntry_cont,L] using hL
    · exact le_rfl
  by_cases hSupport : armHigherStructuredSupport D
  · have hStruct : closedStructured D=true := (closedStructured_iff D).mpr hSupport
    have hEntry : closedEntryPresent D M=true := by
      rcases hSupport.1 with h | h <;> simp [closedEntryPresent,h,hMode]
    have hW : (closedWindow D M v).cont [] x ↔ armHigherPolarGuard D M v x := by
      rw [closedWindow_cont]
      simp [armHigherPolarGuard,armHigherModeGuard,hSupport,hm]
    have hI : (Guard.and (closedWindow D M v)
        (closedAtom (-(armModeRankSuffix M)/64) 1 true)).cont [] x ↔ armHigherImbalanceGuard D M v x := by
      simp only [Guard.cont,neg_div,closedLower_cont,hW,armHigherImbalanceGuard,Rat.cast_div,Rat.cast_ofNat]
    by_cases hF : armHigherOrder D=2 ∧
        ((1/2:ℚ)∉D.shifts ∨ armModeRankMove M (1/2)=armModeRankMove M 1)
    · have hFG : (Guard.and (closedWindow D M v) (Guard.and
          (closedAtom (-(armModeRankSuffix M)/9) 1 true)
          (closedAtom (2*armModeRankSuffix M) (-1) true))).cont [] x ↔ armHigherFoldGuard D M v x := by
        simp only [Guard.cont,neg_div,closedLower_cont,closedUpper_cont,ite_true,hW,
          armHigherFoldGuard,hF.1,hF.2,true_and,and_true,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
      simp only [one_div] at hF
      try simp only [v,ZMod.val_natCast] at hFG
      simp only [v,ZMod.val_natCast] at hW hI
      have hLeft : (closedScalar D M u).cont x =
          max (max (max b (if armHigherPolarGuard D M v x then armHigherPolar D M v x else L))
            (if armHigherImbalanceGuard D M v x then armHigherImbalance D M v x else L))
            (if armHigherFoldGuard D M v x then armHigherFold D M v x else L) := by
        simp [closedScalar,GExpr.cont,closedMaxFold_cont,hEntry,hStruct,hMode,hF.1,hF.2,
          GExpr.contAt,closedLine_cont,hBase,(closedPolar_cont D M v [] x),(translatedImbalanceExpr_cont D M v [] x),
          (translatedFoldExpr_cont D M v [] x),hW,hI,hFG,hF.2,v,max_eq_left hL,L,show (closedDebit D M:ℝ)≤b from hL]
      rw [hLeft,closedThreeFillers _ _ _ _ _ hL]
      unfold armHigherDensity
      dsimp only
      conv_rhs => rw [← max_assoc,max_eq_left hEntryLe]
      try simp [b,v,ZMod.val_natCast,max_assoc,max_left_comm,max_comm]
    · have hNoF : ¬armHigherFoldGuard D M v x := by
        intro h
        exact hF ⟨h.2.1,h.2.2.2.2⟩
      simp only [one_div] at hF
      try simp only [v,ZMod.val_natCast] at hFG
      simp only [v,ZMod.val_natCast] at hW hI
      have hLeft : (closedScalar D M u).cont x =
          max (max b (if armHigherPolarGuard D M v x then armHigherPolar D M v x else L))
            (if armHigherImbalanceGuard D M v x then armHigherImbalance D M v x else L) := by
        simp [closedScalar,GExpr.cont,closedMaxFold_cont,hEntry,hStruct,hMode,
          hF,
          GExpr.contAt,closedLine_cont,hBase,(closedPolar_cont D M v [] x),(translatedImbalanceExpr_cont D M v [] x),
          hW,hI,hF,v,max_eq_left hL,L,show (closedDebit D M:ℝ)≤b from hL]
      rw [hLeft,closedTwoFillers _ _ _ _ hL]
      unfold armHigherDensity
      dsimp only
      rw [if_neg hNoF]
      conv_rhs => rw [← max_assoc,max_eq_left hEntryLe]
      simp [b,v,ZMod.val_natCast,max_assoc,max_left_comm,max_comm]
  · have hStruct : closedStructured D=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hSupport ((closedStructured_iff D).mp h)
    have hNoP : ¬armHigherPolarGuard D M v x := fun h => hSupport h.1
    have hLeft : (closedScalar D M u).cont x=b := by
      unfold closedScalar GExpr.cont
      rw [closedMaxFold_cont]
      by_cases he : closedEntryPresent D M=true <;>
        simp [he,hStruct,hMode,GExpr.contAt,closedLine_cont,hBase,show (closedDebit D M:ℝ)≤b from hL]
    rw [hLeft]
    unfold armHigherDensity
    dsimp only
    change b = max b (max (if armHigherEntryGuard D M v x then armHigherEntry D M v x else b)
      (max (if armHigherPolarGuard D M v x then armHigherPolar D M v x else b)
        (max (if armHigherImbalanceGuard D M v x then armHigherImbalance D M v x else b)
          (if armHigherFoldGuard D M v x then armHigherFold D M v x else b))))
    have hNoI : ¬armHigherImbalanceGuard D M v x := fun h => hNoP h.1
    have hNoF : ¬armHigherFoldGuard D M v x := fun h => hNoP h.1
    simp only [hNoP,hNoI,hNoF,ite_false,max_self]
    rw [← max_assoc,max_eq_left hEntryLe,max_self]
/- Proof-only rational semantics. No generator, integrator or selected evaluator
   calls this helper; its sole use is transporting exact rational identities. -/
private def closedAffineQ (a : Affine) (env : List ℤ) (x : ℚ) : ℚ :=
  a.intercept.eval env+a.slope.eval env*(match a.coord with | .physical => x | .reciprocal => x⁻¹)

private theorem closedAffineQ_cast (a : Affine) (env : List ℤ) (x : ℚ) :
    a.cont env (x:ℝ)=(closedAffineQ a env x:ℝ) := by
  cases h : a.coord <;> simp [Affine.cont,closedAffineQ,h]

private def closedIExprQ (env : List ℤ) (x : ℚ) : IExpr→ℤ
  | .coefficient c => c.eval env
  | .floor a => ⌊closedAffineQ a env x⌋
  | .add a b => closedIExprQ env x a+closedIExprQ env x b
  | .neg a => -closedIExprQ env x a
  | .mul a b => closedIExprQ env x a*closedIExprQ env x b
  | .mod a m => closedIExprQ env x a%m

private theorem closedIExprQ_cast (a : IExpr) (env : List ℤ) (x : ℚ) :
    a.cont env (x:ℝ)=closedIExprQ env x a := by
  induction a <;> simp_all [IExpr.cont,closedIExprQ,closedAffineQ_cast,Rat.floor_cast,Int.fract]

private def closedGuardQ (env : List ℤ) (x : ℚ) : Guard→Bool
  | .affine a strict => if strict then decide (0<closedAffineQ a env x) else decide (0≤closedAffineQ a env x)
  | .integer a b strict => if strict then decide (closedIExprQ env x a<closedIExprQ env x b)
      else decide (closedIExprQ env x a≤closedIExprQ env x b)
  | .and a b => closedGuardQ env x a && closedGuardQ env x b
  | .or a b => closedGuardQ env x a || closedGuardQ env x b
  | .not a => !closedGuardQ env x a

private theorem closedGuardQ_cast (g : Guard) (env : List ℤ) (x : ℚ) :
    g.cont env (x:ℝ) ↔ closedGuardQ env x g=true := by
  induction g with
  | affine a strict => cases strict <;> simp [Guard.cont,closedGuardQ,closedAffineQ_cast]
  | integer a b strict => cases strict <;> simp [Guard.cont,closedGuardQ,closedIExprQ_cast]
  | and a b iha ihb => simp [Guard.cont,closedGuardQ,iha,ihb]
  | or a b iha ihb => simp [Guard.cont,closedGuardQ,iha,ihb]
  | not a ih => simp [Guard.cont,closedGuardQ,ih]

private def closedExprQ (env : List ℤ) (x : ℚ) : GExpr→ℚ
  | .affine a b _ => a.eval env+b.eval env*x
  | .integer a => closedIExprQ env x a
  | .add a b => closedExprQ env x a+closedExprQ env x b
  | .scale c a => c*closedExprQ env x a
  | .indexScale c a => c.eval env*closedExprQ env x a
  | .choose g a b => if closedGuardQ env x g then closedExprQ env x a else closedExprQ env x b
  | .min a b => min (closedExprQ env x a) (closedExprQ env x b)
  | .max a b => max (closedExprQ env x a) (closedExprQ env x b)
  | .sum lo hi a => ((GExpr.indices (closedIExprQ env x lo) (closedIExprQ env x hi)).map
      (fun i => closedExprQ (i::env) x a)).sum
  | .labels order a => (order.map (fun i => closedExprQ (i::env) x a)).sum
  | .residue a => let v := closedAffineQ a.toAffine env x; x*(v-⌊v⌋)

attribute [local irreducible] closedExprQ

private theorem closedRatListSum (xs : List ℤ) (f : ℤ→ℚ) :
    (xs.map (fun i => (f i:ℝ))).sum=((xs.map f).sum:ℚ) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,Rat.cast_add]

private theorem closedExprQ_cast (E : GExpr) (env : List ℤ) (x : ℚ) :
    E.contAt env (x:ℝ)=(closedExprQ env x E:ℝ) := by
  classical
  induction E generalizing env with
  | affine a b o => simp [GExpr.contAt,closedExprQ]
  | integer a => simp [GExpr.contAt,closedExprQ,closedIExprQ_cast]
  | add a b iha ihb => simp [GExpr.contAt,closedExprQ,iha,ihb]
  | scale c a ih => simp [GExpr.contAt,closedExprQ,ih]
  | indexScale c a ih => simp [GExpr.contAt,closedExprQ,ih]
  | choose g a b iha ihb =>
    simp only [GExpr.contAt,closedExprQ,closedGuardQ_cast,iha,ihb]
    split <;> simp_all
  | min a b iha ihb => simp [GExpr.contAt,closedExprQ,iha,ihb,Rat.cast_min]
  | max a b iha ihb => simp [GExpr.contAt,closedExprQ,iha,ihb,Rat.cast_max]
  | sum lo hi a ih =>
    simp only [GExpr.contAt,closedExprQ,closedIExprQ_cast,ih]
    exact closedRatListSum _ _
  | labels order a ih =>
    simp only [GExpr.contAt,closedExprQ,ih]
    exact closedRatListSum _ _
  | residue a =>
    simp only [GExpr.contAt,closedExprQ,ReciprocalAffine.cont,closedAffineQ_cast,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_intCast,Rat.floor_cast]

private theorem closedBindQ (f : IExpr) (E : GExpr) (env : List ℤ) (x : ℚ) :
    closedExprQ env x (closedBind f E)=closedExprQ (closedIExprQ env x f::env) x E := by
  have he (k : ℤ) : GExpr.indices k k=[k] := by
    simp [GExpr.indices,show k+1-k=1 by omega]
  simp [closedExprQ,closedBind,he]


private theorem closedSub_Q (A B : GExpr) (env : List ℤ) (x : ℚ) :
    closedExprQ env x (closedSub A B)=closedExprQ env x A-closedExprQ env x B := by
  simp [closedSub,closedExprQ,sub_eq_add_neg]

private theorem closedAbs_Q (A : GExpr) (env : List ℤ) (x : ℚ) :
    closedExprQ env x (closedAbs A)=|closedExprQ env x A| := by
  simp [closedAbs,closedExprQ,abs_eq_max_neg]

private theorem closedWidth_Q (A B : GExpr) (env : List ℤ) (x : ℚ) :
    closedExprQ env x (closedWidth A B)=
      closedQWidth (closedExprQ env x A) (closedExprQ env x B) := by
  simp [closedWidth,closedQWidth,closedExprQ,closedZero,closedLine,closedSub_Q,Coeff.eval,ICoeff.eval]

private theorem closedSoloSyntax_Q (g c d : ℚ) (C R : ICoeff) (env : List ℤ) (x : ℚ) :
    (closedExprQ env x (closedSoloSyntax g c d C R).1,
      closedExprQ env x (closedSoloSyntax g c d C R).2)=
        closedQStrip g c d x (C.eval env) (R.eval env) := by
  simp [closedSoloSyntax,closedLower,closedUpper,closedICLine,closedICNeg,closedICSubOne,
    closedExprQ,closedLine,closedZero,closedQStrip,Coeff.eval,ICoeff.eval,
    sub_eq_add_neg,add_mul,neg_mul,max_assoc,max_left_comm,max_comm]

private theorem closedPresenceSyntax_Q (g c d : ℚ) (j T K : ℤ) (x : ℚ) :
    closedExprQ [j,T,K] x (closedPresenceSyntax g c d)=closedQPresence g c d x K T j := by
  simp [closedPresenceSyntax,closedQPresence,closedExprQ,closedGuardQ,closedIExprQ,
    closedIndex,closedIndexX,closedICLine,closedICAddOne,closedLine,Coeff.eval,ICoeff.eval,
    closedWidth_Q,closedSub_Q,closedQWidth,Int.cast_add,Int.cast_one]


private theorem closedMaxFold_distribute {α : Type*} (xs : List α) (f : α→ℝ) (a b : ℝ) :
    xs.foldl (fun z t => max z (f t)) (max a b)=
      max a (xs.foldl (fun z t => max z (f t)) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons,max_assoc]
    exact ih (max b (f t))

private theorem closedMaxFold_seed {α : Type*} (xs : List α) (f : α→ℝ)
    (a b : ℝ) (hb : b≤a) :
    xs.foldl (fun z t => max z (f t)) a=
      max a (xs.foldl (fun z t => max z (f t)) b) := by
  have h := closedMaxFold_distribute xs f a b
  rwa [max_eq_left hb] at h

private theorem closedMaxFold_cast {α : Type*} (xs : List α) (f : α→ℚ) (b : ℚ) :
    xs.foldl (fun z t => max z (f t:ℝ)) (b:ℝ)=
      (xs.foldl (fun z t => max z (f t)) b:ℚ) := by
  induction xs generalizing b with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons,← Rat.cast_max]
    exact ih (max b (f t))

private theorem closedPivots_nearZero (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hs : 0<armModeRankSuffix M) (hx : 0<x)
    (hsmall : x<armModeRankSuffix M/128) : armHigherPivots D M u x=[] := by
  have hReg : ¬max (armHigherCountedLow D M) (max (2*armModeRankSuffix M) (1/12))<x := by
    intro h
    have h2 : 2*armModeRankSuffix M<x := (le_max_of_le_right (le_max_left _ _)).trans_lt h
    linarith
  have hFold : ¬(armHigherOrder D=2 ∧ (1/2:ℚ)∈D.shifts ∧
      armModeRankMove M (1/2)≠armModeRankMove M 1 ∧ armModeRankSuffix M/9<x ∧ x<2*armModeRankSuffix M) := by
    intro h
    have h9 := h.2.2.2.1
    linarith
  have h2 : ¬2*armModeRankSuffix M<x := by linarith
  have h9 : ¬armModeRankSuffix M/9<x := by linarith
  simp [armHigherPivots,h2,h9]

private theorem closedScore_nearZero (Family : TranslatedPivotFamily)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (x : ℚ) (hx : 0<x)
    (hsmall : x<armModeRankSuffix M/128) :
    translatedModeScoreFormula Family D M u x=(closedDebit D M:ℝ) := by
  have hs := armModeRankSuffix_pos M (hD.2.2.2.2.2 M hM)
  have hG : ¬armHigherUnitGuard D M u x := by
    intro h
    have hc : 2*armModeRankSuffix M≤armHigherUnitCutoff D M := by
      unfold armHigherUnitCutoff
      exact (le_max_left _ _).trans (le_max_right _ _)
    have h2 := hc.trans_lt h.2.2.2.2.2
    linarith
  unfold translatedModeScoreFormula
  rw [closedPivots_nearZero D M u x hs hx hsmall,List.foldl_nil]
  unfold translatedUnitSeed
  rw [if_neg hG]
  have h := translatedScalarEnvelope_nearZero D hD M hM u hu (x:ℝ)
    (by exact_mod_cast hx) (by exact_mod_cast hsmall)
  convert h using 1 <;> simp only [closedDebit,Rat.cast_mul,Rat.cast_neg,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] <;> ring


private theorem closedTagEnds_Q (g c d : ℚ) (kind : ArmHigherPivotKind)
    (slot : ℕ) (K T : ℤ) (x : ℚ) :
    let tag := closedQSolo g c d x kind K T slot
    (closedExprQ [tag.1,T,K] x (closedTagEnds g c d (kind==.degreeOne) slot).1,
      closedExprQ [tag.1,T,K] x (closedTagEnds g c d (kind==.degreeOne) slot).2)=tag.2 := by
  cases kind <;> by_cases h0 : slot=0 <;> by_cases h1 : slot=1 <;>
    simp [closedTagEnds,closedQSolo,h0,h1,closedSoloSyntax_Q,
      closedExprQ,closedGuardQ,closedIExprQ,closedIndex,closedICSubOne,closedICAddOne,ICoeff.eval]
  all_goals try split_ifs
  all_goals simp_all [closedSoloSyntax_Q,closedICSubOne,closedICAddOne,ICoeff.eval,sub_eq_add_neg]

private theorem closedQWidth_split (a b s : ℚ) :
    closedQWidth a b=closedQWidth a (min b s)+closedQWidth (max a s) b := by
  unfold closedQWidth
  simp only [max_def,min_def]
  split_ifs <;> linarith

private theorem closedGainSyntax_Q (half : Bool) (U P m F F' U0 U1 : GExpr)
    (env : List ℤ) (x : ℚ)
    (hsplit : closedExprQ env x U=closedExprQ env x U0+closedExprQ env x U1) :
    closedExprQ env x (closedGainSyntax half U P m F F' U0 U1)=
      let common := 2*closedExprQ env x U+(closedExprQ env x P-closedExprQ env x U)-
        closedExprQ env x m+closedExprQ env x F
      max (closedExprQ env x U+closedExprQ env x F')
        (max (if half then common-closedExprQ env x U0 else common)
          (if half then common-closedExprQ env x U1 else common)) := by
  cases half
  · simp only [closedGainSyntax,closedExprQ,closedSub_Q,Bool.false_eq_true,ite_false]
    simp only [max_def]
    split_ifs <;> linarith
  · simp only [closedGainSyntax,closedExprQ,closedSub_Q,ite_true]
    simp only [max_def]
    split_ifs <;> linarith

private theorem closedTagSplit_Q (E1 E2 seam : GExpr) (hasHalf : Bool) (env : List ℤ) (x : ℚ) :
    closedExprQ env x (closedWidth E1 E2)=
      closedExprQ env x (if hasHalf then closedWidth E1 (.min E2 seam) else closedWidth E1 E2)+
      closedExprQ env x (if hasHalf then closedWidth (.max E1 seam) E2 else closedZero) := by
  cases hasHalf
  · simp [closedExprQ,closedZero,closedLine,Coeff.eval,ICoeff.eval]
  · simp only [ite_true,closedWidth_Q,closedExprQ]
    exact closedQWidth_split _ _ _


private theorem closedMassSyntax_Q (g c d : ℚ) (degree : Bool) (j T K : ℤ) (x : ℚ) :
    closedExprQ [j,T,K] x (closedMassSyntax g c d degree)=
      if degree then g+(abs (2*x-c)+abs (d-2*x))/2
      else g+(K*x-c+abs (d-T*x))/2 := by
  cases degree <;>
    simp [closedMassSyntax,closedExprQ,closedAbs_Q,closedLine,closedICLine,closedNegIndex,
      Coeff.eval,ICoeff.eval,sub_eq_add_neg,div_eq_mul_inv,
      add_assoc,add_left_comm,add_comm,mul_assoc,mul_left_comm,mul_comm]


/- This selector fact connects the reference's Nat-floor shape descriptor to
   the syntax's fixed two-period regular alternating branch. -/
private theorem closedRegularAlternating_size (c s x : ℚ) (hc : 0≤c) (hs : 0≤s)
    (hx : 0<x) (h2 : 2*s<x)
    (ha : ⌊c/x⌋₊+1<⌊(c+2*s)/x⌋₊+1) :
    2*((⌊(c+2*s)/x⌋₊+1-(⌊c/x⌋₊+1)+1)/2)=2 := by
  have hb0 : 0≤(c+2*s)/x := div_nonneg (by linarith) hx.le
  have hStep : (c+2*s)/x<c/x+1 := by
    apply (div_lt_iff₀ hx).mpr
    field_simp
    linarith
  have hBase := Nat.lt_floor_add_one (c/x)
  have hUpper : (c+2*s)/x<(⌊c/x⌋₊+2:ℕ) := by
    push_cast
    linarith
  have hFloor := (Nat.floor_lt hb0).mpr hUpper
  omega


private theorem closedQSolo_fst (g c d x : ℚ) (kind : ArmHigherPivotKind)
    (K T : ℤ) (slot : ℕ) : (closedQSolo g c d x kind K T slot).1=
      if kind==.degreeOne then (if slot=0 then 1 else 2)
      else if slot=0 then K-1 else if slot=1 then T-1 else T := by
  cases hd : (kind==.degreeOne) <;> by_cases h0 : slot=0 <;> simp [closedQSolo,hd,h0]
private theorem closedTagWidth_Q (g c d : ℚ) (kind : ArmHigherPivotKind)
    (slot : ℕ) (K T : ℤ) (x : ℚ) :
    let tag := closedQSolo g c d x kind K T slot
    closedExprQ [tag.1,T,K] x (closedWidth
      (closedTagEnds g c d (kind==.degreeOne) slot).1
      (closedTagEnds g c d (kind==.degreeOne) slot).2)=closedQWidth tag.2.1 tag.2.2 := by
  dsimp only
  rw [closedWidth_Q]
  have he := closedTagEnds_Q g c d kind slot K T x
  exact congrArg (fun v : ℚ×ℚ => closedQWidth v.1 v.2) he
private theorem closedTagSyntaxCore_Q (s g gh : ℚ) (hasHalf : Bool)
    (kind : ArmHigherPivotKind) (slot : ℕ) (K T : ℤ) (x : ℚ) :
    let c := 1+g
    let d := c+2*s
    let j := (closedQSolo g c d x kind K T slot).1
    let degree := kind == .degreeOne
    let m := if degree then g+(abs (2*x-c)+abs (d-2*x))/2
      else g+(K*x-c+abs (d-T*x))/2
    let F := if degree then closedQWidth (max 0 (d-x)) x else 0
    let F' := if degree then closedQWidth (max 0 (max g (d-x))) (min x d) else 0
    let seam := x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋:ℤ))
    closedExprQ [j,T,K] x (closedTagSyntaxCore s g gh hasHalf kind slot)=
      closedQTagGain g gh s x m F F' seam hasHalf kind K T slot := by
  let c := 1+g
  let d := c+2*s
  have he := closedTagEnds_Q g c d kind slot K T x
  have hlo := congrArg Prod.fst he
  have hhi := congrArg Prod.snd he
  dsimp only [c,d] at hlo hhi
  dsimp only
  unfold closedTagSyntaxCore
  rw [closedGainSyntax_Q _ _ _ _ _ _ _ _ _ _ (closedTagSplit_Q _ _ _ _ _ _)]
  simp only [closedTagWidth_Q]
  simp only [closedSub_Q,closedPresenceSyntax_Q,closedMassSyntax_Q]
  simp only [closedQTagGain]
  cases hd : (kind==.degreeOne) <;> by_cases h0 : slot=0 <;> cases hh : hasHalf
  all_goals try simp only [hd,h0,hh,decide_true,decide_false,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,ite_true,ite_false] at hlo hhi ⊢
  all_goals try simp only [closedTagWidth_Q,closedSub_Q,closedPresenceSyntax_Q,closedMassSyntax_Q]
  all_goals try simp only [closedWidth_Q]
  all_goals try simp only [closedExprQ,closedLine,closedZero,closedAffineQ,
    ReciprocalAffine.toAffine,Coeff.eval,ICoeff.eval]
  all_goals try simp only [closedQSolo_fst,hd,h0,Bool.false_eq_true,ite_true,ite_false] at hlo hhi
  all_goals try simp only [hlo,hhi,closedQSolo_fst,hd,h0,hh,decide_true,decide_false,
    Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_true,ite_false,
    Int.cast_one,Int.cast_zero,mul_one,zero_mul,one_mul,add_zero,zero_add,neg_one_mul,sub_zero,zero_sub,
    div_eq_mul_inv]
  all_goals norm_num only [sub_eq_add_neg]
  all_goals simp only [show ((1:ℤ)==1)=true from by decide,
    show ((2:ℤ)==1)=false from by decide,Bool.false_eq_true,ite_true,ite_false]
  all_goals simp only [add_zero,zero_add,sub_zero,zero_sub,mul_zero,zero_mul]

private theorem closedTagSyntax_Q (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (kind : ArmHigherPivotKind) (slot : ℕ) (K T : ℤ) (x : ℚ) :
    let s := armModeRankSuffix M
    let g := armModeRankMove M 1
    let gh := armModeRankMove M (1/2)
    let c := 1+g
    let d := c+2*s
    let j := (closedQSolo g c d x kind K T slot).1
    let degree := kind == .degreeOne
    let m := if degree then g+(abs (2*x-c)+abs (d-2*x))/2
      else g+(K*x-c+abs (d-T*x))/2
    let F := if degree then closedQWidth (max 0 (d-x)) x else 0
    let F' := if degree then closedQWidth (max 0 (max g (d-x))) (min x d) else 0
    let seam := x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋:ℤ))
    closedExprQ [j,T,K] x (closedTagSyntax D M kind slot)=
      closedQTagGain g gh s x m F F' seam (D.shifts.contains (1/2)) kind K T slot := by
  exact closedTagSyntaxCore_Q (armModeRankSuffix M) (armModeRankMove M 1)
    (armModeRankMove M (1/2)) (D.shifts.contains (1/2)) kind slot K T x

private theorem closedFamilyFold_value (Family : TranslatedPivotFamily)
    (hPivot : TranslatedClosedPivotIdentity Family)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (x : ℚ) (hx : 0<x)
    (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x)
    (a : ℝ) (ha : (closedDebit D M:ℝ)≤a) :
    (Family D M u x Q).foldl
      (fun t v => max t (-(armHigherPivotCharge D M u x Q v.1 v.2:ℝ))) a=
      max a (translatedClosedPivotValue D M u x Q:ℝ) := by
  rw [closedMaxFold_seed _ _ a (closedDebit D M:ℝ) ha]
  congr 1
  have hP := hPivot D hD M hM u hu x hx Q hQ (closedPresent_admitted D M u x Q hQ)
  have hC := closedMaxFold_cast (Family D M u x Q)
    (fun v => -armHigherPivotCharge D M u x Q v.1 v.2) (closedDebit D M)
  have hR := congrArg (fun q : ℚ => (q:ℝ)) hP
  simpa only [Rat.cast_neg] using hC.trans hR

private theorem closedDensity_floor (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) (hu : u∈lownerArmUnits D.shifts)
    (x : ℝ) (hx : 0<x) :
    (closedDebit D M:ℝ)≤armHigherDensity D M (u:ZMod (armConductor D)) x := by
  have h := translatedCountedTemplate_floor D hD M hM u hu x hx
  rw [translatedCountedTemplate_cont] at h
  have hb : (closedDebit D M:ℝ)≤armModeDensity D M (u:ZMod (armConductor D)) x := by
    convert h using 1 <;>
      simp only [closedDebit,Rat.cast_mul,Rat.cast_neg,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] <;> ring
  exact hb.trans (le_max_left _ _)


private theorem closedNoEntry_cont (Family : TranslatedPivotFamily)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (x : ℚ) (hx : 0<x)
    (hE : closedEntryPresent D M≠true) :
    (translatedClosedModeTemplate D M u).cont (x:ℝ)=translatedModeScoreFormula Family D M u x := by
  have hm := hD.2.2.2.2.2 M hM
  have hS : ¬armHigherStructuredSupport D := by
    intro h
    rcases h.1 with h | h <;> simp [closedEntryPresent,closedModeGuard,hm,h] at hE
  have hs : closedStructured D=false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => hS ((closedStructured_iff D).mp h)
  have hp : armHigherPivots D M u x=[] := by simp [armHigherPivots,hS]
  have hLeaves : closedPivotLeaves D M u=[] := by simp [closedPivotLeaves,hs]
  have hULeaves : closedUnitLeaves D M u=[] := by simp [closedUnitLeaves,closedUnitPresent,hs]
  have hSeed : translatedUnitSeed D M u x=armHigherDensity D M (u:ZMod (armConductor D)) (x:ℝ) := by
    unfold translatedUnitSeed
    rw [if_neg (fun h => hS h.1)]
  calc
    (translatedClosedModeTemplate D M u).cont (x:ℝ)=(closedScalar D M u).cont (x:ℝ) := by
      simp only [translatedClosedModeTemplate,hE,Bool.false_eq_true,ite_false,hLeaves,hULeaves,
        List.foldl_nil]
    _=armHigherDensity D M (u:ZMod (armConductor D)) (x:ℝ) :=
      closedScalar_cont D hD M hM u hu (x:ℝ) (by exact_mod_cast hx)
    _=translatedModeScoreFormula Family D M u x := by
      simp only [translatedModeScoreFormula,hp,List.foldl_nil,hSeed]

private theorem closedNearOrigin_cont (Family : TranslatedPivotFamily)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (x : ℚ) (hx : 0<x)
    (hE : closedEntryPresent D M=true) (hsmall : x<armModeRankSuffix M/128) :
    (translatedClosedModeTemplate D M u).cont (x:ℝ)=translatedModeScoreFormula Family D M u x := by
  have hg : (closedAtom (armModeRankSuffix M/128) (-1) true).cont [] (x:ℝ) := by
    apply (closedUpper_cont _ true [] (x:ℝ)).mpr
    exact_mod_cast hsmall
  unfold translatedClosedModeTemplate
  simp only [hE,ite_true,GExpr.cont,GExpr.contAt,if_pos hg,closedLine_cont,
    Rat.cast_zero,zero_mul,add_zero]
  exact (closedScore_nearZero Family D hD M hM u hu x hx hsmall).symm


open Classical in
private theorem closedScoreFold_value (Family : TranslatedPivotFamily)
    (hPivot : TranslatedClosedPivotIdentity Family)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (x : ℚ) (hx : 0<x)
    (qs : List ArmHigherPivotShape) (hqs : ∀Q∈qs, Q∈armHigherPivots D M u x)
    (a : ℝ) (ha : (closedDebit D M:ℝ)≤a) :
    qs.foldl (fun b Q => if armHigherPivotAdmitted D M u x Q then
        (Family D M u x Q).foldl
          (fun t v => max t (-(armHigherPivotCharge D M u x Q v.1 v.2:ℝ))) b
      else b) a=
      qs.foldl (fun b Q => max b (translatedClosedPivotValue D M u x Q:ℝ)) a := by
  induction qs generalizing a with
  | nil => rfl
  | cons Q qs ih =>
    have hQ := hqs Q List.mem_cons_self
    have hA := closedPresent_admitted D M u x Q hQ
    simp only [List.foldl_cons,if_pos hA,
      closedFamilyFold_value Family hPivot D hD M hM u hu x hx Q hQ a ha]
    exact ih (fun R hR => hqs R (List.mem_cons_of_mem _ hR))
      (max a (translatedClosedPivotValue D M u x Q:ℝ)) (ha.trans (le_max_left _ _))

private theorem closedUnitSeed_floor (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) (hu : u∈lownerArmUnits D.shifts)
    (x : ℚ) (hx : 0<x) :
    (closedDebit D M:ℝ)≤translatedUnitSeed D M u x := by
  have h := closedDensity_floor D hD M hM u hu (x:ℝ) (by exact_mod_cast hx)
  unfold translatedUnitSeed
  split_ifs
  · exact h.trans (le_max_left _ _)
  · exact h

private theorem closedScore_value (Family : TranslatedPivotFamily)
    (hPivot : TranslatedClosedPivotIdentity Family)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (x : ℚ) (hx : 0<x) :
    translatedModeScoreFormula Family D M u x=
      (armHigherPivots D M u x).foldl
        (fun b Q => max b (translatedClosedPivotValue D M u x Q:ℝ))
        (translatedUnitSeed D M u x) := by
  exact closedScoreFold_value Family hPivot D hD M hM u hu x hx _
    (fun Q hQ => hQ) _ (closedUnitSeed_floor D hD M hM u hu x hx)


private theorem closedExprQ_maxFold {α : Type*} (xs : List α) (f : α→GExpr)
    (A : GExpr) (env : List ℤ) (x : ℚ) :
    closedExprQ env x (xs.foldl (fun E i => .max E (f i)) A)=
      xs.foldl (fun a i => max a (closedExprQ env x (f i))) (closedExprQ env x A) := by
  induction xs generalizing A with
  | nil => rfl
  | cons a xs ih =>
    simpa only [List.foldl_cons,closedExprQ] using ih (.max A (f a))

private theorem closedTagIndex_Q (degree : Bool) (slot : ℕ) (K T : ℤ) (x : ℚ) :
    closedIExprQ [T,K] x (closedTagIndex degree slot)=
      if degree then (if slot=0 then 1 else 2)
      else if slot=0 then K-1 else if slot=1 then T-1 else T := by
  cases degree <;> by_cases h0 : slot=0 <;> by_cases h1 : slot=1 <;>
    simp [closedTagIndex,closedIExprQ,closedInt,closedIndex,ICoeff.eval,h0,h1,sub_eq_add_neg]


private theorem closedTagBind_Q (s g gh : ℚ) (hasHalf : Bool)
    (kind : ArmHigherPivotKind) (slot : ℕ) (K T : ℤ) (x : ℚ) :
    closedExprQ [T,K] x (closedBind (closedTagIndex (kind==.degreeOne) slot)
      (closedTagSyntaxCore s g gh hasHalf kind slot))=
    closedExprQ [(closedQSolo g (1+g) (1+g+2*s) x kind K T slot).1,T,K] x
      (closedTagSyntaxCore s g gh hasHalf kind slot) := by
  simp only [closedBindQ,closedTagIndex_Q,closedQSolo_fst]

private theorem closedDeltaSyntax_Q (s x : ℚ) (env : List ℤ) (hx : x≠0) :
    closedExprQ env x (closedDeltaSyntax s)=abs (s-x*(⌊s/x+1/2⌋:ℤ)) := by
  simp only [closedDeltaSyntax,closedAbs_Q,closedSub_Q,closedExprQ,closedLine,
    closedAffineQ,ReciprocalAffine.toAffine,Coeff.eval,ICoeff.eval,Int.cast_one,
    mul_one,zero_mul,zero_add]
  have hv : (1/2:ℚ)+s*x⁻¹=s/x+1/2 := by simp only [div_eq_mul_inv]; ring
  rw [hv]
  congr 1
  field_simp
  ring

private theorem closedSharedGainSyntax_Q (g c d x : ℚ) (degree : Bool) (env : List ℤ) :
    closedExprQ env x (closedSharedGainSyntax g c d degree)=
      if degree then closedQWidth (max 0 (max g (max (c-x) (d-x)))) (min x (min c d)) else 0 := by
  cases degree <;>
    simp [closedSharedGainSyntax,closedWidth_Q,closedLower,closedUpper,
      closedExprQ,closedLine,closedZero,Coeff.eval,ICoeff.eval,sub_eq_add_neg,
      max_assoc,max_left_comm,max_comm]


private theorem closedPivotBodySyntaxCore_Q (s g gh L : ℚ) (hasHalf : Bool)
    (kind : ArmHigherPivotKind) (k t : IExpr) (x : ℚ) (hx : x≠0) :
    let K := closedIExprQ [] x k
    let T := closedIExprQ [K] x t
    let c := 1+g
    let d := c+2*s
    let degree := kind==.degreeOne
    let m := if degree then g+(abs (2*x-c)+abs (d-2*x))/2
      else g+(K*x-c+abs (d-T*x))/2
    let F := if degree then closedQWidth (max 0 (d-x)) x else 0
    let F' := if degree then closedQWidth (max 0 (max g (d-x))) (min x d) else 0
    let P := if degree then closedQWidth (max 0 (max g (max (c-x) (d-x)))) (min x (min c d)) else 0
    let delta := abs (s-x*(⌊s/x+1/2⌋:ℤ))
    let seam := x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋:ℤ))
    let slots : List ℕ := if degree then [0,1] else [0,1,2]
    closedExprQ [] x (closedPivotBodySyntaxCore s g gh L hasHalf kind k t)=
      min 0 (slots.foldl (fun a slot => max a
        (closedQTagGain g gh s x m F F' seam hasHalf kind K T slot)) (delta+P)+L) := by
  dsimp only
  unfold closedPivotBodySyntaxCore
  rw [closedBindQ,closedBindQ]
  simp only [closedExprQ,closedZero,closedLine,Coeff.eval,ICoeff.eval,Int.cast_one,
    mul_one,zero_mul,add_zero,zero_add]
  rw [closedExprQ_maxFold]
  simp only [closedTagBind_Q,closedTagSyntaxCore_Q,
    closedDeltaSyntax_Q _ _ _ hx,closedSharedGainSyntax_Q]
  simp only [closedExprQ,closedDeltaSyntax_Q _ _ _ hx,closedSharedGainSyntax_Q]
private theorem closedPivotSyntax_Q (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (Q : ArmHigherPivotShape) (x : ℚ) (hx : x≠0)
    (hK : closedIExprQ [] x (closedPivotK M Q.kind)=(Q.principalPeriods:ℤ))
    (hT : closedIExprQ [(Q.principalPeriods:ℤ)] x (closedPivotT M Q.kind)=
      ((Q.principalPeriods+Q.alternatingPeriods:ℕ):ℤ)) :
    closedExprQ [] x (closedPivotSyntax D M Q.kind)=translatedClosedPivotValue D M u x Q := by
  unfold closedPivotSyntax
  rw [closedPivotBodySyntaxCore_Q _ _ _ _ _ _ _ _ _ hx]
  simp only [hK,hT,translatedClosedPivotValue,Nat.cast_add]

private theorem closedPivotSyntax_cont (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (Q : ArmHigherPivotShape) (x : ℚ) (hx : x≠0)
    (hK : closedIExprQ [] x (closedPivotK M Q.kind)=(Q.principalPeriods:ℤ))
    (hT : closedIExprQ [(Q.principalPeriods:ℤ)] x (closedPivotT M Q.kind)=
      ((Q.principalPeriods+Q.alternatingPeriods:ℕ):ℤ)) :
    (closedPivotSyntax D M Q.kind).cont (x:ℝ)=(translatedClosedPivotValue D M u x Q:ℝ) := by
  exact (closedExprQ_cast _ [] x).trans
    (congrArg (fun q : ℚ => (q:ℝ)) (closedPivotSyntax_Q D M u Q x hx hK hT))


end CatalanCore.Uniform.Content.Generic.UR









































