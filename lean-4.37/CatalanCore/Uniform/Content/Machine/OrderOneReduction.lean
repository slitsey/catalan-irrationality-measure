module
public import CatalanCore.Uniform.Content.Machine.SparseIntegrate
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmSortedValueParts
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSortedValueParts
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity
theorem classIntegrateC_of_orderOne_sorted
    (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hModes : D.modes=[M])
    (hStructured : closedStructured D.canonical=false)
    (hEntry : closedEntryPresent D.canonical M=false)
    (hSimple : D.canonical.collectedTerms.all (fun t => t.2.1 == 1)=true)
    (v : ClosedExpr)
    (hcheck : classIntegrateSparseC (armConductor D)
      (fun u => .add (.add (armGSum (((lownerArmClass D.canonical M
        (u : ZMod (armConductor D.canonical)).val).sortedSimpleTerms).map affineGInterval))
        (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩
          ⟨-(armHigherDebit D.canonical M:ℚ),.constant 1⟩))
        (.choose (translatedPeriodGuard (translatedClosedStart D.canonical))
          (closedLine 0 0) (closedLine 0 0)))
      (translatedWindow D)=some v) :
    classIntegrateC (translatedType.conductor D)
      (translatedType.template D.compile) (translatedType.window D)=some v := by
  rw [← classIntegrateSparseC_eq]
  change classIntegrateSparseC (armConductor D) (translatedClosedTemplate D.compile)
    (translatedWindow D)=some v
  have hModes' : D.canonical.modes=[M] := hModes
  have hshape (u : ℕ) : translatedClosedTemplate D.compile u =
      .add (.add (translatedCountedTemplate D.canonical M u)
        (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩ ⟨-(armHigherDebit D.canonical M:ℚ),.constant 1⟩))
        (.choose (translatedPeriodGuard (translatedClosedStart D.canonical))
          (closedLine 0 0) (closedLine 0 0)) := by
    rw [translatedClosedTemplate,translatedDesignOfPoint?_compile D hD]
    simp only [closedDecoded,hModes',List.map_cons,List.map_nil,List.foldl_nil,
      closedModeWithOffset,translatedClosedModeTemplate,closedPivotLeaves,closedUnitLeaves,
      closedUnitPresent,closedScalar,
      hStructured,hEntry,Bool.false_and,Bool.false_eq_true,ite_false,List.append_nil,closedZero]
  rw [funext hshape]
  simp only [translatedCountedTemplate,armModeClassTerms,hSimple,ite_true]
  simp_rw [← LownerArmClass.sortedSimpleTerms_eq]
  exact hcheck

#print axioms classIntegrateC_of_orderOne_sorted
/-- One name for the existing sorted expression in the canonical check premise. -/
private def orderOneSortedExpression (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : GExpr :=
  .add (.add (armGSum (((lownerArmClass D.canonical M
    (u : ZMod (armConductor D.canonical)).val).sortedSimpleTerms).map affineGInterval))
    (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩
      ⟨-(armHigherDebit D.canonical M:ℚ),.constant 1⟩))
    (.choose (translatedPeriodGuard (translatedClosedStart D.canonical))
      (closedLine 0 0) (closedLine 0 0))

theorem classIntegrateSparseC_of_unitValues
    (M : ℕ) (E : ℕ → GExpr) (X : ℚ) (values : List ClosedExpr)
    (hUnits : List.Forall₂ (fun u v => (E u).integrateSparse X=some v)
      (unitResidues M) values) :
    classIntegrateSparseC M E X = some
      ((ClosedExpr.smul (((unitResidues M).length:ℚ)⁻¹)
        (values.foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids) := by
  have hmap {us : List ℕ} {vs : List ClosedExpr}
      (h : List.Forall₂ (fun u v => (E u).integrateSparse X=some v) us vs) :
      us.mapM (fun u => (E u).integrateSparse X)=some vs := by
    induction h with
    | nil => rfl
    | cons hab htail ih => simp [List.mapM_cons,hab,ih]
  simp only [classIntegrateSparseC,hmap hUnits,Option.map_some]

#print axioms classIntegrateSparseC_of_unitValues

open GExpr.SparseCompile

private instance sparseBandIntervalDecidableEq : DecidableEq GuardedAffineInterval := by
  intro a b
  exact decidable_of_iff
    (a.lower=b.lower ∧ a.upper=b.upper ∧ a.intercept=b.intercept ∧ a.slope=b.slope)
    (by cases a; cases b; simp only [GuardedAffineInterval.mk.injEq])

private def sparseBandItem (t : GuardedAffineInterval) : Item :=
  .interval t.lower t.upper ⟨t.intercept,t.slope⟩
private def sparseBandHead (X U : ℚ) (ts : List GuardedAffineInterval) : ℚ :=
  guardedAffineValue .direct (guardedAffineEmit (1/U) X
    ((⟨ts.map sparseBandItem,0⟩ : Packet).head X U))
private theorem sparseBandHead_append (X U : ℚ) (a b : List GuardedAffineInterval) :
    sparseBandHead X U (a++b) = sparseBandHead X U a + sparseBandHead X U b := by
  by_cases hw : 0<U ∧ 1/U<X
  · simp only [sparseBandHead,Packet.head,if_pos hw,List.map_append,guardedAffineEmit,
      List.filterMap_append,guardedAffineValue,List.map_append,List.sum_append]
  · simp only [sparseBandHead,Packet.head,if_neg hw,guardedAffineEmit,List.filterMap_nil,
      guardedAffineValue,List.map_nil,List.sum_nil,add_zero]
private def sparseBandValue (X : ℚ) (period : ℕ) (ts : List GuardedAffineInterval) :
    ℚ × List GuardedAffineInterval :=
  (sparseBandHead X (max ((max 1 period : ℕ) : ℚ) (1/X)) ts,ts)
private def assembleSparseBands (X : ℚ) (period : ℕ)
    (values : List (ℚ × List GuardedAffineInterval)) : Option ClosedExpr :=
  let packet : Packet := ⟨(values.flatMap Prod.snd).map sparseBandItem,period⟩
  match packet.tailCandidate? X with
  | none => none
  | some (U,P,T) => some
      (((⟨(values.map Prod.fst).sum,[],[],[],[]⟩ : ClosedExpr).add
        (guardedTailValue P (guardedTailEmit U P T))).norm.collapseDigammaGrids)
private theorem sparseBandHead_sum (X : ℚ) (period : ℕ)
    (parts : List (List GuardedAffineInterval)) :
    let U := max ((max 1 period : ℕ) : ℚ) (1/X)
    guardedAffineValue .direct (guardedAffineEmit (1/U) X
      ((⟨parts.flatten.map sparseBandItem,period⟩ : Packet).head X U)) =
      ((parts.map (sparseBandValue X period)).map Prod.fst).sum := by
  change sparseBandHead X (max ((max 1 period : ℕ) : ℚ) (1/X)) parts.flatten = _
  induction parts with
  | nil => simp [sparseBandHead,Packet.head,guardedAffineEmit,guardedAffineValue]
  | cons part parts ih =>
    simp only [List.flatten_cons,sparseBandHead_append,List.map_cons,List.sum_cons]
    exact congrArg (fun z => sparseBandHead X (max ((max 1 period : ℕ) : ℚ) (1/X)) part + z) ih
private theorem sparseTail_start (packet : Packet) (X U P : ℚ) (T : List RootTailTerm)
    (h : packet.tailCandidate? X = some (U,P,T)) :
    U = max ((max 1 packet.period : ℕ) : ℚ) (1/X) := by
  let P0 : ℚ := (max 1 packet.period : ℕ)
  let U0 := max P0 (1/X)
  change U=U0
  change (do
    let f ← tailFold (1/U0) packet.items ⟨0,0⟩
    let xs := TailCompiler.onePiece (⟨U0,U0+P0⟩ : TailCompiler.Span)
      (⟨TailCompiler.Poly.const f.u,TailCompiler.Poly.const f.v⟩ : TailCompiler.Score)
    if TailCompiler.checkCover (U0+P0) U0 xs then
      let terms ← TailCompiler.traverse (TailCompiler.checkLeaf P0) xs
      pure (U0,P0,terms)
    else none)=some (U,P,T) at h
  cases hf : tailFold (1/U0) packet.items ⟨0,0⟩ with
  | none => simp only [hf,Option.bind_eq_bind,Option.bind_none] at h; cases h
  | some f =>
    simp only [hf,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · cases ht : TailCompiler.traverse (TailCompiler.checkLeaf P0)
          (TailCompiler.onePiece (⟨U0,U0+P0⟩ : TailCompiler.Span)
            (⟨TailCompiler.Poly.const f.u,TailCompiler.Poly.const f.v⟩ : TailCompiler.Score)) with
      | none => simp only [ht,Option.bind_none] at h; cases h
      | some ts =>
        simp only [ht,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
        exact h.1.symm
    · cases h
theorem GExpr.integrateSparse_of_bandValues
    (E : GExpr) (X : ℚ) (period : ℕ)
    (parts : List (List GuardedAffineInterval))
    (values : List (ℚ × List GuardedAffineInterval))
    (hPacket : GExpr.SparseCompile.readPacket? E = some
      ⟨parts.flatten.map sparseBandItem, period⟩)
    (hBands : List.Forall₂ (fun part value => sparseBandValue X period part = value)
      parts values)
    (v : ClosedExpr)
    (hAssemble : assembleSparseBands X period values = some v) :
    E.integrateSparse X = some v
 := by
  have hMap : ∀ {ps : List (List GuardedAffineInterval)} {vs : List (ℚ × List GuardedAffineInterval)},
      List.Forall₂ (fun part value => sparseBandValue X period part=value) ps vs →
      vs=ps.map (sparseBandValue X period) := by
    intro ps vs h
    induction h with
    | nil => rfl
    | cons hab htail ih => exact congrArg₂ List.cons hab.symm ih
  have hValues := hMap hBands
  subst values
  have hFlatten : ((parts.map (sparseBandValue X period)).flatMap Prod.snd) = parts.flatten := by
    rw [List.flatMap_map]
    change parts.flatMap id = parts.flatten
    exact List.flatten_eq_flatMap.symm
  unfold assembleSparseBands at hAssemble
  rw [hFlatten] at hAssemble
  cases ht : (⟨parts.flatten.map sparseBandItem,period⟩ : Packet).tailCandidate? X with
  | none => simp only [ht] at hAssemble; cases hAssemble
  | some out =>
    obtain ⟨U,P,T⟩ := out
    have hU := sparseTail_start ⟨parts.flatten.map sparseBandItem,period⟩ X U P T ht
    simp only [ht] at hAssemble
    simp only [GExpr.integrateSparse,hPacket,ht]
    unfold guardedIntegralValue
    have hh := sparseBandHead_sum X period parts
    rw [← hU] at hh
    rw [hh]
    exact hAssemble
#print axioms GExpr.integrateSparse_of_bandValues

private def orderOneBandParts (D : HOL.TranslatedArmDesign) (M : HOL.TranslatedArmMode)
    (u k : ℕ) : List (List GuardedAffineInterval) :=
  let a := lownerArmClass D.canonical M (u : ZMod (armConductor D.canonical)).val
  let debit := -2*(1+a.sigma)
  let indices := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []
  let width := max 1 ((indices.length+max 1 k-1)/(max 1 k))
  [⟨0,a.lowerEnd,debit,0⟩] ::
    (lownerFixedIndexSlices width indices).map fun is =>
      lownerArmIndicesTermsSorted debit is a.periods (a.heads.map LownerArmHead.label) a.prefixes
private theorem orderOneBandParts_flatten (D : HOL.TranslatedArmDesign) (M : HOL.TranslatedArmMode)
    (u k : ℕ) :
    (orderOneBandParts D M u k).flatten =
      (lownerArmClass D.canonical M (u : ZMod (armConductor D.canonical)).val).sortedSimpleTerms := by
  rw [LownerArmClass.sortedSimpleTerms_eq]
  rw [List.flatten_eq_flatMap]
  simp only [orderOneBandParts,List.flatMap_cons,id_eq,List.flatMap_map,
    Function.comp_def,sortedIndexParts_eq,List.singleton_append,lownerFixedIndexSlices_flatten,
    LownerArmClass.simpleTerms]
private theorem sparseBand_collect (ts : List GuardedAffineInterval) (acc : List Item) :
    collect 1 (armGSum (ts.map affineGInterval)) acc = some (ts.map sparseBandItem ++ acc) := by
  induction ts generalizing acc with
  | nil => simp [armGSum,armGZero,collect,closedForm?,closedCoeff?,closedIndex?,pushAffine,GExpr.SparseCompile.scaleForm]
  | cons t ts ih =>
    change collect 1 (.add (affineGInterval t) (armGSum (ts.map affineGInterval))) acc = _
    rw [collect,ih]
    simp [collect,affineGInterval,armGWindow,armGAtom,armGLine,armGZero,
      closedGuard?,window?,closedForm?,closedCoeff?,closedIndex?,GExpr.SparseCompile.scaleForm,pushAffine,sparseBandItem]
private theorem sparseBand_period (ts : List GuardedAffineInterval) :
    TailCompiler.scorePeriod (armGSum (ts.map affineGInterval))=1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change Nat.lcm (TailCompiler.scorePeriod (affineGInterval t))
      (TailCompiler.scorePeriod (armGSum (ts.map affineGInterval)))=1
    rw [ih]
    simp [affineGInterval,TailCompiler.scorePeriod,TailCompiler.guardPeriod,
      armGWindow,armGAtom,armGLine,armGZero]
private theorem orderOneBand_packet (D : HOL.TranslatedArmDesign) (M : HOL.TranslatedArmMode)
    (u k : ℕ) :
    readPacket? (orderOneSortedExpression D M u) = some
      ⟨(orderOneBandParts D M u k).flatten.map sparseBandItem,
        max 1 (translatedClosedStart D.canonical)⟩ := by
  rw [orderOneBandParts_flatten]
  simp [orderOneSortedExpression,readPacket?,collect,sparseBand_collect,
    closedGuard?,closedInteger?,closedForm?,closedCoeff?,closedIndex?,GExpr.SparseCompile.scaleForm,pushAffine,
    translatedPeriodGuard,closedLine,sparseBand_period,TailCompiler.scorePeriod,
    TailCompiler.guardPeriod,TailCompiler.intPeriod]
#print axioms orderOneBandParts_flatten
#print axioms orderOneBand_packet


end CatalanCore.Uniform.Content.Generic.UR
