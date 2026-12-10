module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateScalarBounds
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSupport
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity

private theorem closedCanonical_covers (D : TranslatedArmDesign) (hD : D.Covers) :
    D.canonical.Covers := by
  simpa only [TranslatedArmDesign.Covers,TranslatedArmDesign.shifts,
    translatedCanonical_collectedTerms,
    show D.canonical.stride=D.stride from by simp [TranslatedArmDesign.canonical],
    show D.canonical.modes=D.modes from by simp [TranslatedArmDesign.canonical]] using hD

private noncomputable def closedMinFold_wf {α : Type} (xs : List α) (f : α→GExpr)
    (A : GExpr) (X : ℚ) (hA : A.WFCore X) (hxs : ∀a∈xs, (f a).WFCore X) :
    ((xs.map f).foldl GExpr.min A).WFCore X := by
  induction xs generalizing A with
  | nil => exact hA
  | cons a xs ih =>
    exact ih (.min A (f a)) (translatedWFCore_min hA (hxs a List.mem_cons_self))
      (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
private noncomputable def closedModeWithOffset_wf (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) (X : ℚ) (hX : 0<X) :
    (closedModeWithOffset D M u).WFCore X := by
  unfold closedModeWithOffset
  apply translatedWFCore_add
  · exact (closedMode_core D hD M hM u X hX).toWFCore hX
      (fun n p hn hp => closedExpr_scaled _ (closedMode_sites D M u) [] n p hn)
  · exact translatedAffine_wfCore _ _ _ X hX

private noncomputable def closedDecoded_wf (D : TranslatedArmDesign) (hD : D.Covers)
    (u : ℕ) (X : ℚ) (hX : 0<X) : (closedDecoded D u).WFCore X := by
  unfold closedDecoded
  cases he : D.modes with
  | nil => exact translatedAffine_wfCore _ _ _ X hX
  | cons M Ms =>
    apply closedMinFold_wf Ms (fun N => closedModeWithOffset D N u)
    · exact closedModeWithOffset_wf D hD M (he.symm ▸ List.mem_cons_self) u X hX
    · intro N hN
      exact closedModeWithOffset_wf D hD N (he.symm ▸ List.mem_cons_of_mem _ hN) u X hX
private noncomputable def closedMarker_wf (N : ℕ) (X : ℚ) (hX : 0<X) :
    (GExpr.choose (translatedPeriodGuard N) closedZero closedZero).WFCore X :=
  translatedWFCore_choose
    (translatedGuard_core (translatedPeriodGuard N) X ⟨trivial,trivial⟩)
    (translatedAffine_wfCore _ _ _ X hX) (translatedAffine_wfCore _ _ _ X hX)

noncomputable def translatedClosedTemplate_wfCore
    (D : TranslatedArmDesign) (hD : D.Covers)
    (u : ℕ) (hu : u < armConductor D) (hc : Nat.Coprime u (armConductor D)) :
    (translatedClosedTemplate D.compile u).WFCore (translatedWindow D) := by
  unfold translatedClosedTemplate
  rw [translatedDesignOfPoint?_compile D hD]
  exact translatedWFCore_add
    (closedDecoded_wf D.canonical (closedCanonical_covers D hD) u _ (translatedWindow_pos D))
    (closedMarker_wf _ _ (translatedWindow_pos D))

private theorem closedWinningBand_width (i : ℕ) (f : Form)
    (ordered : List (ℕ × Form)) (b active : LownerIndexBand) (hb : b.Valid)
    (hw : b.interval.lower.toRat≤b.interval.upper.toRat)
    (he : lownerWinningBand i f b ordered=some active) :
    active.interval.lower.toRat≤active.interval.upper.toRat := by
  induction ordered generalizing b with
  | nil =>
    have hh : b=active := Option.some.inj he
    subst active
    exact hw
  | cons a rest ih =>
    rcases a with ⟨j,g⟩
    by_cases hij : j=i
    · apply ih b hb hw
      simpa [lownerWinningBand,hij] using he
    · let atom := lownerLessForm g f (j < i)
      let next := b.restrict atom
      have hv : next.Valid := b.valid_restrict hb atom
      by_cases hl : next.interval.live=true
      · have hn : lownerWinningBand i f next rest=some active := by
          simpa [lownerWinningBand,hij,LownerIndexBand.restrict?,next,atom,hl] using he
        have hWidth := (RootFraction.toRat_lt _ _ hv.1 hv.2).mp hl
        exact ih next hv hWidth.le hn
      · simp [lownerWinningBand,hij,LownerIndexBand.restrict?,next,atom,hl] at he

private theorem closedWinningTerms_width (b : LownerIndexBand) (hb : b.Valid)
    (hw : b.interval.lower.toRat≤b.interval.upper.toRat) (fs : List Form)
    (t : GuardedAffineInterval) (ht : t∈lownerWinningTerms b fs) : t.lower≤t.upper := by
  unfold lownerWinningTerms at ht
  obtain ⟨⟨i,f⟩,hi,he⟩ := List.mem_filterMap.mp ht
  let ordered := fs.zipIdx.map fun (f,i) => (i,f)
  cases hh : lownerWinningBand i f b ordered with
  | none => simp [ordered,hh] at he
  | some active =>
    have heq : (⟨active.interval.lower.toRat,active.interval.upper.toRat,f.u,f.v⟩ : GuardedAffineInterval)=t := by
      simpa [ordered,hh] using he
    subst t
    exact closedWinningBand_width i f ordered b active hb hw hh

private theorem closedSimple_of_noEntry (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hE : closedEntryPresent D M≠true) :
    D.collectedTerms.all (fun t => t.2.1==1)=true := by
  have hm := hD.2.2.2.2.2 M hM
  have hNot : ¬(armHigherOrder D=2 ∨ armHigherOrder D=3) := by
    rintro (h|h) <;> simp [closedEntryPresent,closedModeGuard,hm,h] at hE
  have hUpper : armHigherOrder D≤3 := by
    unfold armHigherOrder
    rw [scalarNatFold_le_iff]
    exact ⟨by omega,fun t ht => (hD.2.2.2.1 t ht).2.2.2⟩
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil D.collectedTerms hD.2.1
  have hLower := (hD.2.2.2.1 t ht).2.2.1.trans (scalarOrder_member D t ht)
  have hOrder : armHigherOrder D=1 := by omega
  apply List.all_eq_true.mpr
  intro t ht
  have hl := (hD.2.2.2.1 t ht).2.2.1
  have hu := scalarOrder_member D t ht
  apply beq_iff_eq.mpr
  omega

private theorem closedCounted_geometry (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ)
    (hE : closedEntryPresent D M≠true) (t : GuardedAffineInterval)
    (ht : t∈armModeClassTerms D M (u:ZMod (armConductor D)).val) :
    (t.lower=0 ∧ armModeRankSuffix M≤t.upper ∧ t.slope=0) ∨
      (armModeRankSuffix M≤t.lower ∧ t.lower≤t.upper) := by
  have hSimple := closedSimple_of_noEntry D hD M hM hE
  let v := (u:ZMod (armConductor D)).val
  let a := lownerArmClass D M v
  unfold armModeClassTerms at ht
  rw [if_pos hSimple] at ht
  unfold LownerArmClass.simpleTerms at ht
  dsimp only at ht
  rw [lownerArmIndicesTerms_eq_reference] at ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact Or.inl ⟨rfl,scalarClass_lower D M v,rfl⟩
  · obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp ht
    have hb := lownerLiveIndices_band_bounds _ _ _ _ i hi
    have ht' := ht
    unfold lownerArmIndexTerms at ht'
    have hBound := lownerWinningTerms_bounds i.band _ hb.1 t ht'
    exact Or.inr ⟨(scalarClass_lower D M v).trans (hb.2.1.trans hBound.1),
      closedWinningTerms_width i.band hb.1 hb.2.2.1 _ t ht'⟩

private theorem closedStart_mode (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M∈D.modes) (hs : 0<armModeRankSuffix M) :
    1+128/armModeRankSuffix M≤(translatedClosedStart D:ℚ) := by
  let f := fun M : TranslatedArmMode =>
    if 0<armModeRankSuffix M then ⌈128/armModeRankSuffix M⌉₊ else 1
  have hMax := ((scalarNatFold_le_iff D.modes f 0 (D.modes.foldl (fun n M => max n (f M)) 0)).mp le_rfl).2 M hM
  have hc : 128/armModeRankSuffix M≤(⌈128/armModeRankSuffix M⌉₊:ℚ) := Nat.le_ceil _
  have hq : (⌈128/armModeRankSuffix M⌉₊:ℚ)≤(D.modes.foldl (fun n M => max n (f M)) 0:ℕ) := by
    exact_mod_cast (show ⌈128/armModeRankSuffix M⌉₊≤D.modes.foldl (fun n M => max n (f M)) 0 from by
      simpa only [f,if_pos hs] using hMax)
  simpa only [translatedClosedStart,Nat.cast_add,Nat.cast_one,f,add_comm] using add_le_add_left (hc.trans hq) 1

/- The interval compiler below is proof data only. The generator's cutoff is
   translatedClosedStart, and never reads these starts. -/
private def closedInterval_eventual (t : GuardedAffineInterval) :
    TranslatedEventuallyAffineTail (affineGInterval t) := by
  let guard := translatedEventuallyGuard_and
    (translatedEventuallyGuard_affine ⟨-t.lower,.constant 1⟩ ⟨1,.constant 1⟩ ⟨0,.constant 1⟩ true)
    (translatedEventuallyGuard_affine ⟨t.upper,.constant 1⟩ ⟨-1,.constant 1⟩ ⟨0,.constant 1⟩ true)
  refine {
    start := max guard.start 0
    intercept := if guard.value then t.intercept else 0
    slope := if guard.value then t.slope else 0
    compiled := ?_ }
  intro P span hP hs hStart
  have hg := guard.compiled P span hP hs ((le_max_left _ _).trans hStart)
  cases hh : guard.value with
  | false =>
    rw [hh] at hg
    let hz := (translatedEventuallyAffineTail_affine
      (⟨0,.constant 1⟩:Coeff) ⟨0,.constant 1⟩ ⟨0,.constant 1⟩).leaf P span hP hs
      ((le_max_right _ _).trans hStart)
    simpa [hz,translatedEventuallyAffineTail_affine,hh,TranslatedEventuallyAffineTail.leaf,translatedTailLeaf_choose,affineGInterval,armGLine,armGZero,Coeff.eval,ICoeff.eval]
      using (translatedTailLeaf_choose (A:=armGLine ⟨t.intercept,t.slope⟩) (B:=armGZero) (armGWindow t.lower t.upper) false hg hz).compiled
  | true =>
    rw [hh] at hg
    let hz := (translatedEventuallyAffineTail_affine
      (⟨t.intercept,.constant 1⟩:Coeff) ⟨t.slope,.constant 1⟩ ⟨0,.constant 1⟩).leaf P span hP hs
      ((le_max_right _ _).trans hStart)
    simpa [hz,translatedEventuallyAffineTail_affine,hh,TranslatedEventuallyAffineTail.leaf,translatedTailLeaf_choose,affineGInterval,armGLine,armGZero,Coeff.eval,ICoeff.eval]
      using (translatedTailLeaf_choose (A:=armGLine ⟨t.intercept,t.slope⟩) (B:=armGZero) (armGWindow t.lower t.upper) true hg hz).compiled
private theorem closedReciprocal_endpoint (s a : ℚ) (hs : 0<s) (ha : s≤a) :
    1/|a|≤128/s := by
  have hp : 0<a := hs.trans_le ha
  rw [abs_of_pos hp]
  have h := div_le_div_of_nonneg_left (show (0:ℚ)≤1 by norm_num) hs ha
  have h' : (1:ℚ)/s≤128/s := div_le_div_of_nonneg_right (by norm_num) hs.le
  exact h.trans h'

private theorem closedInterval_eventual_bounds (s : ℚ) (hs : 0<s)
    (t : GuardedAffineInterval)
    (ht : (t.lower=0 ∧ s≤t.upper ∧ t.slope=0) ∨ (s≤t.lower ∧ t.lower≤t.upper)) :
    (closedInterval_eventual t).start≤1+128/s ∧ (closedInterval_eventual t).slope=0 := by
  rcases ht with ⟨hl,hu,hSlope⟩ | ⟨hl,hu⟩
  · have hp : 0<t.upper := hs.trans_le hu
    have hb := closedReciprocal_endpoint s t.upper hs hu
    simp only [one_div] at hb
    simp [closedInterval_eventual,translatedEventuallyAffineTail_choose,
      translatedEventuallyGuard_and,translatedEventuallyGuard_affine,
      translatedEventuallyAffineTail_affine,Coeff.eval,ICoeff.eval,hl,hSlope,hp.le,hp.ne',
      abs_neg,abs_one,max_le_iff,hb,div_nonneg (by norm_num : (0:ℚ)≤128) hs.le,show (0:ℚ)≤1+128/s from by positivity]
  · have hp : 0<t.lower := hs.trans_le hl
    have hpu : 0<t.upper := hp.trans_le hu
    have hbl := closedReciprocal_endpoint s t.lower hs hl
    have hbu := closedReciprocal_endpoint s t.upper hs (hl.trans hu)
    simp only [one_div] at hbl hbu
    have hn : ¬0≤-t.lower := by linarith
    simp [closedInterval_eventual,translatedEventuallyAffineTail_choose,
      translatedEventuallyGuard_and,translatedEventuallyGuard_affine,
      translatedEventuallyAffineTail_affine,Coeff.eval,ICoeff.eval,hn,
      abs_neg,abs_one,max_le_iff,hbl,hbu,div_nonneg (by norm_num : (0:ℚ)≤128) hs.le,show (0:ℚ)≤1+128/s from by positivity]

private def closedIntervals_eventual : (ts : List GuardedAffineInterval) →
    TranslatedEventuallyAffineTail (armGSum (ts.map affineGInterval))
  | [] => translatedEventuallyAffineTail_affine _ _ _
  | t::ts => translatedEventuallyAffineTail_add (closedInterval_eventual t) (closedIntervals_eventual ts)

private theorem closedIntervals_eventual_bounds (s : ℚ) (hs : 0<s)
    (ts : List GuardedAffineInterval)
    (ht : ∀t∈ts, (t.lower=0 ∧ s≤t.upper ∧ t.slope=0) ∨ (s≤t.lower ∧ t.lower≤t.upper)) :
    (closedIntervals_eventual ts).start≤1+128/s ∧ (closedIntervals_eventual ts).slope=0 := by
  induction ts with
  | nil =>
    simp [closedIntervals_eventual,translatedEventuallyAffineTail_affine,Coeff.eval,ICoeff.eval,
      div_nonneg (by norm_num : (0:ℚ)≤128) hs.le,show (0:ℚ)≤1+128/s from by positivity]
  | cons t ts ih =>
    have ha := closedInterval_eventual_bounds s hs t (ht t List.mem_cons_self)
    have hb := ih (fun a ha => ht a (List.mem_cons_of_mem _ ha))
    exact ⟨max_le ha.1 hb.1,by change (closedInterval_eventual t).slope+
      (closedIntervals_eventual ts).slope=0; rw [ha.2,hb.2,add_zero]⟩

private def closedCounted_eventual (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) : TranslatedEventuallyAffineTail (translatedCountedTemplate D M u) :=
  closedIntervals_eventual (armModeClassTerms D M (u:ZMod (armConductor D)).val)

private theorem closedCounted_eventual_bounds (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) (hE : closedEntryPresent D M≠true) :
    (closedCounted_eventual D M u).start≤(translatedClosedStart D:ℚ) ∧
      (closedCounted_eventual D M u).slope=0 := by
  have hs := armModeRankSuffix_pos M (hD.2.2.2.2.2 M hM)
  have h := closedIntervals_eventual_bounds (armModeRankSuffix M) hs
    (armModeClassTerms D M (u:ZMod (armConductor D)).val)
    (fun t ht => closedCounted_geometry D hD M hM u hE t ht)
  exact ⟨h.1.trans (closedStart_mode D M hM hs),h.2⟩


private def closedWrapped_eventual (s L : ℚ) (E : GExpr) (hs : 0<s) :
    TranslatedEventuallyAffineTail
      (.choose (closedAtom (s/128) (-1) true) (closedLine L 0) E) where
  start := 1+128/s
  intercept := L
  slope := 0
  compiled := by
    intro P span hP hSpan hStart
    let guard := translatedEventuallyGuard_affine
      (⟨s/128,.constant 1⟩:Coeff) ⟨-1,.constant 1⟩ ⟨0,.constant 1⟩ true
    have hp : 0<s/128 := by positivity
    have hv : guard.value=true := by
      simp [guard,translatedEventuallyGuard_affine,Coeff.eval,ICoeff.eval,hp.le,hp.ne']
    have hgs : guard.start=1+128/s := by
      simp [guard,translatedEventuallyGuard_affine,Coeff.eval,ICoeff.eval,abs_of_pos hp]
    have hg := guard.compiled P span hP hSpan (hgs.symm ▸ hStart)
    rw [hv] at hg
    let hz := (translatedEventuallyAffineTail_affine
      (⟨L,.constant 1⟩:Coeff) ⟨0,.constant 1⟩ ⟨0,.constant 1⟩).leaf P span hP hSpan
      (by
        change 0≤span.lower
        have hzero : (0:ℚ)≤1+128/s := by positivity
        exact hzero.trans hStart)
    simpa [hz,translatedEventuallyAffineTail_affine,translatedTailLeaf_choose,TranslatedEventuallyAffineTail.leaf,Coeff.eval,ICoeff.eval,
      closedLine,closedAtom]
      using (translatedTailLeaf_choose (A:=closedLine L 0) (B:=E)
        (closedAtom (s/128) (-1) true) true hg hz).compiled

private theorem closedNoEntry_noStructured (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (hE : closedEntryPresent D M≠true) :
    closedStructured D=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hs := (closedStructured_iff D).mp h
  have hm : closedModeGuard D M=true := by simp [closedModeGuard,hD.2.2.2.2.2 M hM]
  rcases hs.1 with h | h <;> simp [closedEntryPresent,h,hm] at hE

private theorem closedNoEntry_counted (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) (hE : closedEntryPresent D M≠true) :
    translatedClosedModeTemplate D M u=translatedCountedTemplate D M u := by
  have hs := closedNoEntry_noStructured D hD M hM hE
  simp [translatedClosedModeTemplate,hE,closedPivotLeaves,closedUnitLeaves,closedUnitPresent,hs,closedScalar]

private noncomputable def closedMode_eventual (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) :
    {h : TranslatedEventuallyAffineTail (translatedClosedModeTemplate D M u) //
      h.start≤(translatedClosedStart D:ℚ) ∧ h.slope=0} := by
  have hs := armModeRankSuffix_pos M (hD.2.2.2.2.2 M hM)
  by_cases he : closedEntryPresent D M=true
  · let E := (closedPivotLeaves D M u).foldl GExpr.max
      ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u))
    have hr : translatedClosedModeTemplate D M u=
        .choose (closedAtom (armModeRankSuffix M/128) (-1) true) (closedLine (closedDebit D M) 0) E := by
      simp only [translatedClosedModeTemplate,he,ite_true,E]
    rw [hr]
    exact ⟨closedWrapped_eventual _ _ E hs,closedStart_mode D M hM hs,rfl⟩
  · have hr := closedNoEntry_counted D hD M hM u he
    rw [hr]
    exact ⟨closedCounted_eventual D M u,closedCounted_eventual_bounds D hD M hM u he⟩


private theorem closedStart_one (D : TranslatedArmDesign) :
    (1:ℚ)≤translatedClosedStart D := by
  exact_mod_cast (show 1≤translatedClosedStart D from Nat.le_add_right 1 _)

private noncomputable def closedOffset_eventual (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) :
    {h : TranslatedEventuallyAffineTail (closedModeWithOffset D M u) //
      h.start≤(translatedClosedStart D:ℚ) ∧ h.slope=0} := by
  let a := closedMode_eventual D hD M hM u
  refine ⟨translatedEventuallyAffineTail_add a.val
    (translatedEventuallyAffineTail_affine _ _ _), ?_, ?_⟩
  · exact max_le a.property.1 ((by norm_num : (0:ℚ)≤1).trans (closedStart_one D))
  · simp [translatedEventuallyAffineTail_add,translatedEventuallyAffineTail_affine,Coeff.eval,ICoeff.eval,a.property.2]

private noncomputable def closedMin_eventual {A B : GExpr} (N : ℚ) (hN : 1≤N)
    (a : TranslatedEventuallyAffineTail A) (b : TranslatedEventuallyAffineTail B)
    (ha : a.start≤N ∧ a.slope=0) (hb : b.start≤N ∧ b.slope=0) :
    {h : TranslatedEventuallyAffineTail (.min A B) // h.start≤N ∧ h.slope=0} := by
  refine ⟨translatedEventuallyAffineTail_extreme a b false, ?_, ?_⟩
  · change max (max a.start b.start) (1+|a.slope-b.slope|/|a.intercept-b.intercept|)≤N
    simpa only [ha.2,hb.2,sub_self,abs_zero,zero_div,add_zero] using max_le (max_le ha.1 hb.1) hN
  · simp [translatedEventuallyAffineTail_extreme,ha.2,hb.2]

private noncomputable def closedFold_eventual {α : Type} (xs : List α) (f : α→GExpr)
    (N : ℚ) (hN : 1≤N)
    (hs : ∀a∈xs, {h : TranslatedEventuallyAffineTail (f a) // h.start≤N ∧ h.slope=0})
    (A : GExpr) (a : TranslatedEventuallyAffineTail A) (ha : a.start≤N ∧ a.slope=0) :
    {h : TranslatedEventuallyAffineTail ((xs.map f).foldl GExpr.min A) //
      h.start≤N ∧ h.slope=0} := by
  induction xs generalizing A with
  | nil => exact ⟨a,ha⟩
  | cons x xs ih =>
    let b := hs x List.mem_cons_self
    let c := closedMin_eventual N hN a b.val ha b.property
    exact ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (.min A (f x)) c.val c.property

private noncomputable def closedDecoded_eventual (D : TranslatedArmDesign) (hD : D.Covers)
    (u : ℕ) : {h : TranslatedEventuallyAffineTail (closedDecoded D u) //
      h.start≤(translatedClosedStart D:ℚ) ∧ h.slope=0} := by
  unfold closedDecoded
  cases he : D.modes with
  | nil => exact ⟨translatedEventuallyAffineTail_affine _ _ _,
      (by norm_num : (0:ℚ)≤1).trans (closedStart_one D),by simp [translatedEventuallyAffineTail_affine,Coeff.eval,ICoeff.eval]⟩
  | cons M Ms =>
    let a := closedOffset_eventual D hD M (he.symm ▸ List.mem_cons_self) u
    exact closedFold_eventual Ms (fun N => closedModeWithOffset D N u) _ (closedStart_one D)
      (fun N hN => closedOffset_eventual D hD N (he.symm ▸ List.mem_cons_of_mem _ hN) u)
      _ a.val a.property

private def closedMarker_eventual (N : ℕ) :
    TranslatedEventuallyAffineTail (.choose (translatedPeriodGuard N) closedZero closedZero) where
  start := 0
  intercept := 0
  slope := 0
  compiled := by
    intro P span hP hs hStart
    have hg := TailCompiler.translated_guardSeries_periodGuard P span N hs
    let hz := (translatedEventuallyAffineTail_affine
      (⟨0,.constant 1⟩:Coeff) ⟨0,.constant 1⟩ ⟨0,.constant 1⟩).leaf P span hP hs hStart
    simpa [hz,translatedEventuallyAffineTail_affine,closedLine,closedZero,translatedTailLeaf_choose,TranslatedEventuallyAffineTail.leaf,
      Coeff.eval,ICoeff.eval] using
      (translatedTailLeaf_choose (A:=closedZero) (B:=closedZero) (translatedPeriodGuard N) true hg hz).compiled

private theorem closedMarker_period (N : ℕ) (E : GExpr) :
    TailCompiler.scorePeriod (.add E (.choose (translatedPeriodGuard N) closedZero closedZero))=
      TailCompiler.scorePeriod (translatedPeriodPad N E) := by
  simp [translatedPeriodPad_period,TailCompiler.scorePeriod,closedZero,closedLine,
    translatedPeriodGuard,TailCompiler.guardPeriod,TailCompiler.intPeriod,Nat.lcm_comm]

theorem translatedClosedTemplate_tail_ok
    (D : TranslatedArmDesign) (hD : D.Covers)
    (u : ℕ) (hu : u < armConductor D) (hc : Nat.Coprime u (armConductor D)) :
    GExpr.tailEmit (translatedClosedTemplate D.compile u) (translatedWindow D) ≠ none := by
  unfold translatedClosedTemplate
  rw [translatedDesignOfPoint?_compile D hD]
  let A := closedDecoded D.canonical u
  let N := translatedClosedStart D.canonical
  let E := GExpr.add A (.choose (translatedPeriodGuard N) closedZero closedZero)
  let a := closedDecoded_eventual D.canonical (closedCanonical_covers D hD) u
  let h := translatedEventuallyAffineTail_add a.val (closedMarker_eventual N)
  apply TranslatedTailSeriesCertificate.tail_ok E (translatedWindow D)
  let P := translatedTailPeriod E
  let span := translatedTailSpan E (translatedWindow D)
  have hP : 0<P := by
    dsimp [P,translatedTailPeriod]
    exact_mod_cast (Nat.zero_lt_one.trans_le (le_max_left 1 (TailCompiler.scorePeriod E)))
  have hSpan : span.lower<span.upper := by
    dsimp [span,translatedTailSpan]
    linarith only [hP]
  have hN : (N:ℚ)≤span.lower := by
    have he := closedMarker_period N A
    simpa only [span,translatedTailSpan,translatedTailPeriod,E,he] using
      translatedPeriodPad_start_ge N A (translatedWindow D)
  have hStart : h.start≤span.lower := by
    exact (max_le a.property.1 ((by norm_num : (0:ℚ)≤1).trans
      (closedStart_one D.canonical))).trans hN
  exact (h.leaf P span hP hSpan hStart).seriesCertificate hSpan

#print axioms translatedClosedTemplate_tail_ok

#print axioms translatedClosedTemplate_wfCore
end CatalanCore.Uniform.Content.Generic.UR







