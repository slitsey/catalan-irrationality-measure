module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedPlaneTemplateUniform
public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSupport
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedType
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeCompile
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateComparison
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedPlaneTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.ArmModeIntegral
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity MeasureTheory Set Filter

private theorem uniformCarrierWindowOne (D : TranslatedArmDesign) : 1≤translatedWindow D := by
  unfold translatedWindow
  exact_mod_cast translatedFoldMax_base (D.modes.map fun M => armModePrimeEnd D M) (1:ℕ)

private theorem uniformCarrierPrimeWindow (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M∈D.modes) : (armModePrimeEnd D M:ℚ)≤translatedWindow D := by
  unfold translatedWindow
  exact_mod_cast translatedFoldMax_member (D.modes.map fun N => armModePrimeEnd D N) 1
    (armModePrimeEnd D M) (List.mem_map.mpr ⟨M,hM,rfl⟩)

private theorem uniformCarrierCountedZero (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ)
    (hu : u∈lownerArmUnits D.shifts) (x : ℝ) (hx : (translatedWindow D:ℝ)<x) :
    armModeDensity D M (u:ZMod (armConductor D)) x=0 := by
  letI : NeZero (armConductor D) := ⟨(armConductor_pos D).ne'⟩
  have huLt : u<armConductor D := by
    have hset := List.mem_toFinset.mpr hu
    rw [arm_units_as_set D] at hset
    exact Finset.mem_range.mp (Finset.mem_filter.mp hset).1
  have hv : (u:ZMod (armConductor D)).val=u := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt huLt]
  simp only [armModeDensity,hv,guardedAffineDensity]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
  have hU : (t.upper:ℝ)<x :=
    (Rat.cast_le.mpr ((arm_formula_support D hD M hM u hu t ht).2.trans
      (uniformCarrierPrimeWindow D M hM))).trans_lt hx
  by_cases hlt : t.lower<t.upper
  · simp only [GuardedAffineInterval.density,GuardedCoordinate.physicalWindow,if_pos hlt]
    apply Set.indicator_of_notMem
    intro h
    exact (not_lt_of_ge hU.le) h.2
  · simp only [GuardedAffineInterval.density,if_neg hlt]

private theorem uniformCarrierMaxZero (xs : List GExpr) (x : ℝ)
    (h : ∀ F∈xs, F.cont x≤0) : xs.foldl (fun a F => max a (F.cont x)) 0=0 := by
  induction xs with
  | nil => rfl
  | cons F Fs ih =>
    simp only [List.foldl_cons,max_eq_left (h F List.mem_cons_self)]
    exact ih (fun E hE => h E (List.mem_cons_of_mem _ hE))

private theorem uniformCarrierMinZero (xs : List GExpr) (x : ℝ)
    (h : ∀ F∈xs, F.cont x=0) : xs.foldl (fun a F => min a (F.cont x)) 0=0 := by
  induction xs with
  | nil => rfl
  | cons F Fs ih =>
    simp only [List.foldl_cons,h F List.mem_cons_self,min_self]
    exact ih (fun E hE => h E (List.mem_cons_of_mem _ hE))

private theorem uniformCarrierModeZero (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ)
    (hu : u∈lownerArmUnits D.shifts) (x : ℝ) (hx : (translatedWindow D:ℝ)<x) :
    (translatedClosedModeTemplate D M u).cont x=0 := by
  classical
  have hm := hD.2.2.2.2.2 M hM
  have hs := armModeRankSuffix_pos M hm
  have hsHalf : armModeRankSuffix M≤(1/2:ℚ) := by
    unfold armModeRankSuffix
    have hd : (0:ℚ)<1-M.suffix := by linarith [hm.2.1]
    apply (div_le_iff₀ hd).2
    linarith [hm.2.1]
  have hxOne : (1:ℝ)<x := by
    have h : (1:ℝ)≤(translatedWindow D:ℝ) := by exact_mod_cast uniformCarrierWindowOne D
    exact h.trans_lt hx
  have hxPos : 0<x := lt_trans zero_lt_one hxOne
  have hLow : ((armModeRankSuffix M/128:ℚ):ℝ)<1 := by
    exact_mod_cast (show armModeRankSuffix M/128<1 by linarith)
  have hClamp : ¬(closedAtom (armModeRankSuffix M/128) (-1) true).cont [] x := by
    intro h
    have hlt := (closedUpper_cont (armModeRankSuffix M/128) true [] x).mp h
    change x<((armModeRankSuffix M/128:ℚ):ℝ) at hlt
    linarith
  have hEnd (v : ℕ) : (armHigherSupportEnd D M v:ℝ)<x := by
    have he : armHigherSupportEnd D M v≤translatedWindow D :=
      (armModeClass_domain D M v hm).2.2.trans (uniformCarrierPrimeWindow D M hM)
    exact (Rat.cast_le.mpr he).trans_lt hx
  have hW : ¬(closedWindow D M u).cont [] x := by
    intro h
    exact (not_le_of_gt (hEnd u)) ((closedWindow_cont D M u [] x).mp h).2
  have hL : (closedDebit D M:ℝ)≤0 := by
    have hsR : (0:ℝ)≤(armModeRankSuffix M:ℝ) := (Rat.cast_pos.mpr hs).le
    have hp : 0≤((armHigherOrder D:ℝ)+1)*(1+(armModeRankSuffix M:ℝ)) := by positivity
    simpa only [closedDebit,Rat.cast_neg,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,
      Rat.cast_one,neg_mul] using neg_nonpos.mpr hp
  have huLt : u<armConductor D := by
    have hset := List.mem_toFinset.mpr hu
    rw [arm_units_as_set D] at hset
    exact Finset.mem_range.mp (Finset.mem_filter.mp hset).1
  have hv : (u:ZMod (armConductor D)).val=u := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt huLt]
  have hE : ¬armHigherEntryGuard D M u x := fun h => (not_le_of_gt (hEnd u)) h.2.2.2.2
  have hP : ¬armHigherPolarGuard D M u x := fun h => (not_le_of_gt (hEnd u)) h.2.2.2
  have hI : ¬armHigherImbalanceGuard D M u x := fun h => hP h.1
  have hF : ¬armHigherFoldGuard D M u x := fun h => hP h.1
  have hBase := uniformCarrierCountedZero D hD M hM u hu x hx
  have hDensity : armHigherDensity D M (u:ZMod (armConductor D)) x=0 := by
    simp only [armHigherDensity,hv,if_neg hE,if_neg hP,if_neg hI,if_neg hF,hBase,max_self]
  have hScalar : (closedScalar D M u).cont x=0 :=
    (closedScalar_cont D hD M hM u hu x hxPos).trans hDensity
  have hLeaf (F : GExpr) (hF : F∈closedPivotLeaves D M u) : F.cont x=(closedDebit D M:ℝ) := by
    simp only [closedPivotLeaves] at hF
    split_ifs at hF <;> simp only [List.mem_cons,List.mem_append,List.not_mem_nil,
      or_false,false_or] at hF
    all_goals repeat' (rcases hF with hF | hF)
    all_goals simp [GExpr.cont,GExpr.contAt,Guard.cont,hW,closedLine,Coeff.eval,ICoeff.eval]
  have hLeafU (F : GExpr) (hF : F∈closedUnitLeaves D M u) : F.cont x=(closedDebit D M:ℝ) := by
    simp only [closedUnitLeaves] at hF
    split_ifs at hF <;> simp only [List.mem_cons,List.mem_append,List.not_mem_nil,
      or_false,false_or] at hF
    all_goals repeat' (rcases hF with hF | hF)
    all_goals simp [GExpr.cont,GExpr.contAt,Guard.cont,hW,closedLine,Coeff.eval,ICoeff.eval]
  have hBaseU : ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u)).cont x=0 := by
    change ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u)).contAt [] x=0
    rw [closedMaxFold_cont]
    change (closedUnitLeaves D M u).foldl (fun a F => max a (F.cont x))
      ((closedScalar D M u).cont x)=0
    rw [hScalar]
    exact uniformCarrierMaxZero _ x (fun F hF => (hLeafU F hF).trans_le hL)
  have hMax : ((closedPivotLeaves D M u).foldl GExpr.max
      ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u))).cont x=0 := by
    change ((closedPivotLeaves D M u).foldl GExpr.max
      ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u))).contAt [] x=0
    rw [closedMaxFold_cont]
    change (closedPivotLeaves D M u).foldl (fun a F => max a (F.cont x))
      (((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u)).cont x)=0
    rw [hBaseU]
    exact uniformCarrierMaxZero _ x (fun F hF => (hLeaf F hF).trans_le hL)
  unfold translatedClosedModeTemplate
  split
  · rw [GExpr.cont,GExpr.contAt,if_neg hClamp]
    exact hMax
  · exact hMax

private theorem uniformCarrierTemplateZero (D : TranslatedArmDesign) (hD : D.Covers)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (x : ℝ) (hx : (translatedWindow D:ℝ)<x) :
    (translatedType.template D.compile u).cont x=0 := by
  have hc : D.canonical.Covers := by
    simpa only [TranslatedArmDesign.Covers,translatedCanonical_collectedTerms,finalCanonical_shifts,
      show D.canonical.stride=D.stride from rfl,
      show D.canonical.modes=D.modes from rfl] using hD
  have hw : translatedWindow D.canonical=translatedWindow D := by
    simp only [translatedWindow,show D.canonical.modes=D.modes from rfl,
      armModePrimeEnd,finalCanonical_shifts,translatedCanonical_collectedTerms]
  have hu' : u∈lownerArmUnits D.canonical.shifts := by simpa only [finalCanonical_shifts] using hu
  have hx' : (translatedWindow D.canonical:ℝ)<x := by simpa only [hw] using hx
  have hm (M : TranslatedArmMode) (hM : M∈D.canonical.modes) :
      (closedModeWithOffset D.canonical M u).cont x=0 := by
    simpa only [closedModeWithOffset,GExpr.cont,GExpr.contAt,Coeff.eval,ICoeff.eval,
      Rat.cast_zero,zero_mul,zero_add,add_zero] using uniformCarrierModeZero D.canonical hc M hM u hu' x hx'
  have hd : (closedDecoded D.canonical u).cont x=0 := by
    cases hModes : D.canonical.modes with
    | nil => simp [closedDecoded,hModes,closedZero,closedLine,GExpr.cont,GExpr.contAt,Coeff.eval,ICoeff.eval]
    | cons M Ms =>
      have hMem : M∈D.canonical.modes := by rw [hModes]; exact List.mem_cons_self
      simp only [closedDecoded,hModes,List.map_cons]
      rw [slopeMinFoldCont,hm M hMem]
      apply uniformCarrierMinZero
      intro F hF
      obtain ⟨N,hN,rfl⟩ := List.mem_map.mp hF
      apply hm
      rw [hModes]
      exact List.mem_cons_of_mem _ hN
  change (translatedClosedTemplate D.compile u).cont x=0
  rw [translatedClosedTemplate,translatedDesignOfPoint?_compile D hD]
  simpa only [GExpr.cont,GExpr.contAt,closedZero,closedLine,Coeff.eval,ICoeff.eval,
    Rat.cast_zero,zero_mul,zero_add,add_zero,ite_self] using hd

private theorem uniformCarrierIntegral (D : TranslatedArmDesign) (hD : D.Covers)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) :
    (∫ x in Ioi (0:ℝ), (translatedType.template D.compile u).cont x)=
      ∫ x in Ioo 0 (translatedWindow D:ℝ), (translatedType.template D.compile u).cont x := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  have hX : ∀ᵐ x : ℝ, x≠(translatedWindow D:ℝ) := by
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton (translatedWindow D:ℝ)).ae_notMem volume
  filter_upwards [hX] with x hne
  by_cases hpos : 0<x
  · by_cases hlt : x<(translatedWindow D:ℝ)
    · simp [hpos,hlt]
    · have hgt : (translatedWindow D:ℝ)<x := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      have hz := uniformCarrierTemplateZero D hD u hu x hgt
      simp [hpos,hlt,hz]
  · simp [hpos]

private theorem uniformCarrierValue (D : TranslatedArmDesign) (hD : D.Covers)
    (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor D)
      (translatedType.template D.compile) (translatedType.window D)=some e) :
    translatedPlaneTemplateValue translatedType.template D=e.eval := by
  letI : NeZero (armConductor D) := ⟨(armConductor_pos D).ne'⟩
  have hWF : ∀ u<armConductor D, Nat.Coprime u (armConductor D) →
      (translatedType.template D.compile u).WFCore (translatedWindow D) := translatedType.template_wf D hD
  have he' : classIntegrateC (armConductor D) (translatedType.template D.compile)
      (translatedWindow D)=some e := he
  have hEval := (classIntegrateC_eval (armConductor D) (translatedType.template D.compile) hWF he').1
  rw [arm_sum_units D (fun u => ∫ x in Ioo 0 (translatedWindow D:ℝ),
    (translatedType.template D.compile u).cont x)] at hEval
  unfold translatedPlaneTemplateValue
  have hUnits : (Finset.range (armConductor D)).filter (fun u => Nat.Coprime u (armConductor D))=
      (lownerArmUnits D.shifts).toFinset := by
    simpa only [Nat.coprime_comm] using (arm_units_as_set D).symm
  rw [hUnits,List.sum_toFinset _ (arm_units_nodup D)]
  have hMap : (lownerArmUnits D.shifts).map (fun u => ∫ x in Ioi (0:ℝ), (translatedType.template D.compile u).cont x)=
      (lownerArmUnits D.shifts).map (fun u => ∫ x in Ioo 0 (translatedWindow D:ℝ), (translatedType.template D.compile u).cont x) :=
    List.map_congr_left (fun u hu => uniformCarrierIntegral D hD u hu)
  rw [hMap]
  exact hEval

private theorem uniformCarrierContent (D E : TranslatedArmDesign) (hD : D.Covers) (hE : E.Covers)
    (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor E)
      (translatedType.template E.compile) (translatedType.window E)=some e)
    (hValue : translatedPlaneTemplateValue translatedType.template D=
      translatedPlaneTemplateValue translatedType.template E) :
    ((translatedType.rootValue D e).eval:EReal)≤Filter.liminf (fun k : ℕ =>
      masterIntContent (translatedValuation D (armScale D k))
        (primeWindow (translatedType.window D)⁻¹ (armScale D k)) 0 (armScale D k)) Filter.atTop := by
  have hn := classIntegrateC_success (translatedType.conductor D) (translatedType.template D.compile)
    (translatedType.window D) (translatedType.tail_ok D hD)
  have hex : ∃ ed, classIntegrateC (translatedType.conductor D) (translatedType.template D.compile)
      (translatedType.window D)=some ed := by
    cases h : classIntegrateC (translatedType.conductor D) (translatedType.template D.compile) (translatedType.window D) with
    | none => exact False.elim (hn h)
    | some ed => exact ⟨ed,rfl⟩
  obtain ⟨ed,hed⟩ := hex
  have hEq : ed.eval=e.eval := (uniformCarrierValue D hD ed hed).symm.trans
    (hValue.trans (uniformCarrierValue E hE e he))
  have h := translatedType.root_contentC D hD hed
  have hRate (p : ℕ) : translatedType.specialRate D p=0 := rfl
  simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero] at h
  rw [hEq] at h
  rw [ConstructionType.rootValue_eval]
  simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
  simpa only [translatedLaw] using h

end CatalanCore.Uniform.Content.Generic.UR
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

theorem classDRow18_contentC_uniform (T : ℚ) (hT : T ≠ 0) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (zeta3Pi2PlaneArm 1))
      (translatedType.template (zeta3Pi2PlaneArm 1).compile) (translatedType.window (zeta3Pi2PlaneArm 1))=some e) :
    ((translatedType.rootValue (zeta3Pi2PlaneArm T) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (zeta3Pi2PlaneArm T)
        (armScale (zeta3Pi2PlaneArm T) k))
        (primeWindow (translatedType.window (zeta3Pi2PlaneArm T))⁻¹ (armScale (zeta3Pi2PlaneArm T) k))
        0 (armScale (zeta3Pi2PlaneArm T) k)) Filter.atTop := by
  exact uniformCarrierContent _ _ (plane2Covers T hT) (plane2Covers 1 one_ne_zero) e he
    (zeta3Pi2Plane_closed_template_value_uniform T hT)

theorem classDRow19_contentC_uniform (T : ℚ) (e : ClosedExpr)
    (he : classIntegrateC (translatedType.conductor (zeta3Pi4PlaneArm 1))
      (translatedType.template (zeta3Pi4PlaneArm 1).compile) (translatedType.window (zeta3Pi4PlaneArm 1))=some e) :
    ((translatedType.rootValue (zeta3Pi4PlaneArm T) e).eval : EReal) ≤
      Filter.liminf (fun k : ℕ => masterIntContent (translatedValuation (zeta3Pi4PlaneArm T)
        (armScale (zeta3Pi4PlaneArm T) k))
        (primeWindow (translatedType.window (zeta3Pi4PlaneArm T))⁻¹ (armScale (zeta3Pi4PlaneArm T) k))
        0 (armScale (zeta3Pi4PlaneArm T) k)) Filter.atTop := by
  exact uniformCarrierContent _ _ (plane3Covers T) (plane3Covers 1) e he
    (zeta3Pi4Plane_closed_template_value_uniform T)

#print axioms classDRow18_contentC_uniform
#print axioms classDRow19_contentC_uniform
end CatalanCore.Uniform.ClassD
