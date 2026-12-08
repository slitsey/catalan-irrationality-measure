module

import all CatalanCore.Uniform.Content.Generic.UR.TranslatedPivotNativeFactory
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Machine.SparseChartCorrectness
import all CatalanCore.Uniform.Content.Machine.Integrate
import all CatalanCore.Uniform.Content.Machine.SparseIntegrate
import all CatalanCore.Uniform.Content.Machine.SparseCompile
import all CatalanCore.Uniform.Content.Machine.SparseCompileCorrectness
import all CatalanCore.Uniform.Content.Machine.SparsePivotDispatch

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity MeasureTheory Set Filter
namespace GExpr.PivotDispatch

/- The existing outer scheduler supplies this callback. Its input is the raw
   descriptor plan, before final denominator/header emission. -/
private abbrev ConstructionModeCompiler :=
  TranslatedArmDesign → TranslatedArmMode → ℕ → ConstructionPivotMode → ℚ → ℚ →
    List (HeadCompile.Run Form)

private def ConstructionModeCompiler.Correct (compile : ConstructionModeCompiler) : Prop :=
  ∀ (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (lo hi : ℚ), 0<lo →
    GExpr.ChartCompile.Correct (translatedClosedModeTemplate D M u) [] lo hi
      (compile D M u (constructionPivotMode D M u FloorPool.empty) lo hi)

private def compileConstructionMode (compile : ConstructionModeCompiler)
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (lo hi : ℚ) :
    List (HeadCompile.Run Form) :=
  compile D M u (constructionPivotMode D M u FloorPool.empty) lo hi

private def compileConstructionModes (compile : ConstructionModeCompiler)
    (D : TranslatedArmDesign) (u : ℕ) (lo hi : ℚ) : List TranslatedArmMode → List (HeadCompile.Run Form)
  | [] => HeadCompile.single lo hi ⟨0,0⟩
  | M::Ms => Ms.foldl (fun acc M => HeadCompile.extrema true acc
      (compileConstructionMode compile D M u lo hi)) (compileConstructionMode compile D M u lo hi)

private def compileConstructionPoint (compile : ConstructionModeCompiler)
    (P : PointForm) (u : ℕ) (lo hi : ℚ) : List (HeadCompile.Run Form) :=
  match translatedDesignOfPoint? P with
  | none => HeadCompile.single lo hi ⟨0,0⟩
  | some D => compileConstructionModes compile D u lo hi D.modes

private theorem construction_zero_correct (lo hi : ℚ) :
    GExpr.ChartCompile.Correct closedZero [] lo hi (HeadCompile.single lo hi ⟨0,0⟩) := by
  refine ⟨HeadCompile.single_partition lo hi _,Filter.Eventually.of_forall ?_⟩
  intro x r hr _
  rw [HeadCompile.single_value lo hi (⟨0,0⟩ : Form) r hr]
  simp only [formValue,closedZero,closedLine,GExpr.contAt,Coeff.eval,ICoeff.eval,
    Int.cast_one,zero_mul,zero_add,Rat.cast_zero]

private theorem compileConstructionMode_correct (compile : ConstructionModeCompiler)
    (hc : ConstructionModeCompiler.Correct compile) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (lo hi : ℚ) (hlo : 0<lo) :
    GExpr.ChartCompile.Correct (closedModeWithOffset D M u) [] lo hi
      (compileConstructionMode compile D M u lo hi) := by
  apply GExpr.ChartCompile.correct_congr (translatedClosedModeTemplate D M u) _ [] lo hi _
    (hc D M u lo hi hlo)
  intro x
  simp only [closedModeWithOffset,GExpr.contAt,Coeff.eval,ICoeff.eval,Int.cast_one,
    zero_mul,zero_add,Rat.cast_zero,add_zero]

private theorem compileConstructionModes_fold_correct (compile : ConstructionModeCompiler)
    (hc : ConstructionModeCompiler.Correct compile) (D : TranslatedArmDesign) (u : ℕ) (lo hi : ℚ) (hlo : 0<lo)
    (Ms : List TranslatedArmMode) (E : GExpr) (rs : List (HeadCompile.Run Form))
    (he : GExpr.ChartCompile.Correct E [] lo hi rs) :
    GExpr.ChartCompile.Correct (Ms.foldl (fun acc M => .min acc (closedModeWithOffset D M u)) E)
      [] lo hi (Ms.foldl (fun acc M => HeadCompile.extrema true acc
        (compileConstructionMode compile D M u lo hi)) rs) := by
  induction Ms generalizing E rs with
  | nil => exact he
  | cons M Ms ih =>
      exact ih (.min E (closedModeWithOffset D M u)) _
        (GExpr.ChartCompile.extrema_correct true E (closedModeWithOffset D M u) [] lo hi _ _ he
          (compileConstructionMode_correct compile hc D M u lo hi hlo))

private theorem compileConstructionModes_correct (compile : ConstructionModeCompiler)
    (hc : ConstructionModeCompiler.Correct compile) (D : TranslatedArmDesign) (u : ℕ) (lo hi : ℚ) (hlo : 0<lo) :
    GExpr.ChartCompile.Correct (closedDecoded D u) [] lo hi
      (compileConstructionModes compile D u lo hi D.modes) := by
  cases hm : D.modes with
  | nil => simpa only [closedDecoded,hm,List.map_nil,compileConstructionModes] using construction_zero_correct lo hi
  | cons M Ms =>
      simpa only [closedDecoded,hm,List.map_cons,List.foldl_map,compileConstructionModes] using
        compileConstructionModes_fold_correct compile hc D u lo hi hlo Ms (closedModeWithOffset D M u)
          _ (compileConstructionMode_correct compile hc D M u lo hi hlo)

private theorem compileConstructionPoint_correct (compile : ConstructionModeCompiler)
    (hc : ConstructionModeCompiler.Correct compile) (P : PointForm) (u : ℕ) (lo hi : ℚ) (hlo : 0<lo) :
    GExpr.ChartCompile.Correct (translatedClosedTemplate P u) [] lo hi
      (compileConstructionPoint compile P u lo hi) := by
  cases hd : translatedDesignOfPoint? P with
  | none => simpa only [compileConstructionPoint,translatedClosedTemplate,hd] using construction_zero_correct lo hi
  | some D =>
      simp only [compileConstructionPoint,hd]
      apply GExpr.ChartCompile.correct_congr (closedDecoded D u) _ [] lo hi _
        (compileConstructionModes_correct compile hc D u lo hi hlo)
      intro x
      simp only [translatedClosedTemplate,hd,GExpr.contAt,closedZero,closedLine,Coeff.eval,
        ICoeff.eval,Int.cast_one,zero_mul,zero_add,Rat.cast_zero,ite_self,add_zero]

private def constructionHead (compile : ConstructionModeCompiler) (P : PointForm)
    (u : ℕ) (X U : ℚ) : List GuardedAffineTerm :=
  if 0<U ∧ 1/U<X then (compileConstructionPoint compile P u (1/U) X).map HeadCompile.term else []

private theorem constructionHead_density_eq (compile : ConstructionModeCompiler)
    (hc : ConstructionModeCompiler.Correct compile) (P : PointForm) (u : ℕ) (X U : ℚ) :
    guardedAffineDensity .direct (guardedAffineEmit (1/U) X (constructionHead compile P u X U))
      =ᵐ[volume] guardedAffineDensity .direct
        (guardedAffineEmit (1/U) X ((translatedClosedTemplate P u).compileHead X U)) := by
  by_cases hw : 0<U ∧ 1/U<X
  · have hlo := one_div_pos.mpr hw.1
    have hfast := GExpr.ChartCompile.emission_correct (translatedClosedTemplate P u) [] (1/U) X _
      (compileConstructionPoint_correct compile hc P u (1/U) X hlo)
    have href := HeadCompile.compileAt_emission_ae (translatedClosedTemplate P u) [] (1/U) X hlo
    have hfast' : (fun x => (translatedClosedTemplate P u).contAt [] x)
        =ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit (1/U) X (constructionHead compile P u X U)) := by
      simpa only [constructionHead,if_pos hw] using hfast
    have href' : (fun x => (translatedClosedTemplate P u).contAt [] x)
        =ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
      guardedAffineDensity .direct
        (guardedAffineEmit (1/U) X ((translatedClosedTemplate P u).compileHead X U)) := by
      simpa only [GExpr.compileHead,HeadCompile.Kernel.runs_eq,HeadCompile.runs,if_pos hw] using href
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hfast'.symm.trans href')] with x hx
    by_cases hm : x∈Ioo ((1/U:ℚ):ℝ) (X:ℝ)
    · exact hx hm
    · rw [headDensity_zero_outside (1/U) X _ hm,
        headDensity_zero_outside (1/U) X _ hm]
  · simp only [constructionHead,if_neg hw,GExpr.compileHead,HeadCompile.Kernel.runs,if_neg hw,List.map_nil]
    exact Filter.EventuallyEq.rfl

private theorem constructionHead_value_eq (compile : ConstructionModeCompiler)
    (hc : ConstructionModeCompiler.Correct compile) (P : PointForm) (u : ℕ) (X U : ℚ) :
    guardedAffineValue .direct (guardedAffineEmit (1/U) X (constructionHead compile P u X U))=
      guardedAffineValue .direct
        (guardedAffineEmit (1/U) X ((translatedClosedTemplate P u).compileHead X U)) := by
  have he := integral_congr_ae (constructionHead_density_eq compile hc P u X U)
  rw [guardedAffine_guards_eval .direct (1/U) X (constructionHead compile P u X U) (by intro h; cases h),
    guardedAffine_guards_eval .direct (1/U) X ((translatedClosedTemplate P u).compileHead X U)
      (by intro h; cases h)] at he
  exact_mod_cast he

/- This is a private faster form of the construction type. Its only public
   bridge remains classIntegrateSparseC_eq. The original tail is retained. -/
private def integrateConstruction (compile : ConstructionModeCompiler) (P : PointForm) (u : ℕ) (X : ℚ) :
    Option ClosedExpr :=
  GExpr.integrate (fun _ X U => constructionHead compile P u X U) GExpr.tailEmit
    (translatedClosedTemplate P u) X

private theorem integrateConstruction_eq (compile : ConstructionModeCompiler)
    (hc : ConstructionModeCompiler.Correct compile) (P : PointForm) (u : ℕ) (X : ℚ) :
    integrateConstruction compile P u X=(translatedClosedTemplate P u).integrateSparse X := by
  exact (GExpr.SparseCompile.integrate_ext_head (fun _ X U => constructionHead compile P u X U)
    (translatedClosedTemplate P u) X (fun U => constructionHead_value_eq compile hc P u X U)).trans
    ((translatedClosedTemplate P u).integrateSparse_eq X).symm

private def classIntegrateConstruction (compile : ConstructionModeCompiler) (M : ℕ) (P : PointForm) (X : ℚ) :
    Option ClosedExpr :=
  let us := unitResidues M
  (us.mapM fun u => integrateConstruction compile P u X).map fun es =>
    (ClosedExpr.smul ((us.length:ℚ)⁻¹) (es.foldr ClosedExpr.add ⟨0,[],[],[],[]⟩)).collapseDigammaGrids

private theorem classIntegrateConstruction_eq_sparse (compile : ConstructionModeCompiler)
    (hc : ConstructionModeCompiler.Correct compile) (M : ℕ) (P : PointForm) (X : ℚ) :
    classIntegrateConstruction compile M P X=classIntegrateSparseC M (translatedClosedTemplate P) X := by
  simp only [classIntegrateConstruction,classIntegrateSparseC,integrateConstruction_eq compile hc]

private def pivotBands (lo hi : ℚ) (cuts : List ℚ) : List (HeadCompile.Run Unit) :=
  cuts.foldl (fun bands c => bands.flatMap (HeadCompile.Run.splitOne c))
    (HeadCompile.single lo hi ())

private theorem pivotBands_partition (lo hi : ℚ) (cuts : List ℚ) :
    HeadCompile.Run.Partition lo hi (pivotBands lo hi cuts) := by
  have step (cs : List ℚ) (bs : List (HeadCompile.Run Unit))
      (hp : HeadCompile.Run.Partition lo hi bs) :
      HeadCompile.Run.Partition lo hi
        (cs.foldl (fun bands c => bands.flatMap (HeadCompile.Run.splitOne c)) bs) := by
    induction cs generalizing bs with
    | nil => exact hp
    | cons c cs ih =>
        apply ih
        exact HeadCompile.Run.partition_refine lo hi bs (HeadCompile.Run.splitOne c) hp
          (fun b hb => HeadCompile.Run.splitOne_partition c b (hp.bounds b hb).2.1)
  exact step cuts (HeadCompile.single lo hi ()) (HeadCompile.single_partition lo hi ())

private def pivotBandParts (E : GExpr) (bands : List (HeadCompile.Run Unit)) :
    List (List (HeadCompile.Run Form)) :=
  bands.map fun b => GExpr.SparseCompile.pivotRuns true [] b.lower b.upper E

private theorem pivotBandParts_correct (E : GExpr) (lo hi : ℚ)
    (bands : List (HeadCompile.Run Unit))
    (hp : HeadCompile.Run.Partition lo hi bands)
    (hl : ∀ b∈bands, 0<b.lower) :
    GExpr.ChartCompile.Correct E [] lo hi (pivotBandParts E bands).flatten := by
  have h := outerRefine_correct E [] lo hi bands
    (fun b => GExpr.SparseCompile.pivotRuns true [] b.lower b.upper E) hp
    (fun b hb => GExpr.SparseCompile.pivotRuns_correct E true [] b.lower b.upper (hl b hb))
  simpa only [pivotBandParts,List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq] using h

private theorem chartHead_value_eq (E : GExpr) (X U : ℚ)
    (hw : 0<U ∧ 1/U<X) (rs : List (HeadCompile.Run Form))
    (hs : GExpr.ChartCompile.Correct E [] (1/U) X rs) :
    guardedAffineValue .direct (guardedAffineEmit (1/U) X (rs.map HeadCompile.term)) =
      guardedAffineValue .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
  have hfast := GExpr.ChartCompile.emission_correct E [] (1/U) X rs hs
  have href := HeadCompile.compileAt_emission_ae E [] (1/U) X (one_div_pos.mpr hw.1)
  have href' : (fun x => E.contAt [] x)
      =ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
    simpa only [GExpr.compileHead,HeadCompile.Kernel.runs_eq,HeadCompile.runs,if_pos hw] using href
  have hglobal : guardedAffineDensity .direct (guardedAffineEmit (1/U) X (rs.map HeadCompile.term))
      =ᵐ[volume] guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hfast.symm.trans href')] with x hx
    by_cases hm : x∈Ioo ((1/U:ℚ):ℝ) (X:ℝ)
    · exact hx hm
    · rw [headDensity_zero_outside (1/U) X _ hm,headDensity_zero_outside (1/U) X _ hm]
  have he := integral_congr_ae hglobal
  rw [guardedAffine_guards_eval .direct (1/U) X (rs.map HeadCompile.term) (by intro h; cases h),
    guardedAffine_guards_eval .direct (1/U) X (E.compileHead X U) (by intro h; cases h)] at he
  exact_mod_cast he

private theorem integrateSparse_of_pivotBands (E : GExpr) (X U P : ℚ) (T : List RootTailTerm)
    (bands : List (HeadCompile.Run Unit)) (parts : List (List (HeadCompile.Run Form)))
    (hw : 0<U ∧ 1/U<X) (hp : HeadCompile.Run.Partition (1/U) X bands)
    (hl : ∀ b∈bands, 0<b.lower) (hs : pivotBandParts E bands=parts)
    (ht : E.tailEmit X=some (U,P,T)) (v : ClosedExpr)
    (hv : guardedIntegralValue .direct
      (guardedAffineEmit (1/U) X (parts.flatten.map HeadCompile.term)) P
      (guardedTailEmit U P T)=v) : E.integrateSparse X=some v := by
  have hc := pivotBandParts_correct E (1/U) X bands hp hl
  rw [hs] at hc
  have hh := chartHead_value_eq E X U hw parts.flatten hc
  rw [E.integrateSparse_eq]
  simp only [GExpr.integrate,ht]
  apply congrArg some
  unfold guardedIntegralValue at hv ⊢
  rw [← hh]
  exact hv

#print axioms pivotBandParts_correct
#print axioms integrateSparse_of_pivotBands
#print axioms compileConstructionPoint_correct
#print axioms constructionHead_value_eq
#print axioms integrateConstruction_eq
#print axioms classIntegrateConstruction_eq_sparse

end GExpr.PivotDispatch
end CatalanCore.Uniform.Content.Generic.UR
