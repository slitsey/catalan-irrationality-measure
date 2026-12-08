module

public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Specialize
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateCertificates
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedType
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeIntegral
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateCounted
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Encode
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Specialize
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateCertificates
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateComparison
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateScalarBounds
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
import all CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
import all CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement
import all CatalanCore.Uniform.Content.Generic.UR.GuardedTermsTail
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedType
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeCompile
import all CatalanCore.Uniform.Content.Generic.UR.ArmModeIntegral
import all CatalanCore.Uniform.Content.Generic.UR.ArmCutWindowsRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassCutIndex

/-!
# N7: the plane theorem

`planeGenericTemplate_wfCore`, `planeGenericTemplate_zero_beyond`, and the one-sided comparison of
the generic value with the value of the specialized template at every support-preserving `T`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic

open HOL GuardedDensity MeasureTheory Set

/-! ### The skeleton design has the shifts of the affine design -/

private theorem plane_eraseDups_nodup {α : Type*} [DecidableEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, plane_eraseDups_nodup _⟩
    intro ha
    have h := (List.mem_filter.mp (List.mem_eraseDups.mp ha)).2
    simp at h
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem plane_eraseDups_of_nodup {α : Type} [DecidableEq α] (xs : List α) (h : xs.Nodup) :
    xs.eraseDups = xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hx⟩ := List.nodup_cons.mp h
    have hall : xs.filter (fun b => !b == a) = xs := by
      apply List.filter_eq_self.mpr
      intro b hb
      have hne : a ≠ b := fun he => ha (by simpa only [he] using hb)
      simp [Ne.symm hne]
    rw [List.eraseDups_cons, hall, ih hx]

private theorem plane_filter_key (l : List (ℚ × ℕ × ℚ))
    (hnd : (l.map fun t => (t.1, t.2.1)).Nodup) (t : ℚ × ℕ × ℚ) (ht : t ∈ l) :
    l.filter (fun u => decide (u.1 = t.1 ∧ u.2.1 = t.2.1)) = [t] := by
  induction l with
  | nil => simp at ht
  | cons a ts ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hne (v : ℚ × ℕ × ℚ) (hv : v ∈ ts) : ¬ (v.1 = a.1 ∧ v.2.1 = a.2.1) := by
      intro h
      exact hnd.1 (List.mem_map.mpr ⟨v, hv, by rw [h.1, h.2]⟩)
    rcases List.mem_cons.mp ht with h | ht'
    · have hts : ts.filter (fun v => decide (v.1 = t.1 ∧ v.2.1 = t.2.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v hv
        rw [h]
        simpa using hne v hv
      rw [List.filter_cons_of_pos (by simp [h]), hts, h]
    · have h2 : ¬ (a.1 = t.1 ∧ a.2.1 = t.2.1) := by
        intro hh
        apply hnd.1
        exact List.mem_map.mpr ⟨t, ht', by rw [hh.1, hh.2]⟩
      rw [List.filter_cons_of_neg (by simpa using h2), ih hnd.2 ht']

private theorem plane_collected_of_nodup (D : TranslatedArmDesign)
    (hnd : (D.terms.map fun t => (t.1, t.2.1)).Nodup) (hw : ∀ t ∈ D.terms, t.2.2 ≠ 0) :
    D.collectedTerms = D.terms := by
  unfold TranslatedArmDesign.collectedTerms
  rw [plane_eraseDups_of_nodup _ hnd]
  have hmap : ((D.terms.map fun t => (t.1, t.2.1)).map fun key =>
      (key.1, key.2, D.toCauchy.netCoeff key.1 key.2)) = D.terms := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id D.terms]
    apply List.map_congr_left
    intro t ht
    have h := plane_filter_key D.terms hnd t ht
    simp only [Function.comp_apply, id_eq, CauchyScheme.netCoeff, TranslatedArmDesign.toCauchy]
    rw [h]
    simp
  dsimp only
  rw [hmap]
  exact List.filter_eq_self.mpr (fun t ht => by simpa using hw t ht)

private theorem plane_collectedTerms_nodup (A : TranslatedArmAffineDesign) :
    (A.collectedTerms.map fun t => (t.1, t.2.1)).Nodup := by
  unfold TranslatedArmAffineDesign.collectedTerms
  dsimp only
  have hk := plane_eraseDups_nodup (A.terms.map fun t => (t.1, t.2.1))
  refine hk.sublist ?_
  have h1 := (List.filter_sublist (p := fun t : ℚ × ℕ × (ℚ × ℚ) => t.2.2 != (0, 0))
    (l := ((A.terms.map fun t => (t.1, t.2.1)).eraseDups.map
      fun k => (k.1, k.2, A.netWeight k.1 k.2)))).map (fun t => (t.1, t.2.1))
  have h2 : ((A.terms.map fun t => (t.1, t.2.1)).eraseDups.map
      fun k => (k.1, k.2, A.netWeight k.1 k.2)).map (fun t => (t.1, t.2.1)) =
      (A.terms.map fun t => (t.1, t.2.1)).eraseDups := by
    rw [List.map_map]
    exact List.map_id'' (fun k => rfl) _
  rw [h2] at h1
  exact h1

theorem plane_skeleton_collected (A : TranslatedArmAffineDesign) :
    A.skeleton.collectedTerms = A.skeleton.terms := by
  apply plane_collected_of_nodup
  · have h := plane_collectedTerms_nodup A
    simpa only [TranslatedArmAffineDesign.skeleton, List.map_map, Function.comp_def] using h
  · intro t ht
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    exact one_ne_zero

theorem plane_skeleton_shifts (A : TranslatedArmAffineDesign) : A.skeleton.shifts = A.shifts := by
  unfold TranslatedArmDesign.shifts TranslatedArmAffineDesign.shifts
  rw [plane_skeleton_collected]
  simp only [TranslatedArmAffineDesign.skeleton, List.map_map, Function.comp_def]

/-! ### Well-formedness core -/

private theorem plane_counted_core (A : TranslatedArmAffineDesign) (M : TranslatedArmMode) (u : ℕ)
    (X : ℚ) (hX : 0 < X) : GExprCore (planeGenericCounted A M u) X := by
  unfold planeGenericCounted
  apply GExprCore.sum X hX
  intro E hE
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hE
  exact affineGInterval_core X hX t

private noncomputable def plane_counted_wf (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) (X : ℚ) (hX : 0 < X) : (planeGenericCounted A M u).WFCore X :=
  (plane_counted_core A M u X hX).toWFCore hX (fun n p hn _ => by
    unfold planeGenericCounted
    apply armGSum_scaled _ _ n p hn
    intro E hE
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hE
    exact affineGInterval_scaled t)

private noncomputable def plane_modeOffset_wf (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) (X : ℚ) (hX : 0 < X) :
    (GExpr.add (planeGenericCounted A M u)
      (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩ ⟨-(armHigherDebit A.skeleton M : ℚ), .constant 1⟩)).WFCore X :=
  translatedWFCore_add (plane_counted_wf A M u X hX) (translatedAffine_wfCore _ _ _ X hX)

/-- The generic template is well formed in the skeleton window (design §3.1). -/
noncomputable def planeGenericTemplate_wfCore (A : TranslatedArmAffineDesign) (u : ℕ) :
    (planeGenericTemplate A u).WFCore (translatedWindow A.skeleton) := by
  unfold planeGenericTemplate
  apply translatedWFCore_add
  · cases hm : A.modes with
    | nil =>
      simp only [hm, List.map_nil]
      exact translatedAffine_wfCore _ _ _ _ (translatedWindow_pos _)
    | cons M Ms =>
      simp only [hm, List.map_cons]
      exact closedMinFold_wf Ms
        (fun N => GExpr.add (planeGenericCounted A N u)
          (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩ ⟨-(armHigherDebit A.skeleton N : ℚ), .constant 1⟩))
        _ _ (plane_modeOffset_wf A M u _ (translatedWindow_pos _))
        (fun N _ => plane_modeOffset_wf A N u _ (translatedWindow_pos _))
  · exact closedMarker_wf _ _ (translatedWindow_pos _)

/-! ### Zero beyond a window -/

private theorem plane_minZero (xs : List GExpr) (x : ℝ) (h : ∀ F ∈ xs, F.cont x = 0) :
    xs.foldl (fun a F => min a (F.cont x)) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons F Fs ih =>
    simp only [List.foldl_cons, h F List.mem_cons_self, min_self]
    exact ih (fun E hE => h E (List.mem_cons_of_mem _ hE))

private theorem plane_skeleton_geometry (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) :
    {lownerArmClass A.skeleton M u with terms := []} =
      (PlaneSymbolic.lownerAffineClass A M u).geometry := by
  unfold lownerArmClass PlaneSymbolic.lownerAffineClass
  rw [plane_skeleton_shifts]

private theorem plane_primeEnd_window (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) : (armModePrimeEnd D M : ℚ) ≤ translatedWindow D := by
  unfold translatedWindow
  exact_mod_cast translatedFoldMax_member (D.modes.map fun N => armModePrimeEnd D N) 1
    (armModePrimeEnd D M) (List.mem_map.mpr ⟨M, hM, rfl⟩)

/-- Every term of a generic class lies below the prime end of any design with the same geometry. -/
theorem planeGenericClassTerms_upper_of (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) (D : TranslatedArmDesign)
    (hgeom : {lownerArmClass D M u with terms := []} =
      (PlaneSymbolic.lownerAffineClass A M u).geometry)
    (hMc : M.Covers D.shifts) (t : GuardedAffineInterval)
    (ht : t ∈ (planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u)).getD []) :
    t.upper ≤ (armModePrimeEnd D M : ℚ) := by
  have hdom := armModeClass_domain D M u hMc
  have hlow := armModeClass_lowerEnd_le D M u hMc
  have hUp : (PlaneSymbolic.lownerAffineClass A M u).geometry.upperEnd ≤
      (armModePrimeEnd D M : ℚ) := by
    have h0 := congrArg LownerArmClass.upperEnd hgeom
    have h1 : (lownerArmClass D M u).upperEnd =
        (PlaneSymbolic.lownerAffineClass A M u).geometry.upperEnd := h0
    rw [← h1]
    exact hdom.2.2
  have hLo : (PlaneSymbolic.lownerAffineClass A M u).geometry.lowerEnd ≤
      (armModePrimeEnd D M : ℚ) := by
    have h0 := congrArg LownerArmClass.lowerEnd hgeom
    have h1 : (lownerArmClass D M u).lowerEnd =
        (PlaneSymbolic.lownerAffineClass A M u).geometry.lowerEnd := h0
    rw [← h1]
    exact hlow
  unfold planeGenericClassTerms at ht
  cases htab : planeGenericTable (PlaneSymbolic.lownerAffineClass A M u) with
  | none => simp [htab] at ht
  | some table =>
    simp only [htab, Option.map_some, Option.getD_some] at ht
    unfold planeGenericClassTermsOfTable at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hLo
    · unfold lownerArmIndicesTermsOfTable at ht
      obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
      have hb := lownerLiveIndices_band_bounds _ _ _ _ i hi
      dsimp only at ht
      have := lownerWinningTerms_bounds i.band _ hb.1 t ht
      exact this.2.trans (hb.2.2.2.trans hUp)

private theorem plane_counted_cont (ts : List GuardedAffineInterval) (x : ℝ) :
    (armGSum (ts.map planeGInterval)).cont x = guardedAffineDensity .direct ts x :=
  affineGIntervals_cont ts x

private theorem plane_density_zero (ts : List GuardedAffineInterval) (X : ℝ) (x : ℝ)
    (hts : ∀ t ∈ ts, (t.upper : ℝ) ≤ X) (hx : X < x) : guardedAffineDensity .direct ts x = 0 := by
  simp only [guardedAffineDensity]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  have hU : (t.upper : ℝ) < x := (hts t ht).trans_lt hx
  by_cases hlt : t.lower < t.upper
  · simp only [GuardedAffineInterval.density, GuardedCoordinate.physicalWindow, if_pos hlt]
    apply Set.indicator_of_notMem
    intro h
    exact (not_lt_of_ge hU.le) h.2
  · simp only [GuardedAffineInterval.density, if_neg hlt]

/-- A min over modes of real numbers, `0` for no mode (the shape of the template's mode fold). -/
def planeModeMin (f : TranslatedArmMode → ℝ) : List TranslatedArmMode → ℝ
  | [] => 0
  | M :: Ms => Ms.foldl (fun a N => min a (f N)) (f M)

private theorem plane_foldl_min_mono (f g : TranslatedArmMode → ℝ) (Ms : List TranslatedArmMode)
    (h : ∀ N ∈ Ms, f N ≤ g N) (a b : ℝ) (hab : a ≤ b) :
    Ms.foldl (fun a N => min a (f N)) a ≤ Ms.foldl (fun a N => min a (g N)) b := by
  induction Ms generalizing a b with
  | nil => exact hab
  | cons N Ns ih =>
    simp only [List.foldl_cons]
    exact ih (fun K hK => h K (List.mem_cons_of_mem _ hK)) _ _
      (min_le_min hab (h N List.mem_cons_self))

theorem planeModeMin_mono (f g : TranslatedArmMode → ℝ) (modes : List TranslatedArmMode)
    (h : ∀ M ∈ modes, f M ≤ g M) : planeModeMin f modes ≤ planeModeMin g modes := by
  cases modes with
  | nil => exact le_rfl
  | cons M Ms =>
    exact plane_foldl_min_mono f g Ms (fun N hN => h N (List.mem_cons_of_mem _ hN)) _ _
      (h M List.mem_cons_self)

theorem planeModeMin_zero (f : TranslatedArmMode → ℝ) (modes : List TranslatedArmMode)
    (h : ∀ M ∈ modes, f M = 0) : planeModeMin f modes = 0 := by
  cases modes with
  | nil => rfl
  | cons M Ms =>
    show Ms.foldl (fun a N => min a (f N)) (f M) = 0
    rw [h M List.mem_cons_self]
    have : ∀ (xs : List TranslatedArmMode), (∀ N ∈ xs, f N = 0) →
        xs.foldl (fun a N => min a (f N)) 0 = 0 := by
      intro xs hx
      induction xs with
      | nil => rfl
      | cons N Ns ih =>
        simp only [List.foldl_cons, hx N List.mem_cons_self, min_self]
        exact ih (fun K hK => hx K (List.mem_cons_of_mem _ hK))
    exact this Ms (fun N hN => h N (List.mem_cons_of_mem _ hN))

/-- The continuous form of the generic template: the min over modes of its counted densities. -/
theorem planeGenericTemplate_cont (A : TranslatedArmAffineDesign) (u : ℕ) (x : ℝ) :
    (planeGenericTemplate A u).cont x =
      planeModeMin (fun M => (planeGenericCounted A M u).cont x) A.modes := by
  have hmode (M : TranslatedArmMode) :
      (GExpr.add (planeGenericCounted A M u)
        (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩
          ⟨-(armHigherDebit A.skeleton M : ℚ), .constant 1⟩)).cont x =
        (planeGenericCounted A M u).cont x := by
    simp only [GExpr.cont, GExpr.contAt, Coeff.eval, ICoeff.eval, Rat.cast_zero, zero_mul,
      add_zero]
  have hMarker : (GExpr.choose (translatedPeriodGuard (translatedClosedStart A.skeleton))
      armGZero armGZero).cont x = 0 := by
    simp [GExpr.cont, GExpr.contAt, armGZero, Coeff.eval, ICoeff.eval]
  unfold planeGenericTemplate
  have hAdd : ∀ (E F : GExpr), (GExpr.add E F).cont x = E.cont x + F.cont x := fun E F => rfl
  rw [hAdd, hMarker, add_zero]
  cases hm : A.modes with
  | nil =>
    simp only [hm, List.map_nil, planeModeMin]
    simp [armGZero, GExpr.cont, GExpr.contAt, Coeff.eval, ICoeff.eval]
  | cons M Ms =>
    simp only [hm, List.map_cons, planeModeMin]
    rw [au_minFold_cont]
    simp only [List.foldl_map, hmode]

/-- Beyond a window containing the prime ends of a design with the geometry of `A`, the generic
template vanishes. -/
theorem planeGenericTemplate_zero_beyond_of (A : TranslatedArmAffineDesign) (u : ℕ)
    (D : TranslatedArmDesign) (hmodes : D.modes = A.modes)
    (hgeom : ∀ M ∈ A.modes, {lownerArmClass D M u with terms := []} =
      (PlaneSymbolic.lownerAffineClass A M u).geometry)
    (hMc : ∀ M ∈ A.modes, M.Covers D.shifts) (x : ℝ) (hx : (translatedWindow D : ℝ) < x) :
    (planeGenericTemplate A u).cont x = 0 := by
  rw [planeGenericTemplate_cont]
  apply planeModeMin_zero
  intro M hM
  unfold planeGenericCounted
  rw [plane_counted_cont]
  apply plane_density_zero _ (translatedWindow D : ℝ) x _ hx
  intro t ht
  have h1 := planeGenericClassTerms_upper_of A M u D (hgeom M hM) (hMc M hM) t ht
  have h2 : (armModePrimeEnd D M : ℚ) ≤ translatedWindow D :=
    plane_primeEnd_window D M (by rw [hmodes]; exact hM)
  exact_mod_cast h1.trans h2

/-- Beyond the skeleton window the generic template vanishes (design §3.1). -/
theorem planeGenericTemplate_zero_beyond (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (u : ℕ) (x : ℝ) (hx : (translatedWindow A.skeleton : ℝ) < x) :
    (planeGenericTemplate A u).cont x = 0 :=
  planeGenericTemplate_zero_beyond_of A u A.skeleton rfl
    (fun M _ => plane_skeleton_geometry A M u)
    (fun M hM => by
      rw [plane_skeleton_shifts]
      exact hA.2.2.2.2.2.2 M hM) x hx

/-! ### Integrability of a well-formed expression with an emitted tail -/

theorem plane_gexpr_integrableOn (E : GExpr) {X : ℚ} (h : E.WFCore X) {U P : ℚ}
    {T : List RootTailTerm} (he : GExpr.tailEmit E X = some (U, P, T)) :
    IntegrableOn E.cont (Ioo 0 (X : ℝ)) := by
  obtain ⟨t, hU, hP, hT⟩ := GExpr.tailEmit_tailAE E h he
  have hInt := GExpr.tailEmit_integrable E h he
  subst hU hP hT
  have hUpos : (0 : ℝ) < (t.start : ℝ) := Rat.cast_pos.mpr t.start_pos
  have hHeadAE := GExpr.compileHead_ae E h t.start_pos t.start_ge
  have hHint := (guardedAffine_integrable_eval .direct
    (guardedAffineEmit (1 / t.start) X (E.compileHead X t.start)) (fun _ _ hc => by cases hc)).1
  have hTp := (guardedTailPhysical_integrable_eval t.start t.period
    (guardedTailEmit t.start t.period t.terms) t.start_pos t.period_pos
    (fun _ ht => guardedTailEmit_bounds _ _ _ ht) hInt).1
  have h1 : IntegrableOn E.cont (Ioo 0 (t.start : ℝ)⁻¹) := by
    refine (hTp.integrableOn).congr_fun_ae ?_
    exact t.agrees.symm
  have h2 : IntegrableOn E.cont (Ioo (t.start : ℝ)⁻¹ (X : ℝ)) := by
    refine (hHint.integrableOn).congr_fun_ae ?_
    exact hHeadAE.symm
  have h1' : IntegrableOn E.cont (Ioc 0 (t.start : ℝ)⁻¹) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h1
  refine (h1'.union h2).mono_set ?_
  intro x hx
  by_cases hxu : x ≤ (t.start : ℝ)⁻¹
  · exact Or.inl ⟨hx.1, hxu⟩
  · exact Or.inr ⟨not_le.mp hxu, hx.2⟩

/-! ### Density domination off a finite set of rationals -/

/-- Density form of Lemma D on one index band, assuming the form-wise domination only at the
interior rationals outside a finite set `S` (the cut tie sites). -/
theorem plane_winningTerms_density_dominated (band : LownerIndexBand) (hb : band.Valid)
    (fs gs : List Form) (hfs : fs ≠ []) (S : Finset ℚ)
    (h : ∀ x : ℚ, band.interval.lower.toRat < x → x < band.interval.upper.toRat → x ∉ S →
      ∀ f ∈ fs, ∃ g ∈ gs, f.eval x ≤ g.eval x) :
    ∀ᵐ x : ℝ, guardedAffineDensity .direct (lownerWinningTerms band fs) x ≤
      guardedAffineDensity .direct (lownerWinningTerms band gs) x := by
  have hS : ∀ᵐ x : ℝ, x ∉ (Rat.cast '' (S : Set ℚ) : Set ℝ) :=
    ((S.finite_toSet.image _).countable).ae_notMem volume
  filter_upwards [armWinningTerms_ae band hb fs, armWinningTerms_ae band hb gs, hS] with x h1 h2 hxS
  rw [h1, h2]
  by_cases hx : armBandAt band x
  · rw [if_pos hx, if_pos hx]
    obtain ⟨i, f, hfi, hval, -⟩ := armGMax_first fs hfs x
    have hf : f ∈ fs := List.mem_of_getElem? hfi
    rw [hval]
    have hex : ∃ g ∈ gs, armFormAt f x ≤ armFormAt g x := by
      by_contra hno
      push_neg at hno
      let U : Set ℝ := ({y | (band.interval.lower.toRat : ℝ) < y ∧ y < (band.interval.upper.toRat : ℝ)} ∩
        ⋂ g ∈ {g | g ∈ gs}, {y | armFormAt g y < armFormAt f y}) ∩ (Rat.cast '' (S : Set ℚ) : Set ℝ)ᶜ
      have hUo : IsOpen U := by
        refine ((isOpen_Ioo (a := (band.interval.lower.toRat : ℝ))
          (b := (band.interval.upper.toRat : ℝ))).inter ?_).inter
          ((S.finite_toSet.image _).isClosed.isOpen_compl)
        refine Set.Finite.isOpen_biInter (List.finite_toSet gs) (fun g _ => ?_)
        exact isOpen_lt (by unfold armFormAt; fun_prop) (by unfold armFormAt; fun_prop)
      have hUx : x ∈ U := by
        refine ⟨⟨hx, ?_⟩, hxS⟩
        simp only [Set.mem_iInter, Set.mem_setOf_eq]
        exact fun g hg => hno g hg
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hUo ⟨x, hUx⟩
      obtain ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩ := hq
      have hqS : q ∉ S := fun hmem => hq4 ⟨q, hmem, rfl⟩
      obtain ⟨g, hg, hle⟩ := h q (Rat.cast_lt.mp hq1) (Rat.cast_lt.mp hq2) hqS f hf
      have hlt := Set.mem_iInter₂.mp hq3 g hg
      simp only [Set.mem_setOf_eq] at hlt
      apply absurd hlt
      simp only [armFormAt, not_lt]
      exact_mod_cast hle
    obtain ⟨g, hg, hle⟩ := hex
    have hgne : gs ≠ [] := List.ne_nil_of_mem hg
    obtain ⟨j, gm, hgj, hvalg, hbest⟩ := armGMax_first gs hgne x
    rw [hvalg]
    obtain ⟨j', hj'⟩ := List.getElem?_of_mem hg
    have := hbest j' g hj'
    split_ifs at this <;> linarith
  · rw [if_neg hx, if_neg hx]

/-! ### The specialized design -/

private theorem plane_specialize_simple (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (t : ℚ) (ht : A.PreservesSupport t) :
    (A.specialize t).collectedTerms.all (fun term => term.2.1 == 1) = true := by
  rw [A.collectedTerms_specialize t ht, List.all_map]
  apply List.all_eq_true.mpr
  intro term hm
  exact beq_iff_eq.mpr (hA.2.2.2.1 term hm).2.2

private theorem plane_specialize_order_one (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (t : ℚ) (ht : A.PreservesSupport t) : armHigherOrder (A.specialize t) = 1 := by
  have hSimple := plane_specialize_simple A hA t ht
  have hn := (A.specialize_covers hA t ht).2.1
  have hAll : ∀ term ∈ (A.specialize t).collectedTerms, term.2.1 = 1 := by
    intro term hm
    exact beq_iff_eq.mp (List.all_eq_true.mp hSimple term hm)
  have hFold (xs : List (ℚ × ℕ × ℚ)) (hh : ∀ term ∈ xs, term.2.1 = 1) :
      xs.foldl (fun H term => max H term.2.1) 1 = 1 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.foldl_cons, hh a List.mem_cons_self, max_self]
      exact ih (fun term hm => hh term (List.mem_cons_of_mem _ hm))
  unfold armHigherOrder
  cases he : (A.specialize t).collectedTerms with
  | nil => exact False.elim (hn he)
  | cons a xs =>
    have ha := hAll a (by rw [he]; exact List.mem_cons_self)
    simp only [List.foldl_cons, ha, zero_max]
    exact hFold xs (fun term hm => hAll term (by rw [he]; exact List.mem_cons_of_mem _ hm))

private theorem plane_geometric_data (A : TranslatedArmAffineDesign) (t : ℚ)
    (ht : A.PreservesSupport t) (M : TranslatedArmMode) (u : ℕ) :
    let ar := lownerArmClass (A.specialize t) M u
    let g := (UR.lownerAffineClass A M u).geometry
    ar.sigma = g.sigma ∧ ar.lowerEnd = g.lowerEnd ∧ ar.upperEnd = g.upperEnd ∧ ar.cuts = g.cuts := by
  have h := au_geometry_specialize A t ht M u
  have hs0 := congrArg LownerArmClass.sigma h
  have hh0 := congrArg LownerArmClass.heads h
  have hs : (lownerArmClass (A.specialize t) M u).sigma = (UR.lownerAffineClass A M u).geometry.sigma :=
    hs0
  have hh : (lownerArmClass (A.specialize t) M u).heads = (UR.lownerAffineClass A M u).geometry.heads :=
    hh0
  refine ⟨hs, ?_, ?_, ?_⟩
  · simp only [LownerArmClass.lowerEnd, hs, hh]
  · simp only [LownerArmClass.upperEnd, LownerArmClass.upper, hs, hh]
  · simp only [LownerArmClass.cuts, LownerArmClass.upper, hs, hh]

/-- The class terms of the specialized design, in terms of the affine geometry and the actual
window counts. -/
theorem plane_T_classTerms (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers) (T : ℚ)
    (hT : A.PreservesSupport T) (M : TranslatedArmMode) (u : ℕ) :
    armModeClassTerms (A.specialize T) M u =
      (⟨0, (UR.lownerAffineClass A M u).geometry.lowerEnd,
          -2 * (1 + (UR.lownerAffineClass A M u).geometry.sigma), 0⟩ : GuardedAffineInterval) ::
        (lownerLiveIndices (UR.lownerAffineClass A M u).geometry.lowerEnd
          (UR.lownerAffineClass A M u).geometry.upperEnd
          (UR.lownerAffineClass A M u).geometry.cuts []).flatMap fun i =>
          lownerWinningTerms i.band (lownerArmCandidateForms
            (-2 * (1 + (UR.lownerAffineClass A M u).geometry.sigma))
            (i.groups.windows.map fun w => au_actualCount A M u i w T)) := by
  have h := plane_geometric_data A T hT M u
  simp only [armModeClassTerms, plane_specialize_simple A hA T hT, if_true]
  unfold LownerArmClass.simpleTerms
  dsimp only
  rw [lownerArmIndicesTerms_eq_reference]
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  congr 1
  apply List.flatMap_congr
  intro i _
  unfold lownerArmIndexTerms
  rfl

/-! ### The comparison template -/

/-- The continuous form of the specialized template: the min over modes of its counted densities. -/
theorem plane_closedTemplate_cont (D : TranslatedArmDesign) (hD : D.Covers)
    (hOrder : armHigherOrder D = 1) (u : ℕ) (x : ℝ) :
    (translatedClosedTemplate D.compile u).cont x =
      planeModeMin (fun M => (translatedCountedTemplate D M u).cont x) D.modes := by
  have hmode (M : TranslatedArmMode) :
      (closedModeWithOffset D.canonical M u).cont x = (translatedCountedTemplate D M u).cont x := by
    have h1 : translatedClosedModeTemplate D.canonical M u = translatedCountedTemplate D M u := by
      rw [finalCanonical_mode]
      exact au_mode_simple D hOrder M u
    simp only [closedModeWithOffset, GExpr.cont, GExpr.contAt, Coeff.eval, ICoeff.eval,
      Rat.cast_zero, zero_mul, add_zero]
    have := congrArg (fun G : GExpr => G.cont x) h1
    simpa only [GExpr.cont] using this
  simp only [translatedClosedTemplate, translatedDesignOfPoint?_compile D hD]
  have hAdd : ∀ (E F : GExpr), (GExpr.add E F).cont x = E.cont x + F.cont x := fun E F => rfl
  rw [hAdd]
  have hMarker : (GExpr.choose (translatedPeriodGuard (translatedClosedStart D.canonical))
      closedZero closedZero).cont x = 0 := by
    simp [GExpr.cont, GExpr.contAt, closedZero, closedLine, Coeff.eval, ICoeff.eval]
  rw [hMarker, add_zero]
  unfold closedDecoded
  cases hm : D.canonical.modes with
  | nil =>
    have : D.modes = [] := hm
    simp [this, planeModeMin, closedZero, closedLine, GExpr.cont, GExpr.contAt, Coeff.eval,
      ICoeff.eval]
  | cons M Ms =>
    have hM : D.modes = M :: Ms := hm
    simp only [hm, List.map_cons, hM, planeModeMin]
    rw [au_minFold_cont]
    simp only [List.foldl_map, hmode]

/-! ### Almost-everywhere domination: index, counted class, template -/

private theorem plane_weight_nonneg (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hm : M.Covers D.shifts) (i : LownerFormulaIndex)
    (hi : i ∈ lownerLiveIndices (lownerArmClass D M u).lowerEnd (lownerArmClass D M u).upperEnd
      (lownerArmClass D M u).cuts [])
    (q : ℚ) (hCut : q ∉ armClassCutTieSites (lownerArmClass D M u))
    (hlo : i.band.interval.lower.toRat < q) (hhi : q < i.band.interval.upper.toRat)
    (w : LownerFormulaWindow) (hw : w ∈ i.groups.windows) : 0 ≤ w.weight.eval q := by
  have hBounds := lownerLiveIndices_band_bounds _ _ _ _ i hi
  have hdom := armModeClass_domain D M u hm
  have hq : 0 < q := (hdom.1.trans_le hBounds.2.1).trans hlo
  have hord := scalarLive_ordered D M u hm [] q hq hCut (by simp) i hi ⟨hlo, hhi⟩
  have hWidth := (armCutWindow_endpoints i.groups q w hord hw).2.2.le
  rw [armCutWindow_weight]
  exact div_nonneg (sub_nonneg.mpr hWidth) (by norm_num)

theorem planeGeneric_index_ae (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M ∈ A.modes) (u : ℕ) (i : LownerFormulaIndex)
    (hi : i ∈ planeGenericIndices (PlaneSymbolic.lownerAffineClass A M u))
    (T : ℚ) (hT : A.PreservesSupport T)
    (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)))
    (htable : planeGenericTable (PlaneSymbolic.lownerAffineClass A M u) = some table)
    (debit : ℚ) :
    ∀ᵐ x : ℝ, guardedAffineDensity .direct (lownerWinningTerms i.band (lownerArmCandidateForms debit
        (planeGenericCounts (PlaneSymbolic.lownerAffineClass A M u) table i))) x ≤
      guardedAffineDensity .direct (lownerWinningTerms i.band (lownerArmCandidateForms debit
        (i.groups.windows.map fun w => au_actualCount A M u i w T))) x := by
  have hao : toOldClass (PlaneSymbolic.lownerAffineClass A M u) = UR.lownerAffineClass A M u :=
    lownerAffineClass_eq A M u
  have hF2 := planeGeneric_forall2 A hA M hM u i hi T hT table htable
  have hgeom := plane_geometric_data A T hT M u
  have hi' : i ∈ lownerLiveIndices (lownerArmClass (A.specialize T) M u).lowerEnd
      (lownerArmClass (A.specialize T) M u).upperEnd (lownerArmClass (A.specialize T) M u).cuts [] := by
    rw [hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2, ← hao]
    exact hi
  have hMc : M.Covers (A.specialize T).shifts := by
    rw [A.specialize_shifts T hT]
    exact hA.2.2.2.2.2.2 M hM
  have hb := (lownerLiveIndices_band_bounds _ _ _ _ i hi').1
  apply plane_winningTerms_density_dominated i.band hb _ _ ?_
    (armClassCutTieSites (lownerArmClass (A.specialize T) M u))
  · intro x hlo hhi hxS f hf
    refine lownerArmCandidateForms_dominated debit (planeLineMap (planeSymLevels table) T)
      (planeLineMap_ne _ T) (planeLineMap_zero _ T) _ _ hF2 x ?_ f hf
    intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    exact plane_weight_nonneg (A.specialize T) M u hMc i hi' x hxS hlo hhi w hw
  · obtain ⟨f, hf, -⟩ := lownerArmCandidateForms_first_mem debit
      (planeGenericCounts (PlaneSymbolic.lownerAffineClass A M u) table i)
    exact List.ne_nil_of_mem hf

private theorem plane_density_cons (c : GuardedCoordinate) (a : GuardedAffineInterval)
    (l : List GuardedAffineInterval) (x : ℝ) :
    guardedAffineDensity c (a :: l) x = a.density c x + guardedAffineDensity c l x := by
  simp [guardedAffineDensity]

private theorem plane_density_flatMap {α : Type} (c : GuardedCoordinate) (l : List α)
    (f : α → List GuardedAffineInterval) (x : ℝ) :
    guardedAffineDensity c (l.flatMap f) x = (l.map fun a => guardedAffineDensity c (f a) x).sum := by
  induction l with
  | nil => simp [guardedAffineDensity]
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [guardedAffineDensity, List.map_append, List.sum_append]

theorem planeGeneric_counted_ae (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M ∈ A.modes) (u : ℕ) (T : ℚ) (hT : A.PreservesSupport T)
    (hu : u < armConductor (A.specialize T)) (terms : List GuardedAffineInterval)
    (hterms : planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u) = some terms) :
    ∀ᵐ x : ℝ, (planeGenericCounted A M u).cont x ≤
      (translatedCountedTemplate (A.specialize T) M u).cont x := by
  have hval : (u : ZMod (armConductor (A.specialize T))).val = u := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu]
  have hao : toOldClass (PlaneSymbolic.lownerAffineClass A M u) = UR.lownerAffineClass A M u :=
    lownerAffineClass_eq A M u
  have hterms' := hterms
  unfold planeGenericClassTerms at hterms'
  obtain ⟨table, htable, rfl⟩ := Option.map_eq_some_iff.mp hterms'
  have hall : ∀ᵐ x : ℝ, ∀ i ∈ {i | i ∈ planeGenericIndices (PlaneSymbolic.lownerAffineClass A M u)},
      guardedAffineDensity .direct (lownerWinningTerms i.band (lownerArmCandidateForms
        (-2 * (1 + (PlaneSymbolic.lownerAffineClass A M u).geometry.sigma))
        (planeGenericCounts (PlaneSymbolic.lownerAffineClass A M u) table i))) x ≤
      guardedAffineDensity .direct (lownerWinningTerms i.band (lownerArmCandidateForms
        (-2 * (1 + (PlaneSymbolic.lownerAffineClass A M u).geometry.sigma))
        (i.groups.windows.map fun w => au_actualCount A M u i w T))) x := by
    refine (ae_ball_iff (List.finite_toSet _).countable).mpr (fun i hi => ?_)
    exact planeGeneric_index_ae A hA M hM u i hi T hT table htable _
  filter_upwards [hall] with x hx
  unfold planeGenericCounted
  rw [hterms, Option.getD_some, plane_counted_cont, translatedCountedTemplate_cont]
  unfold armModeDensity
  rw [hval, plane_T_classTerms A hA T hT M u, ← hao]
  unfold planeGenericClassTermsOfTable lownerArmIndicesTermsOfTable
  simp only [plane_density_cons, plane_density_flatMap]
  refine add_le_add le_rfl ?_
  apply List.sum_le_sum
  intro i hi
  exact hx i hi

/-- Almost everywhere in `x`, the generic template is below the specialized template. -/
theorem planeGeneric_template_ae (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) (u : ℕ) (hu : u < armConductor (A.specialize T))
    (hcls : ∀ M ∈ A.modes, ∃ terms,
      planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u) = some terms) :
    ∀ᵐ x : ℝ, (planeGenericTemplate A u).cont x ≤
      (translatedClosedTemplate (A.specialize T).compile u).cont x := by
  have hD : (A.specialize T).Covers := A.specialize_covers hA T hT
  have hOrder := plane_specialize_order_one A hA T hT
  have hmodes : ∀ᵐ x : ℝ, ∀ M ∈ {M | M ∈ A.modes}, (planeGenericCounted A M u).cont x ≤
      (translatedCountedTemplate (A.specialize T) M u).cont x := by
    refine (ae_ball_iff (List.finite_toSet _).countable).mpr (fun M hM => ?_)
    obtain ⟨terms, hterms⟩ := hcls M hM
    exact planeGeneric_counted_ae A hA M hM u T hT hu terms hterms
  filter_upwards [hmodes] with x hx
  rw [planeGenericTemplate_cont, plane_closedTemplate_cont _ hD hOrder]
  exact planeModeMin_mono _ _ _ (fun M hM => hx M hM)

/-! ### Windows -/

private theorem plane_window_eq (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ∀ x, a < x → f x = 0) :
    ∫ x in Ioo 0 a, f x = ∫ x in Ioo 0 b, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
  symm
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right hab)
  intro x hx
  apply hf
  by_contra hxa
  exact hx.2 ⟨hx.1.1, not_lt.mp hxa⟩

private theorem plane_integrableOn_ext (f : ℝ → ℝ) (a b : ℝ) (hf : IntegrableOn f (Ioo 0 a))
    (hz : ∀ x, a < x → f x = 0) : IntegrableOn f (Ioo 0 b) := by
  have h1 : IntegrableOn f (Ioc 0 a) := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hf
  have h2 : IntegrableOn f (Ioi a) := by
    refine (integrableOn_zero (μ := volume)).congr_fun (fun x hx => (hz x hx).symm) measurableSet_Ioi
  refine (h1.union h2).mono_set ?_
  intro x hx
  by_cases hxa : x ≤ a
  · exact Or.inl ⟨hx.1, hxa⟩
  · exact Or.inr (not_le.mp hxa)

private theorem plane_mapM_mem {α β : Type} (f : α → Option β) (l : List α) (rs : List β)
    (h : l.mapM f = some rs) : ∀ a ∈ l, ∃ b, f a = some b := by
  induction l generalizing rs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨b, hb, bs, hbs, rfl⟩ : ∃ b, f a = some b ∧ ∃ bs, as.mapM f = some bs ∧ rs = b :: bs := by
      cases hfa : f a with
      | none => simp [List.mapM_cons, hfa] at h
      | some b =>
        cases hbs : as.mapM f with
        | none => simp [List.mapM_cons, hfa, hbs] at h
        | some bs =>
          simp [List.mapM_cons, hfa, hbs] at h
          exact ⟨b, rfl, bs, rfl, h.symm⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨b, hb⟩
    · exact ih bs hbs c hc

/-- A successful class integration emits a tail for every unit class. -/
private theorem plane_tail_of_classIntegrate (M : ℕ) (E : ℕ → GExpr) (X : ℚ) {v : ClosedExpr}
    (h : classIntegrateC M E X = some v) (u : ℕ) (hu : u < M) (hc : Nat.Coprime u M) :
    ∃ U P T, GExpr.tailEmit (E u) X = some (U, P, T) := by
  unfold classIntegrateC classIntegrate at h
  obtain ⟨es, hes, -⟩ := Option.map_eq_some_iff.mp h
  have hmem : u ∈ unitResidues M := List.mem_filter.mpr ⟨List.mem_range.mpr hu, decide_eq_true hc⟩
  obtain ⟨b, hb⟩ := plane_mapM_mem _ _ _ hes u hmem
  unfold GExpr.integrate at hb
  cases ht : GExpr.tailEmit (E u) X with
  | none => simp [ht] at hb
  | some out =>
    obtain ⟨U, P, T⟩ := out
    exact ⟨U, P, T, rfl⟩

/-! ### The plane theorem -/

/-- **The plane theorem, finite-window form.**  If the generic integration succeeds with value `v`,
then `v` is at most the value `e` of the integrator on the specialized design at every
support-preserving `T`.  No exceptional set, no base point and no zero scan: the proof is the
rank-drop domination of `PlaneSymbolic/Specialize` plus the one-sided integral. -/
theorem translatedAffine_template_integral_ge_symbolic (A : TranslatedArmAffineDesign)
    (hA : A.SimpleCovers) (T : ℚ) (hT : A.PreservesSupport T) {v : ClosedExpr}
    (hv : planeGenericValue A = some v) {e : ClosedExpr}
    (he : classIntegrateC (translatedType.conductor (A.specialize T))
      (translatedType.template (A.specialize T).compile)
      (translatedType.window (A.specialize T)) = some e) :
    v.eval ≤ e.eval := by
  classical
  set D := A.specialize T with hDdef
  have hD : D.Covers := A.specialize_covers hA T hT
  have hShifts : D.shifts = A.shifts := A.specialize_shifts T hT
  have hC : armConductor D = lownerArmConductor A.shifts := by simp only [armConductor, hShifts]
  haveI : NeZero (armConductor D) := ⟨(armConductor_pos D).ne'⟩
  unfold planeGenericValue at hv
  by_cases hcond : (A.modes.all fun M => (lownerArmUnits A.shifts).all fun u =>
      (planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u)).isSome) = true
  swap
  · rw [if_neg hcond] at hv
    cases hv
  rw [if_pos hcond] at hv
  have hv' : classIntegrateC (armConductor D) (planeGenericTemplate A)
      (translatedWindow A.skeleton) = some v := by
    rw [hC]
    exact hv
  have he' : classIntegrateC (armConductor D) (translatedType.template D.compile)
      (translatedWindow D) = some e := he
  have hWFT := translatedType.template_wf D hD
  have hvE := (classIntegrateC_eval (armConductor D) (planeGenericTemplate A)
    (fun u _ _ => planeGenericTemplate_wfCore A u) hv').1
  have heE := (classIntegrateC_eval (armConductor D) (translatedType.template D.compile)
    hWFT he').1
  rw [arm_sum_units D (fun u => ∫ x in Ioo 0 ((translatedWindow A.skeleton : ℚ) : ℝ),
    (planeGenericTemplate A u).cont x)] at hvE
  change ((armConductor D).totient : ℝ)⁻¹ * ∑ r ∈ unitClasses (armConductor D),
    ∫ x in Ioo 0 ((translatedWindow D : ℚ) : ℝ), (translatedType.template D.compile r.val).cont x =
      e.eval at heE
  rw [arm_sum_units D (fun u => ∫ x in Ioo 0 ((translatedWindow D : ℚ) : ℝ),
    (translatedType.template D.compile u).cont x)] at heE
  rw [← hvE, ← heE]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply List.sum_le_sum
  intro u hu
  have hu' := hu
  unfold lownerArmUnits at hu'
  obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu'
  have hu1' : u < armConductor D := List.mem_range.mp hu1
  have hu2' : Nat.Coprime u (armConductor D) := beq_iff_eq.mp hu2
  have hu3 : u ∈ lownerArmUnits A.shifts := by rwa [← hShifts]
  have hcls : ∀ M ∈ A.modes, ∃ terms,
      planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u) = some terms := by
    intro M hM
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcond M hM) u hu3
    cases h : planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u) with
    | none => simp [h] at h1
    | some t => exact ⟨t, rfl⟩
  have hae := planeGeneric_template_ae A hA T hT u hu1' hcls
  have hMc : ∀ M ∈ A.modes, M.Covers D.shifts := by
    intro M hM
    rw [hShifts]
    exact hA.2.2.2.2.2.2 M hM
  have hgeom : ∀ M ∈ A.modes, {lownerArmClass D M u with terms := []} =
      (PlaneSymbolic.lownerAffineClass A M u).geometry := by
    intro M _
    have hg : (UR.lownerAffineClass A M u).geometry =
        (PlaneSymbolic.lownerAffineClass A M u).geometry := by
      rw [← lownerAffineClass_eq A M u]
      rfl
    exact (au_geometry_specialize A T hT M u).trans hg
  have hGz1 : ∀ x : ℝ, ((translatedWindow A.skeleton : ℚ) : ℝ) < x →
      (planeGenericTemplate A u).cont x = 0 := fun x hx =>
    planeGenericTemplate_zero_beyond A hA u x hx
  have hGz2 : ∀ x : ℝ, ((translatedWindow D : ℚ) : ℝ) < x →
      (planeGenericTemplate A u).cont x = 0 := fun x hx =>
    planeGenericTemplate_zero_beyond_of A u D rfl hgeom hMc x hx
  -- integrability of both templates on the specialized window
  obtain ⟨U1, P1, T1, htT⟩ : ∃ U P T, GExpr.tailEmit (translatedType.template D.compile u)
      (translatedWindow D) = some (U, P, T) := by
    have hn := translatedType.tail_ok D hD u hu1' hu2'
    cases h : GExpr.tailEmit (translatedType.template D.compile u) (translatedWindow D) with
    | none => exact absurd h hn
    | some out => exact ⟨out.1, out.2.1, out.2.2, rfl⟩
  have hTI := plane_gexpr_integrableOn _ (hWFT u hu1' hu2') htT
  obtain ⟨U2, P2, T2, htG⟩ := plane_tail_of_classIntegrate _ _ _ hv' u hu1' hu2'
  have hGI0 := plane_gexpr_integrableOn _ (planeGenericTemplate_wfCore A u) htG
  have hGI := plane_integrableOn_ext _ _ ((translatedWindow D : ℚ) : ℝ) hGI0 hGz1
  have hEq : ∫ x in Ioo 0 ((translatedWindow A.skeleton : ℚ) : ℝ), (planeGenericTemplate A u).cont x =
      ∫ x in Ioo 0 ((translatedWindow D : ℚ) : ℝ), (planeGenericTemplate A u).cont x := by
    rcases le_total ((translatedWindow A.skeleton : ℚ) : ℝ) ((translatedWindow D : ℚ) : ℝ) with hle | hle
    · exact plane_window_eq _ _ _ hle hGz1
    · exact (plane_window_eq _ _ _ hle hGz2).symm
  rw [hEq]
  exact setIntegral_mono_ae hGI hTI hae

#print axioms translatedAffine_template_integral_ge_symbolic


/-! ### The tail of the generic template (design §3.1, `_tail_ok`) -/

private theorem plane_generic_geometry (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M ∈ A.modes) (u : ℕ) (t : GuardedAffineInterval)
    (ht : t ∈ (planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u)).getD []) :
    (t.lower = 0 ∧ armModeRankSuffix M ≤ t.upper ∧ t.slope = 0) ∨
      (armModeRankSuffix M ≤ t.lower ∧ t.lower ≤ t.upper) := by
  have hgeom := plane_skeleton_geometry A M u
  have hs : armModeRankSuffix M ≤ (PlaneSymbolic.lownerAffineClass A M u).geometry.lowerEnd := by
    have h1 := scalarClass_lower A.skeleton M u
    have h20 := congrArg LownerArmClass.lowerEnd hgeom
    have h2 : (lownerArmClass A.skeleton M u).lowerEnd =
        (PlaneSymbolic.lownerAffineClass A M u).geometry.lowerEnd := h20
    rw [h2] at h1
    exact h1
  unfold planeGenericClassTerms at ht
  cases htab : planeGenericTable (PlaneSymbolic.lownerAffineClass A M u) with
  | none => simp [htab] at ht
  | some table =>
    simp only [htab, Option.map_some, Option.getD_some] at ht
    unfold planeGenericClassTermsOfTable at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inl ⟨rfl, hs, rfl⟩
    · unfold lownerArmIndicesTermsOfTable at ht
      obtain ⟨i, hi, ht⟩ := List.mem_flatMap.mp ht
      have hb := lownerLiveIndices_band_bounds _ _ _ _ i hi
      dsimp only at ht
      have hBound := lownerWinningTerms_bounds i.band _ hb.1 t ht
      exact Or.inr ⟨hs.trans (hb.2.1.trans hBound.1),
        closedWinningTerms_width i.band hb.1 hb.2.2.1 _ t ht⟩

/-- The decoded (mode-minimum) part of the generic template. -/
def planeGenericDecoded (A : TranslatedArmAffineDesign) (u : ℕ) : GExpr :=
  match A.modes.map (fun M => GExpr.add (planeGenericCounted A M u)
      (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩ ⟨-(armHigherDebit A.skeleton M : ℚ), .constant 1⟩)) with
  | [] => armGZero
  | E :: Es => Es.foldl GExpr.min E

private noncomputable def plane_offset_eventual (A : TranslatedArmAffineDesign)
    (hA : A.SimpleCovers) (M : TranslatedArmMode) (hM : M ∈ A.modes) (u : ℕ) :
    {h : TranslatedEventuallyAffineTail (GExpr.add (planeGenericCounted A M u)
      (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩
        ⟨-(armHigherDebit A.skeleton M : ℚ), .constant 1⟩)) //
      h.start ≤ (translatedClosedStart A.skeleton : ℚ) ∧ h.slope = 0} := by
  have hs := armModeRankSuffix_pos M (hA.2.2.2.2.2.2 M hM)
  have hMc : M.Covers A.skeleton.shifts := by
    rw [plane_skeleton_shifts]
    exact hA.2.2.2.2.2.2 M hM
  have hmodes : M ∈ A.skeleton.modes := hM
  have hb := closedIntervals_eventual_bounds (armModeRankSuffix M) (armModeRankSuffix_pos M hMc)
    ((planeGenericClassTerms (PlaneSymbolic.lownerAffineClass A M u)).getD [])
    (fun t ht => plane_generic_geometry A hA M hM u t ht)
  have hst := closedStart_mode A.skeleton M hmodes (armModeRankSuffix_pos M hMc)
  refine ⟨translatedEventuallyAffineTail_add
    (closedIntervals_eventual ((planeGenericClassTerms
      (PlaneSymbolic.lownerAffineClass A M u)).getD [])) (translatedEventuallyAffineTail_affine _ _ _),
    ?_, ?_⟩
  · exact max_le (hb.1.trans hst) ((by norm_num : (0 : ℚ) ≤ 1).trans (closedStart_one A.skeleton))
  · simp [translatedEventuallyAffineTail_add, translatedEventuallyAffineTail_affine, Coeff.eval,
      ICoeff.eval, hb.2]

private noncomputable def plane_decoded_eventual (A : TranslatedArmAffineDesign)
    (hA : A.SimpleCovers) (u : ℕ) :
    {h : TranslatedEventuallyAffineTail (planeGenericDecoded A u) //
      h.start ≤ (translatedClosedStart A.skeleton : ℚ) ∧ h.slope = 0} := by
  unfold planeGenericDecoded
  cases he : A.modes with
  | nil =>
    exact ⟨translatedEventuallyAffineTail_affine _ _ _,
      (by norm_num : (0 : ℚ) ≤ 1).trans (closedStart_one A.skeleton),
      by simp [translatedEventuallyAffineTail_affine, Coeff.eval, ICoeff.eval]⟩
  | cons M Ms =>
    let a := plane_offset_eventual A hA M (by rw [he]; exact List.mem_cons_self) u
    exact closedFold_eventual Ms
      (fun N => GExpr.add (planeGenericCounted A N u)
        (.affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩ ⟨-(armHigherDebit A.skeleton N : ℚ), .constant 1⟩))
      (translatedClosedStart A.skeleton : ℚ) (closedStart_one A.skeleton)
      (fun N hN => plane_offset_eventual A hA N (by rw [he]; exact List.mem_cons_of_mem _ hN) u)
      _ a.val a.property

/-- The generic template has an emitted tail in the skeleton window. -/
theorem planeGenericTemplate_tail_ok (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (u : ℕ) : GExpr.tailEmit (planeGenericTemplate A u) (translatedWindow A.skeleton) ≠ none := by
  let N := translatedClosedStart A.skeleton
  let E := GExpr.add (planeGenericDecoded A u) (.choose (translatedPeriodGuard N) closedZero closedZero)
  have hE : planeGenericTemplate A u = E := rfl
  rw [hE]
  let a := plane_decoded_eventual A hA u
  let h := translatedEventuallyAffineTail_add a.val (closedMarker_eventual N)
  apply TranslatedTailSeriesCertificate.tail_ok E (translatedWindow A.skeleton)
  let P := translatedTailPeriod E
  let span := translatedTailSpan E (translatedWindow A.skeleton)
  have hP : 0 < P := by
    dsimp [P, translatedTailPeriod]
    exact_mod_cast (Nat.zero_lt_one.trans_le (le_max_left 1 (TailCompiler.scorePeriod E)))
  have hSpan : span.lower < span.upper := by
    dsimp [span, translatedTailSpan]
    linarith only [hP]
  have hN : (N : ℚ) ≤ span.lower := by
    have he := closedMarker_period N (planeGenericDecoded A u)
    simpa only [span, translatedTailSpan, translatedTailPeriod, E, he] using
      translatedPeriodPad_start_ge N (planeGenericDecoded A u) (translatedWindow A.skeleton)
  have hStart : h.start ≤ span.lower := by
    exact (max_le a.property.1 ((by norm_num : (0 : ℚ) ≤ 1).trans
      (closedStart_one A.skeleton))).trans hN
  exact (h.leaf P span hP hSpan hStart).seriesCertificate hSpan

#print axioms planeGenericTemplate_tail_ok

end CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic
