module

public import CatalanCore.Uniform.Content.Generic.UR.ArmGExprContent
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherCandidates
public import CatalanCore.Uniform.Content.Generic.UR.ArmGExprTail
public import CatalanCore.Uniform.Content.Generic.UR.ArmGExprWindowRead
import CatalanCore.Uniform.Content.Generic.UR.ArmCountedFibreSound
import CatalanCore.Uniform.Content.Generic.UR.ArmCountedBoundsOrder
import CatalanCore.Uniform.Content.Generic.UR.ArmModeFibreBounds
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprContent
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprWindowRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprPrimeMatch
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset HOL MeasureTheory Set GaussField

/-- Past the uppermost pole wall, every entry is integral. The physical
span and both native prefixes are controlled by the upper wall alone. -/
private theorem armNative_counted_upper (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hAbove : (lownerArmClass D M (p : ZMod (armConductor D)).val).upperEnd < (p : ℚ) / n)
    (deleted : List ℕ) : 0 ≤ armNativeValuation D M n deleted p := by
  have hp : p.Prime := Fact.out
  let K := GaussK p Unit
  let v := gaussVal p Unit
  let F := armNativeFrame D M n deleted (betaGaussX p)
  have hpv : PAdicVal v p := gaussVal_padicVal p Unit
  have hP : v (p : K) = 1 := by
    rw [hpv.nat p hp.pos, Nat.Prime.multiplicity_self]
    rfl
  obtain ⟨hSpan, hHeight⟩ := armNative_prime_height D M hn hp hLarge
  have hLength := armNative_upper_span D M hD hM hn hAbove
  have hNo (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms)
      (k : ℕ) (hk : k < armModeMoveAt M n t.1 + (n + 2 * armModeSuffixAt M n)) :=
    armNative_upper_no_pole D M hD hM hn hp hLarge hAbove t ht k hk
  have hCentre : 0 ≤ v (betaGaussX p - (armModeOffsetAt D M n : K)) := by
    have h := armNative_centre_integral D M (n := n) (e := 0) hpv hP (betaGaussX_nonneg p)
      (fun t ht => (hHeight t ht).2.2.1) (by
        intro t ht k hk
        have hUnit := lownerShiftUnit hpv t.1 (hHeight t ht).2.1 k (hNo t ht k (by omega))
        exact ⟨0, Or.inr (by simp [hUnit]), by simp⟩)
    simpa only [pow_zero, one_mul] using h
  have hNormCentre : 0 ≤ v ((p : K) ^ (0 + 1 : ℕ) * (betaGaussX p - (armModeOffsetAt D M n : K))) := by
    simpa only [Nat.zero_add, pow_one, AddValuation.map_mul, hP] using
      (add_nonneg (by decide : (0 : WithTop ℤ) ≤ 1) hCentre)
  obtain ⟨_, hPol, _⟩ := armNative_polar D M hp hpv hP (d := 0) (betaGaussX p) deleted
    hNormCentre (fun t ht => (hHeight t ht).2.2.1) (fun t ht => (hHeight t ht).2.1) hSpan
    (fun t ht k hk => (hHeight t ht).2.2.2 k hk.le)
    (fun t ht k hk hPole => (hNo t ht (k + armModeMoveAt M n t.1) (by omega) hPole).elim)
  have hf (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ v (F.f t) := by
    simpa only [pow_zero, one_mul] using hPol.1 t ht
  have hNode (t : ℤ) (ht : t ∈ F.nodes) :
      0 ≤ t ∧ t < ((n + 2 * armModeSuffixAt M n : ℕ) : ℤ) :=
    lownerLambda_node_bounds (RatData.ofTerms (armModeTermsAt D M n))
      (betaGaussX p - (armModeOffsetAt D M n : K)) n (armModeSuffixAt M n) deleted ht
  rw [armNativeValuation, dif_pos hp]
  change 0 ≤ v F.lowner.det
  apply v_det_nonneg
  intro i j
  have hI := F.xs_mem_nodes i
  have hJ := F.ys_mem_nodes j
  by_cases he : F.xs i = F.ys j
  · rw [CauchyFrame.lowner_apply_diag _ _ _ he]
    obtain ⟨ht0, ht1⟩ := hNode _ hI
    rw [← Int.toNat_of_nonneg ht0]
    exact armNative_early_diagonal D M hn hLarge deleted _ hCentre (by
      intro t ht k hk
      exact hNo t ht (k + armModeMoveAt M n t.1) (by omega))
  · have hGap : |F.ys j - F.xs i| < (p : ℤ) := by
      have hSpanZ : ((n + 2 * armModeSuffixAt M n : ℕ) : ℤ) < p := by exact_mod_cast hLength
      have hi := hNode _ hI
      have hj := hNode _ hJ
      rw [abs_lt]
      constructor <;> omega
    have hUnit := lownerIntVal_zero hpv (F.ys j - F.xs i) fun hDiv =>
      he (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hDiv hGap)).symm
    rw [CauchyFrame.lowner_apply_ne _ _ _ he, AddValuation.map_mul, AddValuation.map_inv,
      hUnit, neg_zero, zero_add]
    exact v.map_le_sub (hf _ hJ) (hf _ hI)

#print axioms armNative_counted_upper

private def armModeFixedFormulaSites (D : TranslatedArmDesign) (M : TranslatedArmMode) : Finset ℚ :=
  (Finset.range (armConductor D)).biUnion fun u =>
    let a := lownerArmClass D M u
    armSimpleFormulaTieSites a ∪ armClassCutTieSites a

private def armModeFixedHigherSites (D : TranslatedArmDesign) (M : TranslatedArmMode) : Finset ℚ :=
  (Finset.range (armConductor D)).biUnion fun u =>
    let a := lownerArmClass D M u
    armHigherFormulaTieSites a ∪ armClassCutTieSites a

private theorem armHigher_test_site (a : LownerArmClass) (g : RootAtom)
    (hg : g ∈ armHigherTests a) : armMatchSite g ∈ armHigherFormulaTieSites a := by
  apply List.mem_toFinset.mpr
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨g, List.mem_append_left _ hg, rfl⟩

private theorem armSignedTest_matchSite (g : RootAtom) (b : Bool) :
    armMatchSite (armSignedTest g b) = armMatchSite g := by
  cases b <;> simp [armSignedTest, armMatchSite, lownerOppositeGuard, div_neg, neg_div]

private theorem armZip_mask {α β : Type*} (xs : List α) (f : α → β) :
    xs.zip (xs.map f) = xs.map (fun x => (x, f x)) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp [ih]

private theorem armClass_phase_pos (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (head : LownerArmHead) (hh : head ∈ (lownerArmClass D M u).heads) : 0 < head.phase := by
  obtain ⟨_, hp, _⟩ := armClass_head_data D M u head hh
  rw [hp]
  exact div_pos (by exact_mod_cast (lownerLambdaPoleIndex_bounds head.shift u).1)
    (by exact_mod_cast head.shift.den_pos)

private theorem armHigher_head_wall_off (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hSites : x ∉ armHigherFormulaTieSites (lownerArmClass D M u))
    (head : LownerArmHead) (hh : head ∈ (lownerArmClass D M u).heads) :
    (head.phase : ℝ) * (x : ℝ) - head.move ≠ ((lownerArmClass D M u).upper : ℝ) := by
  let a := lownerArmClass D M u
  let g : LownerPoleHead := ⟨head.label, head.phase, head.move⟩
  have hg : g.reachTest a.upper ∈ armHigherTests a :=
    List.mem_map.mpr ⟨g, List.mem_map.mpr ⟨head, hh, rfl⟩, rfl⟩
  have hSite := armHigher_test_site a _ hg
  intro he
  apply hSites
  have hPhase : (0 : ℝ) < head.phase := Rat.cast_pos.mpr (armClass_phase_pos D M u head hh)
  have hx : x = armMatchSite (g.reachTest a.upper) := by
    apply Rat.cast_injective (α := ℝ)
    change (x : ℝ) = ((-(a.upper + head.move) / -head.phase : ℚ) : ℝ)
    rw [neg_div_neg_eq, Rat.cast_div, Rat.cast_add, eq_div_iff hPhase.ne']
    linarith only [he, mul_comm (x : ℝ) (head.phase : ℝ)]
  exact hx.symm ▸ hSite

private theorem armHigher_reached_exists (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (x : ℚ) (hx : 0 < x) (hHi : x < (lownerArmClass D M u).upperEnd) :
    ∃ head ∈ (lownerArmClass D M u).heads,
      (⟨head.label, head.phase, head.move⟩ : LownerPoleHead).reaches
        (lownerArmClass D M u).upper (x : ℝ) := by
  let a := lownerArmClass D M u
  by_contra! hNo
  apply hHi.not_ge
  change a.heads.foldl (fun hi h => max hi ((a.upper + h.move) / h.phase)) 0 ≤ x
  apply max_foldl_le _ _ _ _ hx.le
  intro head hh
  apply (div_le_iff₀ (armClass_phase_pos D M u head hh)).mpr
  have hNo' := not_lt.mp (hNo head hh)
  change (a.upper : ℝ) ≤ (head.phase : ℝ) * (x : ℝ) - head.move at hNo'
  have hhR : ((a.upper + head.move : ℚ) : ℝ) ≤ ((x * head.phase : ℚ) : ℝ) := by
    push_cast
    linarith only [hNo', mul_comm (x : ℝ) (head.phase : ℝ)]
  exact Rat.cast_le.mp hhR

private theorem armHigher_reached_pos (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (u : ℕ) (x : ℚ) (reached : List ℕ)
    (hReach : ∀ head ∈ (lownerArmClass D M u).heads,
      (⟨head.label, head.phase, head.move⟩ : LownerPoleHead).reaches
        (lownerArmClass D M u).upper (x : ℝ) → head.label ∈ reached)
    (hExists : ∃ head ∈ (lownerArmClass D M u).heads,
      (⟨head.label, head.phase, head.move⟩ : LownerPoleHead).reaches
        (lownerArmClass D M u).upper (x : ℝ)) :
    0 < lownerReachedDepth (lownerArmClass D M u).terms reached := by
  obtain ⟨head, hh, hp⟩ := hExists
  obtain ⟨hMem, hPhase, hMove⟩ := armClass_head_data D M u head hh
  obtain ⟨t, ht, he⟩ := (mem_arm_shifts_iff D head.shift).mp hMem
  obtain ⟨head', hh', he', hTerm⟩ := armClass_collected_source D M u t ht
  obtain ⟨_, hPhase', hMove'⟩ := armClass_head_data D M u head' hh'
  have hLabel : head'.label ∈ reached := by
    apply hReach head' hh'
    simpa only [LownerPoleHead.reaches, hPhase', hMove', he', he, ← hPhase, ← hMove] using hp
  have hDepth := (lownerReachedDepth_le_iff _ _ _).mp le_rfl _ hTerm hLabel
  exact lt_of_lt_of_le (hD.2.2.2.1 t ht).2.2.1 hDepth

private theorem armSimple_window_parities (a : LownerArmClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (level : ArmCountedLevel) (n : ℕ) :
    (∑ b : Fin 2, armFibreCandidateCount (armCountedWindowFibre a i w (b.val + n)) level) =
      armFibreCandidateCount (armCountedWindowFibre a i w 0) level +
      armFibreCandidateCount (armCountedWindowFibre a i w 1) level := by
  have hp (b k : ℕ) (h : (b + n) % 2 = k % 2) := armCountedWindowFibre_parity a i w h
  rw [Fin.sum_univ_two]
  change armFibreCandidateCount (armCountedWindowFibre a i w (0 + n)) level +
    armFibreCandidateCount (armCountedWindowFibre a i w (1 + n)) level = _
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [hp 0 0 (by simpa using h), hp 1 1 (by rw [Nat.add_mod, h])]
  · rw [hp 0 1 (by simpa using h), hp 1 0 (by rw [Nat.add_mod, h]), Nat.add_comm]

private theorem armCountedLayerForm_scaled (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u n : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0 < x) (i : LownerFormulaIndex)
    (hi : ArmClassCutRead (lownerArmClass D M u) x i) (level : ArmCountedLevel) :
    let a := lownerArmClass D M u
    (n : ℝ) * ((armCountedLayerForm a i level).eval x : ℝ) =
      (∑ k : Fin i.groups.windows.length × Fin 2,
        ((n : ℝ) * (i.groups.windows[k.1.val].weight.eval x : ℝ)) *
          (armFibreCandidateCount (armCountedWindowFibre a i i.groups.windows[k.1.val]
            (k.2.val + n)) level : ℝ)) - 2 * (1 + (a.sigma : ℝ)) * (n : ℝ) := by
  dsimp only
  let a := lownerArmClass D M u
  rw [armCountedLayerForm_eval, Rat.cast_add, Rat.cast_list_sum, Fintype.sum_prod_type]
  simp only [armIndexWindowCounts, List.map_map]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, mul_add, Finset.mul_sum]
  simp only [Function.comp_apply]
  have hSum : (∑ j : Fin i.groups.windows.length,
      (n : ℝ) * ((((armCountedLayerWeight level
        (armCountedWindowCount i i.groups.windows[j.val] a.periods (a.heads.map LownerArmHead.label)
          a.prefixes) : ℚ) * (armCountedWindowCount i i.groups.windows[j.val] a.periods
          (a.heads.map LownerArmHead.label) a.prefixes).weight.eval x) : ℚ) : ℝ)) =
      ∑ j : Fin i.groups.windows.length, ∑ b : Fin 2,
        ((n : ℝ) * (i.groups.windows[j.val].weight.eval x : ℝ)) *
          (armFibreCandidateCount (armCountedWindowFibre a i i.groups.windows[j.val]
            (b.val + n)) level : ℝ) := by
    apply Finset.sum_congr rfl
    intro j _
    let w := i.groups.windows[j.val]
    have hw : w ∈ i.groups.windows := List.getElem_mem _
    have hB := armClass_counted_bounds_mono D M u x hM hx hi hw
    have hWeight : (armCountedWindowCount i w a.periods (a.heads.map LownerArmHead.label)
        a.prefixes).weight = w.weight := by
      rw [armCountedWindow_count_eq _ _ _ _ _ hB]
    change (n : ℝ) * (((armCountedLayerWeight level (armCountedWindowCount i w a.periods
        (a.heads.map LownerArmHead.label) a.prefixes) : ℚ) *
      (armCountedWindowCount i w a.periods (a.heads.map LownerArmHead.label)
        a.prefixes).weight.eval x : ℚ) : ℝ) =
      ∑ b : Fin 2, ((n : ℝ) * (w.weight.eval x : ℝ)) *
        (armFibreCandidateCount (armCountedWindowFibre a i w (b.val + n)) level : ℝ)
    simp only [Rat.cast_mul, Rat.cast_natCast]
    rw [hWeight, armCountedLayerWeight_fibres a i w level hB, ← armSimple_window_parities a i w level n]
    rw [Nat.cast_sum, ← Finset.mul_sum]
    ring
  dsimp only [a] at hSum
  rw [hSum]
  push_cast
  ring

private def armSimpleCountedIndices (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List (ℕ × LownerFormulaIndex) :=
  (List.range (armConductor D)).flatMap fun u =>
    let a := lownerArmClass D M u
    (lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []).map fun i => (u, i)

private def armSimpleCountedCap (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  ((armSimpleCountedIndices D M).map fun (_, i) => armCountedIndexCap i).foldr max 0

private def armSimpleCountedError (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  ((armSimpleCountedIndices D M).map fun (_, i) =>
    armClassWindowError D i (armSimpleCountedCap D M)).foldr max 0

/-- The counted candidate's explicit strip/deletion debit, including one
unit for rounding the real score down to an integer. -/
def armCountedDebit (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  max (armSimpleCountedError D M) (armReachedCountedError D M) + 1

private theorem armModeSimpleBounds_explicit (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    ∃ H : ℕ, ArmModeFibreBounds D M H (armSimpleCountedCap D M)
      (armSimpleCountedError D M) := by
  obtain ⟨H, B, C, hb⟩ := armModeFibreBounds_exists D M
  refine ⟨H, hb.prime_two, hb.entryHeight, hb.periods, ?_⟩
  intro u hu
  dsimp only
  intro i hi
  have hI : (u, i) ∈ armSimpleCountedIndices D M :=
    List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
  refine ⟨HOL.le_foldr_max (List.mem_map.mpr ⟨(u, i), hI, rfl⟩), ?_⟩
  intro w hw
  refine ⟨((hb.all u hu i hi).2 w hw).1, ?_⟩
  intro b level hl
  refine ⟨(((hb.all u hu i hi).2 w hw).2 b level hl).1, ?_⟩
  change armFibreCandidateCount
    (armCountedWindowFibreOf i w (lownerArmClass D M u).periods
      ((lownerArmClass D M u).heads.map LownerArmHead.label) (lownerArmClass D M u).prefixes b)
    level ≤ armSimpleCountedCap D M
  exact (armCountedWindowFibreOf_le_cap _ w _ _ _ b level hw).trans
    (HOL.le_foldr_max (List.mem_map.mpr ⟨(u, i), hI, rfl⟩))

private theorem armGExpr_simple_prime_read (D : TranslatedArmDesign) (hD : D.Covers)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) :
    ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧ C = (armSimpleCountedError D M : ℝ) ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        0 < n → L * (n : ℝ) < (p : ℝ) ^ 2 → p ∉ armFormulaBad D M 0 n →
        (armGExpr D M (p : ZMod (armConductor D)).val).disc n p =
          (n : ℝ) * armModeDensity D M (p : ZMod (armConductor D)) ((p : ℝ) / n) ∧
        ∀ deleted : List ℕ, deleted.length ≤ D.depth →
          (⌊(armGExpr D M (p : ZMod (armConductor D)).val).disc n p - C⌋ : WithTop ℤ) ≤
            armNativeValuation D M n deleted p := by
  obtain ⟨H, hb⟩ := armModeSimpleBounds_explicit D M
  let B := armSimpleCountedCap D M
  let C := armSimpleCountedError D M
  obtain ⟨S, hS, hs⟩ := armPrime_avoids_fixed_sites (armModeFixedFormulaSites D M)
  refine ⟨(max (H ^ 2) S : ℕ), (C : ℝ), by exact_mod_cast hS.trans_le (le_max_right (H ^ 2) S),
    by positivity, rfl, ?_⟩
  intro k p hp
  dsimp only
  intro hn hLarge hBad
  let n := armScale D k
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  have hBig : max (H ^ 2) S * n < p ^ 2 := by exact_mod_cast hLarge
  have hCut : H ^ 2 * n < p ^ 2 := (Nat.mul_le_mul_right n (le_max_left _ _)).trans_lt hBig
  obtain ⟨hTwo, hEntry, hHp⟩ := armModeFibreBounds_at_prime D M hb hn hCut
  have hOdd : p % 2 = 1 := (Nat.odd_iff).mp (hp.out.odd_of_ne_two hTwo.ne')
  have hx : 0 < x := div_pos (by exact_mod_cast hp.out.pos) (by exact_mod_cast hn)
  have hxR : (x : ℝ) = (p : ℝ) / n := by simp [x]
  have hM' : M.Covers D.shifts := hD.2.2.2.2.2 M hM
  have hu : u < armConductor D := by
    letI : NeZero (armConductor D) := ⟨(armConductor_pos D).ne'⟩
    exact ZMod.val_lt _
  have hFixed : x ∉ armModeFixedFormulaSites D M :=
    hs hn hp.out (armFormula_rank_not_dvd D M hn hp.out hBad)
      ((Nat.mul_le_mul_right n (le_max_right _ _)).trans_lt hBig)
  have hUnion : x ∉ armSimpleFormulaTieSites a ∪ armClassCutTieSites a := fun h =>
    hFixed (Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, h⟩)
  have hTies : x ∉ armSimpleFormulaTieSites a := fun h => hUnion (Finset.mem_union_left _ h)
  have hCuts : x ∉ armClassCutTieSites a := fun h => hUnion (Finset.mem_union_right _ h)
  have hOff (q : ℚ) (hq : q ∈ armSimpleFormulaTieSites a) : (x : ℝ) ≠ (q : ℝ) := by
    intro he
    have he' : x = q := by exact_mod_cast he
    exact hTies (he'.symm ▸ hq)
  have hDisc : (armGExpr D M u).disc n p = (n : ℝ) * (armGExpr D M u).cont (x : ℝ) := by
    rw [hxR, armGExpr_disc_eq _ _ _ _ _ hn]
  refine ⟨?_, ?_⟩
  · rw [hDisc, armGExpr_simple_matches_sites D M u hSimple _ (by exact_mod_cast hx) hOff, hxR]
    rfl
  · intro deleted hdel
    have hOrder (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) : t.2.1 = 1 :=
      beq_iff_eq.mp (List.all_eq_true.mp hSimple t ht)
    change (⌊(armGExpr D M u).disc n p - (C : ℝ)⌋ : WithTop ℤ) ≤ _
    rw [hDisc]
    have hLoNe : x ≠ a.lowerEnd := by
      intro he
      apply hTies
      rw [he]
      exact List.mem_toFinset.mpr List.mem_cons_self
    have hHiNe : x ≠ a.upperEnd := by
      intro he
      apply hTies
      rw [he]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases hLo : x < a.lowerEnd
    · rw [armGExpr_simple_low_value D M u hSimple x hx hTies hLo]
      have hSigma : a.sigma = armModeRankSuffix M := by
        change (lownerArmClass D M u).sigma = _
        rw [lownerArmClass]
        rfl
      rw [hSigma, mul_comm (n : ℝ)]
      exact (WithTop.coe_le_coe.mpr (Int.floor_mono (sub_le_self _ (by positivity)))).trans
        (armNative_simple_low D M hn hM' hEntry (fun t ht => (hOrder t ht).le) deleted)
    · have hAbove : a.lowerEnd < x := lt_of_le_of_ne (le_of_not_gt hLo) hLoNe.symm
      by_cases hHi : x < a.upperEnd
      · obtain ⟨i, hi⟩ := armClassCutRead_at D M u x hM' hAbove hHi hCuts
        obtain ⟨level, hl, hValue⟩ := armGExpr_simple_body_value D M u hSimple x hx i hTies hi
        have hAll := hb.all u hu i hi.live
        have hPeriod := (hb.periods u hu).trans hHp
        have hLimit w (hw : w ∈ i.groups.windows) (b : ℕ) (_ : b < 2) :
            armFibreClassHeight (armCountedWindowFibre a i w (b + n)) level < p ∧
              armFibreCandidateCount (armCountedWindowFibre a i w (b + n)) level ≤ B :=
          let hh := (hAll.2 w hw).2 (b + n) level hl
          ⟨hh.1.trans hHp, hh.2⟩
        have hDen w (hw : w ∈ i.groups.windows) j (hj : j < a.periods) :
            let d := armCountedWindowDigit i w a.periods a.prefixes j
            ¬ p ∣ d.value.den ∧ ¬ p ∣ d.derivative.den := by
          dsimp only
          let d := armCountedWindowDigit i w a.periods a.prefixes j
          have hh := (hAll.2 w hw).1 j hj
          exact ⟨fun hd => ((hh.1.trans hHp).not_ge (Nat.le_of_dvd d.value.den_pos hd)),
            fun hd => ((hh.2.trans hHp).not_ge (Nat.le_of_dvd d.derivative.den_pos hd))⟩
        have hNative := armClass_native_weighted_read D M hD hM hn hOdd hEntry hOrder
          i deleted hdel level B hi hAbove hPeriod hLimit hDen
        rw [hValue, armCountedLayerForm_scaled D M u n x hM' hx i hi level]
        exact (WithTop.coe_le_coe.mpr (Int.floor_mono
          (sub_le_sub_left (by exact_mod_cast hAll.1) _))).trans hNative
      · have hUpper : max a.lowerEnd a.upperEnd < x :=
          max_lt hAbove (lt_of_le_of_ne (le_of_not_gt hHi) hHiNe.symm)
        rw [armGExpr_simple_upper_value D M u hSimple x hx hTies hUpper, mul_zero]
        have hSub : (0 : ℝ) - (C : ℝ) ≤ 0 := sub_nonpos.mpr (by positivity)
        have hh : (⌊(0 : ℝ) - C⌋ : ℤ) ≤ 0 := by
          simpa only [Int.floor_zero] using Int.floor_mono hSub
        exact (WithTop.coe_le_coe.mpr hh).trans (armNative_upper_integral D M hD hM hn hEntry hUpper deleted)

set_option maxHeartbeats 1600000 in
private theorem armGExpr_higher_middle_native (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    (hHigher : D.collectedTerms.all (fun t => t.2.1 == 1) = false)
    {H B C n p : ℕ} [Fact p.Prime] (hb : ArmModeReachedBounds D M H B C)
    (hn : 0 < n) (hOdd : p % 2 = 1) (hEntry : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hHp : H < p) (deleted : List ℕ) (hDel : deleted.length ≤ D.depth) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x := (p : ℚ) / n
    a.lowerEnd < x → x < a.upperEnd → x ∉ armHigherFormulaTieSites a →
    x ∉ armClassCutTieSites a →
    (⌊(n : ℝ) * (armGExpr D M u).cont (x : ℝ) - (C : ℝ)⌋ : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  classical
  dsimp only
  intro hAbove hHi hSites hCuts
  have hp : p.Prime := Fact.out
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  have hx : 0 < x := div_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  have hxR : (x : ℝ) = (p : ℝ) / n := by simp [x]
  have hu : u < armConductor D := by
    letI : NeZero (armConductor D) := ⟨(armConductor_pos D).ne'⟩
    exact ZMod.val_lt _
  have hMode := hD.2.2.2.2.2 M hM
  obtain ⟨fine, hFine⟩ := armClassCutRead_at D M u x hMode hAbove hHi hCuts
  have hTestOff (g : RootAtom) (hg : g ∈ armHigherTests a) (b : Bool) :
      (x : ℝ) ≠ (armMatchSite (armSignedTest g b) : ℝ) := by
    rw [armSignedTest_matchSite]
    intro he
    have heQ : x = armMatchSite g := Rat.cast_injective he
    apply hSites
    change x ∈ armHigherFormulaTieSites a
    rw [heQ]
    exact armHigher_test_site a g hg
  obtain ⟨i, hi, hAt, hFloor, hGeom, hMask⟩ :=
    armLiveIndex_refine a x fine hFine (armHigherTests a) hTestOff
  let reached := armHigherIndexReached a i
  let d := armHigherIndexDepth a i
  let sources := armHigherIndexSources a i
  let view := armHigherIndexView a i
  let keep (l : ℕ) := ([0, 1] : List ℕ).contains l || reached.contains l
  have hMask' : i.reached = (armHigherHeads a).map (fun head => decide ((head.reachTest a.upper).holds (x : ℝ))) := by
    rw [hMask, List.map_map]
    rfl
  have hLength : i.reached.length = (armHigherHeads a).length := by rw [hMask', List.length_map]
  have hGuards (head : LownerPoleHead) (b : Bool) (hm : (head, b) ∈ (armHigherHeads a).zip i.reached) :
      (if b then head.reachTest a.upper else lownerOppositeGuard (head.reachTest a.upper)).holds
        (x : ℝ) := by
    rw [hMask', armZip_mask] at hm
    obtain ⟨g, _, he⟩ := List.mem_map.mp hm
    have hHead : g = head := (Prod.mk.inj he).1
    subst g
    have hBit : b = decide ((head.reachTest a.upper).holds (x : ℝ)) := (Prod.mk.inj he).2.symm
    subst b
    apply (head.signedReachTest_holds a.upper (x : ℝ) _).mpr
    simp only [decide_eq_true_eq, LownerPoleHead.reachTest_holds, LownerPoleHead.reaches]
  have hPhys (head : LownerArmHead) (hh : head ∈ a.heads)
      (hr : (⟨head.label, head.phase, head.move⟩ : LownerPoleHead).reaches a.upper (x : ℝ)) :
      head.label ∈ reached := by
    change head.label ∈ lownerReachedLabels (armHigherHeads a) i.reached
    rw [lownerReachedLabels_eq_physical _ _ _ _ hLength hGuards, mem_lownerPhysicalReachLabels_iff]
    exact ⟨⟨head.label, head.phase, head.move⟩, List.mem_map.mpr ⟨head, hh, rfl⟩, hr, rfl⟩
  have hOff (head : LownerArmHead) (hh : head ∈ a.heads) :
      (head.phase : ℝ) * (x : ℝ) - head.move ≠ (a.upper : ℝ) :=
    armHigher_head_wall_off D M u x hSites head hh
  have hAny := armHigher_reached_exists D M u x hx hHi
  have hd : 0 < d := armHigher_reached_pos D M hD u x reached hPhys hAny
  obtain ⟨head, hHead, hReach⟩ := hAny
  have hNonempty : ∃ head ∈ a.heads, head.label ∈ reached := ⟨head, hHead, hPhys head hHead hReach⟩
  have hOrder := armClass_native_reached_order D M hD hM hn hp hEntry i.reached hLength
    (fun head b hm => hxR ▸ hGuards head b hm) (fun head hh => hxR ▸ hOff head hh)
  have hAst (w : LownerFormulaWindow) (hw : w ∈ view.groups.windows) :
      w ∈ (lownerReachedCutView fine.groups [0, 1] reached).windows := by
    simpa only [view, armHigherIndexView, hGeom] using hw
  have hView : view.groups = fine.groups.view keep := by
    change lownerReachedCutView i.groups [0, 1] reached = _
    rw [hGeom]
    rfl
  have hBounds (w : LownerFormulaWindow) (hw : w ∈ view.groups.windows) :
      (armCountedWindowBounds view w).lower ≤ (armCountedWindowBounds view w).upper := by
    have hv := armClass_projected_bounds_mono D M u x hMode hx hFine keep
      (by simp [keep]) (by simp [keep]) (hAst w hw)
    simpa only [armCountedWindowBounds, view, armHigherIndexView, hFloor] using hv
  have hOrdered : (view.groups.bottom :: (view.groups.interior ++ [view.groups.top])).Pairwise
      (fun f g => f.form.eval x < g.form.eval x) := by
    rw [hView]
    exact armCutView_ordered fine.groups keep x hFine.ordered
  have hBottom : view.groups.bottom.form = lownerBottomForm := by
    rw [hView]
    exact hFine.bottom
  have hTop : view.groups.top.form = lownerTopForm := by
    rw [hView]
    exact hFine.top
  have hValue := armGExpr_higher_body_maximum D M u hHigher x hx i hSites hi hAt
  have hMaximum : (armGExpr D M u).cont (x : ℝ) =
      (armGMax (armGIndexForms (armHigherDebit a d) view view.groups a.periods reached sources)).cont
        (x : ℝ) := by
    rw [hValue]
    unfold armReachIndexMaximum
    rw [ite_eq_right hd.ne'] <;> rfl
  obtain ⟨level, hl, hLevel⟩ := armIndex_counted_layer_of (armHigherDebit a d) view a.periods
    reached sources (x : ℝ)
  have hAll := hb.all u hu i hi
  have hPeriod := (hb.periods u hu).trans hHp
  have hNative := armClass_native_counted_weighted D M hD hM hn hd hEntry hOrder fine view reached
    sources deleted hDel level B hAbove hPeriod hBottom hTop hOrdered
    (fun k => let hh := (hAll.2 _ (List.getElem_mem _)).2 (k.2.val + n) level hl
      ⟨hh.1.trans hHp, hh.2⟩) (by
      intro k σ hσ
      let w := view.groups.windows[k.1.val]
      have hw : w ∈ view.groups.windows := List.getElem_mem _
      refine ⟨armClass_native_projected_fibre D M hD hM hn hp hOdd hEntry fine view hFloor
        reached d σ w k.2.val deleted hσ (hAst w hw) hAbove hFine hNonempty
        (fun head hh hr => hPhys head hh (hxR.symm ▸ hr)) (fun head hh => hxR ▸ hOff head hh), ?_⟩
      intro j hj
      let digits := armCountedWindowDigit view w a.periods sources j
      have hh := (hAll.2 w hw).1 j hj
      exact ⟨fun he => ((hh.1.trans hHp).not_ge (Nat.le_of_dvd digits.value.den_pos he)),
        fun he => ((hh.2.trans hHp).not_ge (Nat.le_of_dvd digits.derivative.den_pos he))⟩)
  have hDebit : (n : ℝ) * (armHigherDebit a d : ℝ) =
      -(((d : ℝ) + 1) * (1 + (a.sigma : ℝ)) * (n : ℝ)) := by
    change (n : ℝ) * ((-((d : ℚ) + 1) * (1 + a.sigma) : ℚ) : ℝ) = _
    push_cast
    ring
  have hErr : armCountedWindowError D fine view B ≤ C := by
    simpa only [armCountedWindowError, view, armHigherIndexView, hGeom] using hAll.1
  rw [show (armGExpr D M u).cont (x : ℝ) = _ from hMaximum.trans hLevel,
    armWindowLayer_scaled _ _ _ _ _ _ _ _ hBounds, hDebit, ← sub_eq_add_neg]
  exact (WithTop.coe_le_coe.mpr (Int.floor_mono
    (sub_le_sub_left (by exact_mod_cast hErr) _))).trans hNative

private theorem armGExpr_higher_prime_read (D : TranslatedArmDesign) (hD : D.Covers)
    (hHigher : D.collectedTerms.all (fun t => t.2.1 == 1) = false) (M : TranslatedArmMode)
    (hM : M ∈ D.modes) :
    ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧ C = (armReachedCountedError D M : ℝ) ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        0 < n → L * (n : ℝ) < (p : ℝ) ^ 2 → p ∉ armFormulaBad D M 0 n →
        (armGExpr D M (p : ZMod (armConductor D)).val).disc n p =
          (n : ℝ) * armModeDensity D M (p : ZMod (armConductor D)) ((p : ℝ) / n) ∧
        ∀ deleted : List ℕ, deleted.length ≤ D.depth →
          (⌊(armGExpr D M (p : ZMod (armConductor D)).val).disc n p - C⌋ : WithTop ℤ) ≤
            armNativeValuation D M n deleted p := by
  obtain ⟨H, hb⟩ := armModeReachedBounds_explicit D M
  let B := armReachedCountedCap D M
  let C := armReachedCountedError D M
  obtain ⟨S, hS, hs⟩ := armPrime_avoids_fixed_sites (armModeFixedHigherSites D M)
  refine ⟨(max (H ^ 2) S : ℕ), (C : ℝ), by exact_mod_cast hS.trans_le (le_max_right (H ^ 2) S),
    by positivity, rfl, ?_⟩
  intro k p hp
  dsimp only
  intro hn hLarge hBad
  let n := armScale D k
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  have hBig : max (H ^ 2) S * n < p ^ 2 := by exact_mod_cast hLarge
  have hCut : H ^ 2 * n < p ^ 2 := (Nat.mul_le_mul_right n (le_max_left _ _)).trans_lt hBig
  have hHp : H < p := by
    by_contra! h
    exact ((Nat.le_mul_of_pos_right _ hn).trans_lt hCut).not_ge (Nat.pow_le_pow_left h 2)
  have hEntry : (armModePrimeEnd D M) ^ 2 * n < p ^ 2 :=
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hb.entryHeight.le 2)).trans_lt hCut
  have hOdd : p % 2 = 1 :=
    (Nat.odd_iff).mp (hp.out.odd_of_ne_two (hb.primeTwo.trans hHp).ne')
  have hx : 0 < x := div_pos (by exact_mod_cast hp.out.pos) (by exact_mod_cast hn)
  have hxR : (x : ℝ) = (p : ℝ) / n := by simp [x]
  have hMode := hD.2.2.2.2.2 M hM
  have hu : u < armConductor D := by
    letI : NeZero (armConductor D) := ⟨(armConductor_pos D).ne'⟩
    exact ZMod.val_lt _
  have hFixed : x ∉ armModeFixedHigherSites D M :=
    hs hn hp.out (armFormula_rank_not_dvd D M hn hp.out hBad)
      ((Nat.mul_le_mul_right n (le_max_right _ _)).trans_lt hBig)
  have hUnion : x ∉ armHigherFormulaTieSites a ∪ armClassCutTieSites a := fun h =>
    hFixed (Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, h⟩)
  have hSites : x ∉ armHigherFormulaTieSites a := fun h => hUnion (Finset.mem_union_left _ h)
  have hCuts : x ∉ armClassCutTieSites a := fun h => hUnion (Finset.mem_union_right _ h)
  have hOff (q : ℚ) (hq : q ∈ armHigherFormulaTieSites a) : (x : ℝ) ≠ (q : ℝ) := by
    intro he
    exact hSites ((Rat.cast_injective he).symm ▸ hq)
  have hDisc : (armGExpr D M u).disc n p = (n : ℝ) * (armGExpr D M u).cont (x : ℝ) := by
    rw [hxR, armGExpr_disc_eq _ _ _ _ _ hn]
  refine ⟨?_, ?_⟩
  · rw [hDisc, armGExpr_higher_matches_sites D M u hHigher _ (Rat.cast_pos.mpr hx) hOff, hxR]
    rfl
  · intro deleted hDel
    change (⌊(armGExpr D M u).disc n p - (C : ℝ)⌋ : WithTop ℤ) ≤ _
    rw [hDisc]
    have hHiNe : x ≠ a.upperEnd := fun he => hSites (he.symm ▸ List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ List.mem_cons_self))
    have hLoNe : x ≠ a.lowerEnd := fun he =>
      hSites (he.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
    by_cases hUpper : a.upperEnd < x
    · rw [armGExpr_higher_upper_value D M u hHigher x hUpper.le, mul_zero]
      have hSub : (⌊(0 : ℝ) - C⌋ : ℤ) ≤ 0 := by
        simpa only [Int.floor_zero] using Int.floor_mono (sub_nonpos.mpr (by positivity : 0 ≤ (C : ℝ)))
      exact (WithTop.coe_le_coe.mpr hSub).trans (armNative_counted_upper D M hD hM hn hEntry hUpper deleted)
    have hHi : x < a.upperEnd := lt_of_le_of_ne (le_of_not_gt hUpper) hHiNe
    by_cases hLow : x < a.lowerEnd
    · rw [armGExpr_higher_low_value D M u hHigher x hx (lt_min_iff.mpr ⟨hLow, hHi⟩)]
      have hSigma : a.sigma = armModeRankSuffix M := by
        change (lownerArmClass D M u).sigma = _
        rw [lownerArmClass]
        rfl
      rw [hSigma, mul_comm (n : ℝ)]
      exact (WithTop.coe_le_coe.mpr (Int.floor_mono (sub_le_self _ (by positivity)))).trans
        (armNative_counted_low D M hn hMode hEntry (armClass_collected_order_le D M u) deleted)
    have hAbove : a.lowerEnd < x := lt_of_le_of_ne (le_of_not_gt hLow) hLoNe.symm
    exact armGExpr_higher_middle_native D M hD hM hHigher hb hn hOdd hEntry hHp deleted hDel
      hAbove hHi hSites hCuts

#print axioms armGExpr_higher_prime_read

/-- The exact order-one expression has the native Gauss determinant read
at every admitted bulk prime, with a fixed error for each mode. -/
theorem armGExpr_simple_native_read (D : TranslatedArmDesign) (hD : D.Covers)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) : ArmGExprNativeRead D := by
  intro M hM
  obtain ⟨L, C, hL, hC, _, hRead⟩ := armGExpr_simple_prime_read D hD hSimple M hM
  refine ⟨0, L, C, hL, hC, ?_⟩
  intro k p hp
  dsimp only
  intro hn hLarge _ _ hBad deleted hDel _
  exact (hRead k p hn hLarge hBad).2 deleted hDel

#print axioms armGExpr_simple_native_read

/-- The generic a.e. tail compiler uses the actual physical prime cutoff
for each class of the declared mode. -/
noncomputable def armGExpr_modeWfAE (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) (u : ℕ) :
    (armGExpr D M u).WFAE (armModePrimeEnd D M : ℚ) := by
  apply armGExpr_wf D hD M hM u
  have h : 0 < armModePrimeEnd D M := by
    let span := 1 + 2 * (armModeRankSuffix M).num.natAbs
    have hspan : 0 < span := by dsimp [span]; omega
    exact hspan.trans_le (show span ≤ armModePrimeEnd D M from le_max_left _ _)
  exact_mod_cast h

/-- The generic a.e. head-and-tail compilation has exactly the signed
order-one mode integral of the existing public formula. -/
theorem armGExpr_simple_compiled_modeIntegral (D : TranslatedArmDesign) [NeZero (armConductor D)]
    (hD : D.Covers) (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) :
    ((armConductor D).totient : ℝ)⁻¹ *
      (∑ u ∈ unitClasses (armConductor D),
        ∫ x in Ioo 0 (armModePrimeEnd D M : ℝ),
          (armGExpr_modeWfAE D hD M hM u.val).compiledDensity x) =
      (guardedAffineValue .direct (translatedArmModeTerms D M) : ℝ) := by
  rw [← armGExpr_simple_modeIntegral D hD M hM hSimple]
  apply congrArg (((armConductor D).totient : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro u _
  apply integral_congr_ae
  simpa only [Rat.cast_natCast] using
    (gexpr_compile_ae_tail (armGExpr D M u.val) (armGExpr_modeWfAE D hD M hM u.val)).symm

#print axioms armGExpr_modeWfAE
#print axioms armGExpr_simple_compiled_modeIntegral

/-- The all-orders counted expression reads the native valuation with
an explicit pre-rounding debit and agrees with its arithmetic density. -/
theorem armGExpr_counted_prime_read (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0 < n → L * (n : ℝ) < (p : ℝ)^2 → p ∉ armFormulaBad D M 0 n →
      (armGExpr D M (p : ZMod (armConductor D)).val).disc n p =
        (n : ℝ) * armModeDensity D M (p : ZMod (armConductor D)) ((p : ℝ) / n) ∧
      ∀ deleted : List ℕ, deleted.length ≤ D.depth →
        (⌊(armGExpr D M (p : ZMod (armConductor D)).val).disc n p -
          ((armCountedDebit D M - 1 : ℕ) : ℝ)⌋ : WithTop ℤ) ≤
          armNativeValuation D M n deleted p := by
  have hMode : ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧
      C ≤ ((armCountedDebit D M - 1 : ℕ) : ℝ) ∧
      ∀ (k p : ℕ) [Fact p.Prime], let n := armScale D k
        0 < n → L * (n : ℝ) < (p : ℝ)^2 → p ∉ armFormulaBad D M 0 n →
        (armGExpr D M (p : ZMod (armConductor D)).val).disc n p =
          (n : ℝ) * armModeDensity D M (p : ZMod (armConductor D)) ((p : ℝ) / n) ∧
        ∀ deleted : List ℕ, deleted.length ≤ D.depth →
          (⌊(armGExpr D M (p : ZMod (armConductor D)).val).disc n p - C⌋ : WithTop ℤ) ≤
            armNativeValuation D M n deleted p := by
    cases h : D.collectedTerms.all (fun t => t.2.1 == 1) with
    | false =>
      obtain ⟨L, C, hL, hC, he, hr⟩ := armGExpr_higher_prime_read D hD h M hM
      refine ⟨L, C, hL, hC, ?_, hr⟩
      rw [he, armCountedDebit, Nat.add_sub_cancel]
      exact_mod_cast le_max_right (armSimpleCountedError D M) (armReachedCountedError D M)
    | true =>
      obtain ⟨L, C, hL, hC, he, hr⟩ := armGExpr_simple_prime_read D hD h M hM
      refine ⟨L, C, hL, hC, ?_, hr⟩
      rw [he, armCountedDebit, Nat.add_sub_cancel]
      exact_mod_cast le_max_left (armSimpleCountedError D M) (armReachedCountedError D M)
  obtain ⟨L, C, hL, hC, hDebit, hr⟩ := hMode
  refine ⟨L, hL, ?_⟩
  intro k p hp
  dsimp only
  intro hn hLarge hBad
  obtain ⟨hEq, hv⟩ := hr k p hn hLarge hBad
  refine ⟨hEq, ?_⟩
  intro deleted hDel
  exact (WithTop.coe_le_coe.mpr (Int.floor_mono (sub_le_sub_left hDebit _))).trans
    (hv deleted hDel)

/-- CL02 coordinates for the counted candidate with its named constant debit. -/
theorem armCounted_bound (D : TranslatedArmDesign) (hD : D.Covers) :
    ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime], let n := armScale D k
      0 < n → L * n < (p : ℝ)^2 → p ≤ n * armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
        ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
          (n : ℝ) * armModeDensity D M (p : ZMod (armConductor D)) ((p : ℝ)/n) -
            (armCountedDebit D M : ℝ) ≤ w := by
  intro M hM
  obtain ⟨L, hL, hr⟩ := armGExpr_counted_prime_read D hD M hM
  refine ⟨0, L, hL, ?_⟩
  intro k p hp
  dsimp only
  intro hn hLarge _ _ hBad deleted hDel _
  have hBad' : p ∉ armFormulaBad D M 0 (armScale D k) :=
    fun h => hBad (armFormulaBad_subset_higher D M 0 (armScale D k) h)
  obtain ⟨he, hv⟩ := hr k p hn hLarge hBad'
  let price := (armGExpr D M (p : ZMod (armConductor D)).val).disc (armScale D k) p
  let C : ℝ := ((armCountedDebit D M - 1 : ℕ) : ℝ)
  refine ⟨⌊price - C⌋, hv deleted hDel, ?_⟩
  have hFloor := Int.lt_floor_add_one (price - C)
  have hDebit : (armCountedDebit D M : ℝ) = C + 1 := by
    simp only [C, armCountedDebit, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← he, hDebit]
  change price - (C + 1) ≤ (⌊price - C⌋ : ℝ)
  linarith only [hFloor]

#print axioms armGExpr_counted_prime_read
#print axioms armCounted_bound

/-- Every covered translated arm satisfies the bulk bound with its own
signed counted density and the reached depth of the physical frame. -/
theorem armBulkBound_counted (D : TranslatedArmDesign) (hD : D.Covers) : ArmBulkBound D := by
  intro M hM
  obtain ⟨L, hL, hRead⟩ := armGExpr_counted_prime_read D hD M hM
  let C : ℝ := ((armCountedDebit D M - 1 : ℕ) : ℝ)
  have hC : 0 ≤ C := by positivity
  let H : ℝ := armModePrimeEnd D M
  refine ⟨0, L, (C + 1) * H ^ 2, hL, by positivity, ?_⟩
  intro k p hp
  dsimp only
  intro hn hLarge hWindow _ hBad deleted hDel _
  let n := armScale D k
  let price := (n : ℝ) * armModeDensity D M (p : ZMod (armConductor D)) ((p : ℝ) / n)
  obtain ⟨hPrice, hNative⟩ := hRead k p hn hLarge hBad
  have hv := hNative deleted hDel
  rw [hPrice] at hv
  let w : ℤ := ⌊price - C⌋
  refine ⟨w, hv, ?_⟩
  change |(w : ℝ) - price| ≤ (C + 1) * H ^ 2 * ((n : ℝ) / p) ^ 2
  have hErr : |(w : ℝ) - price| ≤ C + 1 := by
    have h₁ : (w : ℝ) ≤ price - C := Int.floor_le _
    have h₂ : price - C < (w : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hScale : 1 ≤ H * ((n : ℝ) / p) := by
    rw [← mul_div_assoc, le_div_iff₀ hpR, one_mul]
    simpa only [H, mul_comm] using hWindow
  have hPow : 1 ≤ (H * ((n : ℝ) / p)) ^ 2 := by
    nlinarith only [hScale, sq_nonneg (H * ((n : ℝ) / p) - 1)]
  calc
    _ ≤ C + 1 := hErr
    _ ≤ (C + 1) * (H * ((n : ℝ) / p)) ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ C + 1)
    _ = _ := by ring

/-- The order-one version of the counted bulk law. -/
theorem armBulkBound_simple (D : TranslatedArmDesign) (hD : D.Covers)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) : ArmBulkBound D := by
  clear hSimple
  exact armBulkBound_counted D hD

#print axioms armBulkBound_counted

/-- The public content theorem for an order-one design with its native
bulk bound supplied by the same exact class expression. -/
theorem arm_content_simple (D : TranslatedArmDesign) (hD : D.Covers)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true)
    {e : ClosedExpr} (he : armLambdaFormula D = some e)
    (mode : ℕ → TranslatedArmMode) (hMode : ∀ k, mode k ∈ D.modes) (deleted : ℕ → List ℕ)
    (hDel : ∀ k, (deleted (armScale D k)).length ≤ D.depth)
    (hNode : ∀ k t, t ∈ deleted (armScale D k) → t < armScale D k) :
    (e.eval : EReal) ≤ liminf (fun k : ℕ =>
      let n := armScale D k
      let M := mode k
      masterIntContent (armNativeValuation D M n (deleted n))
        (primeWindow (armModePrimeEnd D M : ℝ)⁻¹ n) 0 n) atTop :=
  arm_content D hD (armBulkBound_simple D hD hSimple) he mode hMode deleted hDel hNode

#print axioms armBulkBound_simple
#print axioms arm_content_simple

end CatalanCore.Uniform.Content.Generic.UR

