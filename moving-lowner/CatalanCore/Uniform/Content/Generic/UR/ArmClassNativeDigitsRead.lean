module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeHeadDigit
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeHeadDigit
public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeDigits
public import CatalanCore.Uniform.Content.Generic.UR.LownerReachedDepthSound
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

private theorem armClass_found_head (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (s : ℚ) (hs : s ∈ D.shifts) :
    ∃ head ∈ (lownerArmClass D M u).heads,
      ((lownerArmClass D M u).heads.find? fun h => h.shift == s) = some head ∧ head.shift = s := by
  let heads := (lownerArmClass D M u).heads
  cases h : heads.find? (fun a => a.shift == s) with
  | none =>
    obtain ⟨j, hj⟩ := armHead_mem D M u s hs
    exact ((List.find?_eq_none.mp h _ hj) (by simp)).elim
  | some head =>
    have hm : head ∈ heads := List.mem_of_find?_eq_some h
    have hB : (head.shift == s) = true :=
      List.find?_some (p := fun a : LownerArmHead => a.shift == s) h
    exact ⟨head, hm, rfl, beq_iff_eq.mp hB⟩

/-- Every collected term is represented with its actual order in each class. -/
theorem armClass_collected_source (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
    ∃ head ∈ (lownerArmClass D M u).heads, head.shift = t.1 ∧
      (⟨head.label, head.phase, t.2.1, t.2.2⟩ : LownerHurwitzTerm) ∈
        (lownerArmClass D M u).terms := by
  have hs : t.1 ∈ D.shifts := by
    simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
      (List.mem_map.mpr ⟨t, ht, rfl⟩ : t.1 ∈ D.collectedTerms.map Prod.fst)
  obtain ⟨head, hHead, hFind, hShift⟩ := armClass_found_head D M u t.1 hs
  refine ⟨head, hHead, hShift, ?_⟩
  rcases t with ⟨s, k, c⟩
  rw [lownerArmClass]
  refine List.mem_filterMap.mpr ⟨(s, k, c), ht, ?_⟩
  have hPick : ((lownerArmClass D M u).heads.find? fun h => h.shift == s).map
      (fun h => (⟨h.label, h.phase, k, c⟩ : LownerHurwitzTerm)) =
        some ⟨head.label, head.phase, k, c⟩ := by
    rw [hFind]
    rfl
  simpa only [lownerArmClass] using hPick

theorem armClass_collected_order_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
    t.2.1 ≤ lownerTermDepth (lownerArmClass D M u).terms := by
  obtain ⟨head, _, _, hTerm⟩ := armClass_collected_source D M u t ht
  exact (lownerTermDepth_le_iff _ _).mp le_rfl _ hTerm

/-- A native pole within the physical window forces its head to pass the
reached guard at every prime coordinate away from that guard's endpoint. -/
theorem armClass_native_pole_reaches (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (k : ℕ)
    (hk : k < n + 2 * armModeSuffixAt M n)
    (hPole : lownerPoleAt p (k + armModeMoveAt M n t.1) t.1)
    (head : LownerArmHead) :
    let a := lownerArmClass D M (p : ZMod (armConductor D)).val
    let x : ℝ := (p : ℝ) / n
    head ∈ a.heads → head.shift = t.1 →
    (head.phase : ℝ) * x - head.move ≠ (a.upper : ℝ) →
    (⟨head.label, head.phase, head.move⟩ : LownerPoleHead).reaches a.upper x := by
  dsimp only
  intro hHead hShift hOff
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let s := t.1
  let g := armModeRankMove M s
  have hMode := hD.2.2.2.2.2 M hM
  obtain ⟨hs, hs₁, _⟩ := hD.2.2.2.1 t ht
  obtain ⟨hMem, hPhase, hMove⟩ := armClass_head_data D M u head hHead
  rw [hShift] at hMem hPhase hMove
  have hHeight := (armNative_prime_height D M hn hp hLarge).2 t ht
  have hStart := armHead_pole_start hs hp hHeight.1 hHeight.2.1
    (armPrimeClass_modEq D t.1 hMem p) hPole
  rw [← hPhase] at hStart
  have hN : (0 : ℚ) < n := by exact_mod_cast hn
  have hMoveAt : (armModeMoveAt M n s : ℚ) ≤ g * n :=
    Nat.floor_le (mul_nonneg (armModeRankMove_nonneg M hMode s) hN.le)
  have hSuffix : (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n :=
    Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hMode).le hN.le)
  have hK : (k : ℚ) + 1 ≤ (n : ℚ) + 2 * armModeSuffixAt M n := by
    exact_mod_cast (show k + 1 ≤ n + 2 * armModeSuffixAt M n by omega)
  have hUpper : a.upper = 1 + 2 * armModeRankSuffix M := by
    change (lownerArmClass D M u).upper = _
    rw [LownerArmClass.upper, lownerArmClass]
    rfl
  have hWeak : head.phase * ((p : ℚ) / n) - head.move ≤ a.upper := by
    rw [sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀ hN, hUpper, hMove]
    push_cast at hStart
    dsimp only [s, g] at hMoveAt
    nlinarith only [hStart, hK, hs₁, hMoveAt, hSuffix]
  change (head.phase : ℝ) * ((p : ℝ) / n) - head.move < (a.upper : ℝ)
  apply lt_of_le_of_ne _ hOff
  have hWeakR : ((head.phase * ((p : ℚ) / n) - head.move : ℚ) : ℝ) ≤ (a.upper : ℝ) :=
    Rat.cast_le.mpr hWeak
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using hWeakR

/-- The computed reached depth bounds exactly the orders needed by the
native normalization and digit congruences. -/
theorem armClass_native_reached_order (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2) (flags : List Bool) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x : ℝ := (p : ℝ) / n
    let heads := a.heads.map fun h => (⟨h.label, h.phase, h.move⟩ : LownerPoleHead)
    let d := lownerReachedDepth a.terms (lownerReachedLabels heads flags)
    flags.length = heads.length →
    (∀ head flag, (head, flag) ∈ heads.zip flags →
      (if flag then head.reachTest a.upper else
        lownerOppositeGuard (head.reachTest a.upper)).holds x) →
    (∀ head ∈ a.heads, (head.phase : ℝ) * x - head.move ≠ (a.upper : ℝ)) →
    ∀ t ∈ D.collectedTerms, ∀ k < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 → t.2.1 ≤ d := by
  dsimp only
  intro hLength hGuards hOff t ht k hk hpole
  obtain ⟨head, hHead, hShift, hTerm⟩ :=
    armClass_collected_source D M (p : ZMod (armConductor D)).val t ht
  apply (lownerReachedDepth_le_iff_physical _ _ _ _ _ _ hLength hGuards).mp le_rfl _ hTerm
  exact ⟨⟨head.label, head.phase, head.move⟩, List.mem_map.mpr ⟨head, hHead, rfl⟩,
    armClass_native_pole_reaches D M hD hM hn hp hLarge t ht k hk hpole head
      hHead hShift (hOff head hHead), rfl⟩

#print axioms armClass_native_reached_order

/-- Read one retained head at its actual order. The cut coordinate and
separation are supplied by the counted window's physical geometry. -/
theorem armClass_native_head_order_digit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (σ : Fin p) (j : ℕ) (hNode : σ.val + p * j < n + 2 * armModeSuffixAt M n)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (head : LownerArmHead)
    (hShift : head.shift = t.1) (floor : ℤ) (below : Bool) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x := (p : ℚ) / n
    let q := head.phase - head.move / x
    head ∈ a.heads → a.lowerEnd < x →
    floor = ⌊q⌋ → (below = true ↔ q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p) →
    1 < |(σ.val : ℚ) - p * (q - (⌊q⌋ : ℤ))| →
    (1 : ℚ) < σ.val → (1 : ℚ) < (p : ℚ) - σ.val →
    let key := min a.periods (((j : ℤ) - floor + if below then 1 else 0).toNat)
    let d := t.2.1
    let term : LownerHurwitzTerm := ⟨head.label, head.phase, d, t.2.2⟩
    ((term.prefix a.periods)[key]?.getD LownerDigit.zero) =
      ⟨∑ k ∈ range (σ.val + p * j), lownerLambdaLeadingTerm p
          (armModeMoveAt M n t.1 + k) d d t.1 t.2.2,
        ∑ k ∈ range (σ.val + p * j), lownerLambdaLeadingTerm p
          (armModeMoveAt M n t.1 + k) (d + 1) (d + 1) t.1 (-((d : ℚ) * t.2.2))⟩ := by
  dsimp only
  intro hHead hAbove hFloor hBelow hCut hLeft hRight
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  let s := t.1
  let g := armModeRankMove M s
  let θ := lownerLambdaPhase s u
  let q := θ - g * (n : ℚ) / p
  let z := (σ.val : ℚ) / p
  let c := t.2.2
  let d := t.2.1
  let key := min a.periods ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < z then 1 else 0).toNat
  have hMode := hD.2.2.2.2.2 M hM
  obtain ⟨hs, hs₁, _⟩ := hD.2.2.2.1 t ht
  obtain ⟨hMem, hPha, hMove⟩ := armClass_head_data D M u head hHead
  rw [hShift] at hMem hPha hMove
  have hq : head.phase - head.move / x = q := by
    change head.phase - head.move / ((p : ℚ) / n) = q
    rw [hPha, hMove, div_div_eq_mul_div] <;> rfl
  change floor = ⌊head.phase - head.move / x⌋ at hFloor
  rw [hq] at hFloor hBelow hCut
  have hKey : min a.periods (((j : ℤ) - floor + if below then 1 else 0).toNat) = key := by
    simp only [hFloor, hBelow, key, z]
  have hG : 0 ≤ g := armModeRankMove_nonneg M hMode s
  have hCap₀ : z + j < a.upper / x :=
    armClass_native_period_lt D M u n p σ.val j hn hp.pos hMode hNode
  have hCap : z + j + g * (n : ℚ) / p < a.periods := by
    have hA := (armModeClass_domain D M u hMode).1
    have hA₀ : 0 ≤ a.upper := by
      have hS := armModeRankSuffix_pos M hMode
      change 0 ≤ (lownerArmClass D M u).upper
      rw [LownerArmClass.upper, lownerArmClass]
      change 0 ≤ 1 + 2 * armModeRankSuffix M
      positivity
    have hh := armClass_head_periodCap a head hHead x (z + j) hA hAbove (hMove.symm ▸ hG) hA₀ hCap₀
    simpa only [hMove, x, div_div_eq_mul_div] using hh
  have hHeight := (armNative_prime_height D M hn hp hLarge).2 t ht
  have hClass := armPrimeClass_modEq D s hMem p
  have hCoprime : u.Coprime s.den := by
    apply (ZMod.isUnit_iff_coprime u s.den).mp
    rw [← (ZMod.natCast_eq_natCast_iff p u s.den).mpr hClass]
    exact (ZMod.isUnit_iff_coprime p s.den).mpr ((hp.coprime_iff_not_dvd).mpr hHeight.2.1)
  have hEarly (k : ℕ) (hk : k < ⌊g * (n : ℚ)⌋₊) : ¬ lownerPoleAt p k s :=
    armNative_early_no_pole D M hD hM hn hp hLarge hAbove t ht k hk
  have hValue := armFolded_native_head_sum s g c head.label n p u σ.val j a.periods d hn hp.pos
    hs hs₁ hG hHeight.1 hCoprime hClass hEarly hLeft hRight hCut hCap
  have hDeriv := armFolded_native_head_sum s g (-((d : ℚ) * c)) head.label n p u σ.val j
    a.periods (d + 1) hn hp.pos hs hs₁ hG hHeight.1 hCoprime hClass hEarly hLeft hRight hCut hCap
  have hPrefix := (lownerHurwitz_prefix_read ⟨head.label, θ, d, c⟩ a.periods).2 key
    (min_le_left _ _)
  change ((⟨head.label, head.phase, d, c⟩ : LownerHurwitzTerm).prefix a.periods)[min a.periods (((j : ℤ) - floor + if below then 1 else 0).toNat)]?.getD LownerDigit.zero = _
  rw [hKey, show head.phase = θ from hPha, hPrefix, Option.getD_some]
  congr 1
  · exact hValue.symm
  · refine (Finset.sum_congr rfl fun k _ => ?_).trans hDeriv.symm
    simp only [LownerHurwitzTerm.digit, pow_succ, div_eq_mul_inv, mul_inv_rev, neg_mul]
    ring

#print axioms armClass_native_head_order_digit

private theorem armDigit_fold_sum (xs : List LownerDigit) (z : LownerDigit) :
    (xs.foldl LownerDigit.add z).value = z.value + (xs.map LownerDigit.value).sum ∧
      (xs.foldl LownerDigit.add z).derivative = z.derivative + (xs.map LownerDigit.derivative).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons d xs ih =>
    have h := ih (z.add d)
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, LownerDigit.add, add_assoc] using h

private theorem armDigit_filtered_sum {α β : Type*} (xs : List α) (pick : α → Option β)
    (f : β → ℚ) (g : α → ℚ)
    (h : ∀ a ∈ xs, ∃ b, pick a = some b ∧ f b = g a) :
    ((xs.filterMap pick).map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b, hb, hEq⟩ := h a List.mem_cons_self
    simp only [List.filterMap_cons, hb, List.map_cons, List.sum_cons, hEq,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem armDigit_prefix_exchange {α : Type*} (xs : List α) (T : Finset ℕ)
    (v : ℕ → α → ℚ) :
    (xs.map fun a => ∑ j ∈ T, v j a).sum = ∑ j ∈ T, (xs.map (v j)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The full two-component counted digit agrees with the actual rational
prefix at each retained order-one node. -/
theorem armClass_native_window_digit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hSimple : ∀ a ∈ D.collectedTerms, a.2.1 = 1)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow) (σ : Fin p) (j b : ℕ) (deleted : List ℕ)
    (hNode : σ.val + p * j < n + 2 * armModeSuffixAt M n)
    (hw : w ∈ i.groups.windows) (hg : σ ∈ armClassGoodResidues i n p deleted w b) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x := (p : ℚ) / n
    a.lowerEnd < x → ArmClassCutRead a x i →
    let digits := armCountedWindowDigit i w a.periods a.prefixes j
    let t := ((σ.val + p * j : ℕ) : ℤ)
    digits.value = armNativeValueDigit D M p n 1 t ∧
      digits.derivative = armNativeDerivativeDigit D M p n 2 t := by
  dsimp only
  intro hAbove hRead
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let T := range (σ.val + p * j)
  let pick (t : ℚ × ℕ × ℚ) : Option LownerHurwitzTerm :=
    (a.heads.find? fun h => h.shift == t.1).map (fun h => ⟨h.label, h.phase, t.2.1, t.2.2⟩)
  let F (t : LownerHurwitzTerm) :=
    (t.prefix a.periods)[lownerArmDigitCount w t.label j a.periods (i.floors[t.label]?.getD 0)]?.getD
      LownerDigit.zero
  let V (k : ℕ) (t : ℚ × ℕ × ℚ) : ℚ :=
    lownerLambdaLeadingTerm p (armModeMoveAt M n t.1 + k) 1 t.2.1 t.1 t.2.2
  let E (k : ℕ) (t : ℚ × ℕ × ℚ) : ℚ :=
    lownerLambdaLeadingTerm p (armModeMoveAt M n t.1 + k) 2 (t.2.1 + 1) t.1 (-((t.2.1 : ℚ) * t.2.2))
  have ht : a.terms = D.collectedTerms.filterMap pick := by
    dsimp only [a, pick]
    rw [lownerArmClass]
  have hSum (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
      ∃ src, pick t = some src ∧ (F src).value = (∑ k ∈ T, V k t) ∧
        (F src).derivative = (∑ k ∈ T, E k t) := by
    have hs : t.1 ∈ D.shifts := by
      simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
        (List.mem_map.mpr ⟨t, ht, rfl⟩ : t.1 ∈ D.collectedTerms.map Prod.fst)
    obtain ⟨head, hHead, hFind, hShift⟩ := armClass_found_head D M u t.1 hs
    let src : LownerHurwitzTerm := ⟨head.label, head.phase, 1, t.2.2⟩
    have hs' := hSimple t ht
    have hP : pick t = some src := by
      have hf : (a.heads.find? fun h => h.shift == t.1) = some head := hFind
      simp only [pick, hf, hs', Option.map_some, src]
    have h := armClass_native_head_digit D M hD hM hn hp hLarge i w σ j b deleted
      hNode hw hg t ht head hShift hHead hAbove hRead
    refine ⟨src, hP, ?_, ?_⟩
    · simpa only [F, src, T, V, hs'] using congrArg LownerDigit.value h
    · simpa only [F, src, T, E, hs', Nat.cast_one, one_mul] using congrArg LownerDigit.derivative h
  have hVal := armDigit_filtered_sum D.collectedTerms pick (fun src => (F src).value)
    (fun t => ∑ k ∈ T, V k t) (fun t ht => by
      obtain ⟨src, hsrc, hv, _⟩ := hSum t ht
      exact ⟨src, hsrc, hv⟩)
  have hDer := armDigit_filtered_sum D.collectedTerms pick (fun src => (F src).derivative)
    (fun t => ∑ k ∈ T, E k t) (fun t ht => by
      obtain ⟨src, hsrc, _, he⟩ := hSum t ht
      exact ⟨src, hsrc, he⟩)
  have hFold : armCountedWindowDigit i w a.periods a.prefixes j =
      (a.terms.map F).foldl LownerDigit.add LownerDigit.zero := by
    simp only [armCountedWindowDigit, lownerReadDigit, LownerArmClass.prefixes, List.foldl_map, F]
  rw [hFold, ht]
  obtain ⟨hv, he⟩ := armDigit_fold_sum (a.terms.map F) LownerDigit.zero
  simp only [LownerDigit.zero, zero_add, List.map_map, Function.comp_apply, ht] at hv he
  refine ⟨hv.trans (hVal.trans ?_), he.trans (hDer.trans ?_)⟩
  · rw [armDigit_prefix_exchange D.collectedTerms T V]
    simp only [armNativeValueDigit, Int.toNat_natCast, T, V, Nat.add_comm]
  · rw [armDigit_prefix_exchange D.collectedTerms T E]
    simp only [armNativeDerivativeDigit, Int.toNat_natCast, T, E, Nat.add_comm]

private theorem armDigit_filterMap_sum {α β : Type*} (xs : List α) (pick : α → Option β)
    (f : β → ℚ) (g : α → ℚ) (h : ∀ a ∈ xs, ((pick a).map f).getD 0 = g a) :
    ((xs.filterMap pick).map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hHead := h a List.mem_cons_self
    have hTail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    cases he : pick a with
    | none =>
      simp only [he, Option.map_none, Option.getD_none] at hHead
      simp only [List.filterMap_cons, he, List.map_cons, List.sum_cons, hTail, ← hHead, zero_add]
    | some b =>
      simp only [he, Option.map_some, Option.getD_some] at hHead
      simp only [List.filterMap_cons, he, List.map_cons, List.sum_cons, hTail, hHead]

/-- The retained prefix list gives the actual value and derivative digits.
An omitted head has no physical pole, and lower orders contribute zero to
these two normalized leading digits. -/
theorem armClass_native_reached_window_digit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow) (reached : List ℕ) (d : ℕ)
    (σ : Fin p) (j : ℕ) (hNode : σ.val + p * j < n + 2 * armModeSuffixAt M n) :
    let a := lownerArmClass D M (p : ZMod (armConductor D)).val
    let x := (p : ℚ) / n
    a.lowerEnd < x → (1 : ℚ) < σ.val → (1 : ℚ) < (p : ℚ) - σ.val →
    (∀ head ∈ a.heads, head.label ∈ reached →
      let q := head.phase - head.move / x
      i.floors[head.label]?.getD 0 = ⌊q⌋ ∧
        (w.cutBelow head.label = true ↔ q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p) ∧
        1 < |(σ.val : ℚ) - p * (q - (⌊q⌋ : ℤ))|) →
    (∀ head ∈ a.heads, head.label ∉ reached →
      ∀ t ∈ D.collectedTerms, head.shift = t.1 →
        ∀ k < σ.val + p * j, ¬ lownerPoleAt p (armModeMoveAt M n t.1 + k) t.1) →
    let digits := armCountedWindowDigit i w a.periods (lownerDepthPrefixes a.prefixes reached d) j
    let t := ((σ.val + p * j : ℕ) : ℤ)
    digits.value = armNativeValueDigit D M p n d t ∧
      digits.derivative = armNativeDerivativeDigit D M p n (d + 1) t := by
  dsimp only
  intro hAbove hLeft hRight hCut hNo
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let T := range (σ.val + p * j)
  let full (t : ℚ × ℕ × ℚ) : Option LownerHurwitzTerm :=
    (a.heads.find? fun h => h.shift == t.1).map (fun h => ⟨h.label, h.phase, t.2.1, t.2.2⟩)
  let keep (s : LownerHurwitzTerm) := reached.contains s.label && s.order == d
  let pick (t : ℚ × ℕ × ℚ) : Option LownerHurwitzTerm :=
    (full t).bind fun s => if keep s then some s else none
  let key (s : LownerHurwitzTerm) :=
    lownerArmDigitCount w s.label j a.periods (i.floors[s.label]?.getD 0)
  let F (s : LownerHurwitzTerm) := (s.prefix a.periods)[key s]?.getD LownerDigit.zero
  let V (k : ℕ) (t : ℚ × ℕ × ℚ) : ℚ :=
    lownerLambdaLeadingTerm p (armModeMoveAt M n t.1 + k) d t.2.1 t.1 t.2.2
  let E (k : ℕ) (t : ℚ × ℕ × ℚ) : ℚ :=
    lownerLambdaLeadingTerm p (armModeMoveAt M n t.1 + k) (d + 1) (t.2.1 + 1)
      t.1 (-((t.2.1 : ℚ) * t.2.2))
  have hTerms : a.terms = D.collectedTerms.filterMap full := by
    dsimp only [a, full]
    rw [lownerArmClass]
  have hFilter (xs : List (ℚ × ℕ × ℚ)) :
      ((xs.filterMap full).filter keep) = xs.filterMap pick := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      cases he : full t with
      | none => simp [List.filterMap_cons, he, pick, ih]
      | some s =>
        cases hb : keep s <;> simp [List.filterMap_cons, he, pick, hb, ih]
  have hSources : lownerDepthPrefixes a.prefixes reached d =
      (D.collectedTerms.filterMap pick).map (fun s => (s, s.prefix a.periods)) := by
    rw [lownerDepthPrefixes, LownerArmClass.prefixes, List.filter_map, hTerms]
    change (((D.collectedTerms.filterMap full).filter keep).map _) = _
    rw [hFilter]
  have hEach (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
      ((pick t).map (fun s => (F s).value)).getD 0 = (∑ k ∈ T, V k t) ∧
      ((pick t).map (fun s => (F s).derivative)).getD 0 = (∑ k ∈ T, E k t) := by
    have hs : t.1 ∈ D.shifts := by
      simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
        (List.mem_map.mpr ⟨t, ht, rfl⟩ : t.1 ∈ D.collectedTerms.map Prod.fst)
    obtain ⟨head, hHead, hFind, hShift⟩ := armClass_found_head D M u t.1 hs
    let src : LownerHurwitzTerm := ⟨head.label, head.phase, t.2.1, t.2.2⟩
    have hFull : full t = some src := by
      have hf : (a.heads.find? fun h => h.shift == t.1) = some head := hFind
      simp only [full, hf, Option.map_some, src]
    by_cases hr : head.label ∈ reached
    · by_cases hd : t.2.1 = d
      · have hs' : pick t = some src := by
          simp [pick, hFull, keep, src, hr, hd]
        obtain ⟨hFloor, hBelow, hMargin⟩ := hCut head hHead hr
        have hp' := armClass_native_head_order_digit D M hD hM hn hp hLarge σ j hNode t ht
          head hShift (i.floors[head.label]?.getD 0) (w.cutBelow head.label)
          hHead hAbove hFloor hBelow hMargin hLeft hRight
        refine ⟨?_, ?_⟩
        · simpa only [hs', Option.map_some, Option.getD_some, F, key, src,
            lownerArmDigitCount, T, V, ← hd] using congrArg LownerDigit.value hp'
        · simpa only [hs', Option.map_some, Option.getD_some, F, key, src,
            lownerArmDigitCount, T, E, ← hd] using congrArg LownerDigit.derivative hp'
      · simp [pick, hFull, keep, src, hr, hd, V, E, lownerLambdaLeadingTerm]
    · have hNone : pick t = none := by simp [pick, hFull, keep, src, hr]
      have hNo' (k : ℕ) (hk : k ∈ T) := hNo head hHead hr t ht hShift k (mem_range.mp hk)
      simp only [hNone, Option.map_none, Option.getD_none]
      constructor
      · symm
        apply sum_eq_zero
        intro k hk
        simp [V, lownerLambdaLeadingTerm, hNo' k hk]
      · symm
        apply sum_eq_zero
        intro k hk
        simp [E, lownerLambdaLeadingTerm, hNo' k hk]
  have hVal := armDigit_filterMap_sum D.collectedTerms pick (fun src => (F src).value)
    (fun t => ∑ k ∈ T, V k t) (fun t ht => (hEach t ht).1)
  have hDer := armDigit_filterMap_sum D.collectedTerms pick (fun src => (F src).derivative)
    (fun t => ∑ k ∈ T, E k t) (fun t ht => (hEach t ht).2)
  have hFold : armCountedWindowDigit i w a.periods (lownerDepthPrefixes a.prefixes reached d) j =
      ((D.collectedTerms.filterMap pick).map F).foldl LownerDigit.add LownerDigit.zero := by
    simp only [armCountedWindowDigit, lownerReadDigit, hSources, List.foldl_map, F, key]
  rw [hFold]
  obtain ⟨hv, he⟩ := armDigit_fold_sum ((D.collectedTerms.filterMap pick).map F) LownerDigit.zero
  simp only [LownerDigit.zero, zero_add, List.map_map] at hv he
  refine ⟨hv.trans (hVal.trans ?_), he.trans (hDer.trans ?_)⟩
  · rw [armDigit_prefix_exchange D.collectedTerms T V]
    simp only [armNativeValueDigit, Int.toNat_natCast, T, V, Nat.add_comm]
  · rw [armDigit_prefix_exchange D.collectedTerms T E]
    simp only [armNativeDerivativeDigit, Int.toNat_natCast, T, E, Nat.add_comm]

#print axioms armClass_native_reached_window_digit

#print axioms armClass_native_window_digit

end CatalanCore.Uniform.Content.Generic.UR
