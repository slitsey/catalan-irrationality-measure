module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeWindows
public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

private theorem armClass_early_head (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p u : ℕ} (hn : 0 < n) (hp : 0 < p)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow) (σ : Fin p) (j b : ℕ) (deleted : List ℕ)
    (hw : w ∈ i.groups.windows) (hg : σ ∈ armClassGoodResidues i n p deleted w b)
    (hr : ArmClassCutRead (lownerArmClass D M u) ((p : ℚ) / n) i)
    (hEarly : armCountedWindowEarly i w ((lownerArmClass D M u).heads.map LownerArmHead.label) j = true)
    (head : LownerArmHead) (hHead : head ∈ (lownerArmClass D M u).heads) :
    let q := head.phase - head.move * (n : ℚ) / p
    ((j : ℤ) - ⌊q⌋ + (if q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p then 1 else 0) ≤ 0) ∧
      (2 : ℚ) < |(σ.val : ℚ) - p * (q - (⌊q⌋ : ℤ))| := by
  let x := (p : ℚ) / n
  let q := head.phase - head.move * (n : ℚ) / p
  have hq : head.cut.slope + head.cut.intercept / x = q := by
    change head.phase + -head.move / ((p : ℚ) / n) = q
    rw [neg_div, div_div_eq_mul_div]
    simp only [q, sub_eq_add_neg]
  have hs : head.cut ∈ (lownerArmClass D M u).cuts :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨head, hHead, rfl⟩))
  obtain ⟨hFloor, hBit, hCut⟩ := armClass_good_source_cut D M hn hp hr hw hg head.cut hs
  have h := (armCountedWindow_early_iff i w _ j).mp hEarly
  have hLabel : head.label ∈ ((lownerArmClass D M u).heads.map LownerArmHead.label) :=
    List.mem_map.mpr ⟨head, hHead, rfl⟩
  have hJ := h.2 head.label hLabel
  change i.floors[head.label]?.getD 0 = ⌊head.cut.slope + head.cut.intercept / x⌋ at hFloor
  change w.cutBelow head.label = true ↔ _ at hBit
  rw [hq] at hFloor hBit hCut
  simp only [hFloor, hBit] at hJ
  exact ⟨hJ, hCut⟩

/-- A retained early node has period zero, and no translated pole occurs
in its actual derivative prefix. -/
theorem armClass_early_no_poles (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow) (σ : Fin p) (j b : ℕ) (deleted : List ℕ)
    (hw : w ∈ i.groups.windows) (hg : σ ∈ armClassGoodResidues i n p deleted w b) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x := (p : ℚ) / n
    ArmClassCutRead a x i →
    armCountedWindowEarly i w (a.heads.map LownerArmHead.label) j = true →
    j = 0 ∧ ∀ t ∈ D.collectedTerms, ∀ k < σ.val + p * j,
      ¬ lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 := by
  dsimp only
  intro hRead hEarly
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  have hM' := hD.2.2.2.2.2 M hM
  obtain ⟨hLeft, hRight, _⟩ := armClass_good_endpoints hn hRead hg
  have hHead (s : ℚ) (hs : s ∈ D.shifts) :
      ∃ head ∈ a.heads, head.shift = s ∧ head.phase = lownerLambdaPhase s u ∧
        head.move = armModeRankMove M s := by
    obtain ⟨l, hl⟩ := armHead_mem D M u s hs
    exact ⟨_, hl, rfl, rfl, rfl⟩
  have hShifts (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) : t.1 ∈ D.shifts := by
    simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
      (List.mem_map.mpr ⟨t, ht, rfl⟩ : t.1 ∈ D.collectedTerms.map Prod.fst)
  have hZero : j = 0 := by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hD.2.1
    obtain ⟨head, hMem, hShift, hPhase, hMove⟩ := hHead t.1 (hShifts t ht)
    let q := head.phase - head.move * (n : ℚ) / p
    have hPhase₁ : head.phase ≤ 1 := by
      rw [hPhase, lownerLambdaPhase]
      exact (div_le_one (by exact_mod_cast t.1.den_pos)).mpr
        (by exact_mod_cast (lownerLambdaPoleIndex_bounds t.1 u).2)
    have hG : 0 ≤ head.move := by rw [hMove]; exact armModeRankMove_nonneg M hM' _
    have hQ₁ : q ≤ 1 := (sub_le_self _ (by positivity)).trans hPhase₁
    have hQFloor : ⌊q⌋ ≤ 1 := by simpa only [Int.floor_one] using Int.floor_mono hQ₁
    obtain ⟨hJ, _⟩ := armClass_early_head D M hn hp.pos i w σ j b deleted hw hg hRead hEarly head hMem
    change (j : ℤ) - ⌊q⌋ + (if q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p then 1 else 0) ≤ 0 at hJ
    by_cases h : ⌊q⌋ = 1
    · have hQ : q = 1 := le_antisymm hQ₁ ((Int.le_floor).mp h.ge)
      have hs : (0 : ℚ) < (σ.val : ℚ) / p :=
        div_pos (by linarith only [hLeft]) (by exact_mod_cast hp.pos)
      simp [hQ, hs] at hJ
      omega
    · split at hJ <;> omega
  refine ⟨hZero, ?_⟩
  intro t ht k hk hPole
  let s := t.1
  let g := armModeRankMove M s
  let q := lownerLambdaPhase s u - g * (n : ℚ) / p
  obtain ⟨hShiftPos, hShiftLe, _⟩ := hD.2.2.2.1 t ht
  obtain ⟨head, hMem, _, hPhase, hMove⟩ := hHead s (hShifts t ht)
  obtain ⟨hJ, hCut⟩ := armClass_early_head D M hn hp.pos i w σ j b deleted hw hg hRead hEarly head hMem
  rw [hPhase, hMove] at hJ hCut
  let G := armModeMoveAt M n s
  let N := σ.val + p * j
  have hHeight := (armNative_prime_height D M hn hp hLarge).2 t ht
  have hClass := armPrimeClass_modEq D s (hShifts t ht) p
  have hu : u.Coprime s.den := by
    apply (ZMod.isUnit_iff_coprime u s.den).mp
    rw [← (ZMod.natCast_eq_natCast_iff p u s.den).mpr hClass]
    exact (ZMod.isUnit_iff_coprime p s.den).mpr
      ((hp.coprime_iff_not_dvd).mpr hHeight.2.1)
  have hNon : (s.den : ℤ) * ((k + G : ℕ) : ℤ) + s.num ≠ 0 := by
    have hz : 0 < s.num := (Rat.num_pos).mpr hShiftPos
    positivity
  obtain ⟨l, hl⟩ := (armPhysical_pole_iff s hHeight.1 hu hClass hNon).mp hPole
  have hh : (p : ℚ) * (lownerLambdaPhase s u + l) - (G : ℚ) - s < N := by
    rw [← hl]
    exact_mod_cast hk
  have hLe₂ : (1 : ℚ) ≤ 2 := by norm_num
  have hCount := (armFolded_native_pole_before s g n p u σ.val j l hn hp.pos hShiftPos.le hShiftLe
    (armModeRankMove_nonneg M hM' _) (hLe₂.trans_lt hLeft) (hLe₂.trans_lt hRight) (hLe₂.trans_lt hCut)).mp hh
  change l < ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p then 1 else 0).toNat at hCount
  change (j : ℤ) - ⌊q⌋ + (if q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p then 1 else 0) ≤ 0 at hJ
  omega

/-- When a retained node is early, the unscaled native diagonal is
integral. The centre and all increments are actual Gauss-frame values. -/
theorem armNative_early_diagonal (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (deleted : List ℕ) (q : ℕ)
    (hCentre : 0 ≤ gaussVal p Unit (betaGaussX p - (armModeOffsetAt D M n : GaussK p Unit)))
    (hNo : ∀ t ∈ D.collectedTerms, ∀ k < q, ¬ lownerPoleAt p (k + armModeMoveAt M n t.1) t.1) :
    0 ≤ gaussVal p Unit ((armNativeFrame D M n deleted (betaGaussX p)).d (q : ℤ)) := by
  let K := GaussK p Unit
  let v := gaussVal p Unit
  let data : RatData K := RatData.ofTerms (armModeTermsAt D M n)
  let centre : K := betaGaussX p - (armModeOffsetAt D M n : K)
  have hp : p.Prime := Fact.out
  have hpv := gaussVal_padicVal p Unit
  have hHeight := (armNative_prime_height D M hn hp hLarge).2
  change 0 ≤ v ((frameOfCell data centre n (armModeSuffixAt M n) deleted).d (q : ℤ))
  rw [frameOfCell_d, mul_one, sub_zero]
  refine (le_min hCentre ?_).trans (v.map_add _ _)
  apply v.map_le_sum
  intro k hk
  rw [RatData.dr, show data.q = 0 from rfl, Polynomial.derivative_zero, Polynomial.eval_zero, add_zero]
  apply v_list_sum_nonneg
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  simp only [data, RatData.ofTerms, armModeTermsAt, List.map_map] at ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  have hShift : (k : K) + ((a.1 : K) + (armModeMoveAt M n a.1 : K)) =
      ((k + armModeMoveAt M n a.1 : ℕ) : K) + (a.1 : K) := by
    push_cast
    ring
  have hS := lownerShiftUnit hpv a.1 (hHeight a ha).2.1 _
    (hNo a ha k (mem_range.mp hk))
  have hUnit : v ((k : K) + ((a.1 : K) + (armModeMoveAt M n a.1 : K))) = 0 := by
    rw [hShift]
    exact hS
  have hC := lownerRatIntegral hpv a.2.2 (hHeight a ha).2.2.1
  have hO := hpv.nat_nonneg a.2.1
  simpa [Function.comp_apply, AddValuation.map_mul, AddValuation.map_neg,
    AddValuation.map_inv, AddValuation.map_pow, hUnit] using add_nonneg hO hC

#print axioms armClass_early_no_poles
#print axioms armNative_early_diagonal

end CatalanCore.Uniform.Content.Generic.UR
