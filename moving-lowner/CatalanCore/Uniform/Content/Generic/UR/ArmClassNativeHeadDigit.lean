module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeWindows
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes
public import CatalanCore.Uniform.Content.Generic.UR.LownerHurwitzPrefixSound
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

private theorem armClass_native_period_lt (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u r p σ j : ℕ) (hr : 0 < r) (hp : 0 < p) (hM : M.Covers D.shifts)
    (hNode : σ + p * j < r + 2 * armModeSuffixAt M r) :
    (σ : ℚ) / p + j < (lownerArmClass D M u).upper / ((p : ℚ) / r) := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hS := armModeRankSuffix_pos M hM
  have hFloor : (armModeSuffixAt M r : ℚ) ≤ armModeRankSuffix M * r :=
    Nat.floor_le (mul_nonneg hS.le (by positivity))
  have hN : (σ : ℚ) + (p : ℚ) * j < (r : ℚ) + 2 * armModeSuffixAt M r := by
    exact_mod_cast hNode
  have hA : (lownerArmClass D M u).upper = 1 + 2 * armModeRankSuffix M := by
    rw [LownerArmClass.upper, lownerArmClass]
    rfl
  have hB : (σ : ℚ) + (p : ℚ) * j < (1 + 2 * armModeRankSuffix M) * r := by
    linarith only [hN, hFloor]
  rw [hA, div_div_eq_mul_div, lt_div_iff₀ hpQ, add_mul, div_mul_cancel₀ _ hpQ.ne']
  simpa only [mul_comm (j : ℚ)] using hB

/-- On a retained node, the counted Hurwitz prefix for one actual translated
head equals both of its exact normalized physical digits. -/
theorem armClass_native_head_digit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow) (σ : Fin p) (j b : ℕ) (deleted : List ℕ)
    (hNode : σ.val + p * j < n + 2 * armModeSuffixAt M n)
    (hw : w ∈ i.groups.windows) (hg : σ ∈ armClassGoodResidues i n p deleted w b)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms)
    (head : LownerArmHead) (hShift : head.shift = t.1) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x := (p : ℚ) / n
    head ∈ a.heads → a.lowerEnd < x → ArmClassCutRead a x i →
    let key := lownerArmDigitCount w head.label j a.periods (i.floors[head.label]?.getD 0)
    let term : LownerHurwitzTerm := ⟨head.label, head.phase, 1, t.2.2⟩
    ((term.prefix a.periods)[key]?.getD LownerDigit.zero) =
      ⟨∑ k ∈ range (σ.val + p * j), lownerLambdaLeadingTerm p
          (armModeMoveAt M n t.1 + k) 1 1 t.1 t.2.2,
        ∑ k ∈ range (σ.val + p * j), lownerLambdaLeadingTerm p
          (armModeMoveAt M n t.1 + k) 2 2 t.1 (-t.2.2)⟩ := by
  dsimp only
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  intro hHead hAbove hRead
  let s := t.1
  let g := armModeRankMove M s
  let θ := lownerLambdaPhase s u
  let q := θ - g * (n : ℚ) / p
  let z := (σ.val : ℚ) / p
  let c := t.2.2
  let key := min a.periods ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < z then 1 else 0).toNat
  have hMode := hD.2.2.2.2.2 M hM
  obtain ⟨hs, hs₁, _⟩ := hD.2.2.2.1 t ht
  obtain ⟨hMem, hpH, hmH⟩ := armClass_head_data D M u head hHead
  have hPha : head.phase = θ := by
    simpa only [θ, s, lownerLambdaPhase, hShift] using hpH
  have hMove : head.move = g := by simpa only [g, s, hShift] using hmH
  have hq : head.cut.slope + head.cut.intercept / x = q := by
    change head.phase + -head.move / ((p : ℚ) / n) = q
    rw [hPha, hMove, neg_div, div_div_eq_mul_div]
    simp only [q, sub_eq_add_neg]
  have hS : head.cut ∈ a.cuts := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨head, hHead, rfl⟩))
  obtain ⟨hFloor, hBit, hCut⟩ := armClass_good_source_cut D M hn hp.pos hRead hw hg head.cut hS
  change i.floors[head.label]?.getD 0 = ⌊head.cut.slope + head.cut.intercept / x⌋ at hFloor
  change w.cutBelow head.label = true ↔ _ at hBit
  rw [hq] at hFloor hBit hCut
  have hK : lownerArmDigitCount w head.label j a.periods (i.floors[head.label]?.getD 0) = key := by
    simp only [lownerArmDigitCount, hFloor, hBit, key, z]
  have hG : 0 ≤ g := armModeRankMove_nonneg M hMode s
  have hCap₀ : z + j < a.upper / x := armClass_native_period_lt D M u n p σ.val j hn hp.pos hMode hNode
  have hCap : z + j + g * (n : ℚ) / p < a.periods := by
    have hA := (armModeClass_domain D M u hMode).1
    have hA0 : 0 ≤ a.upper := by
      have hS := armModeRankSuffix_pos M hMode
      change 0 ≤ (lownerArmClass D M u).upper
      rw [LownerArmClass.upper, lownerArmClass]
      change 0 ≤ 1 + 2 * armModeRankSuffix M
      positivity
    have h := armClass_head_periodCap a head hHead x (z + j) hA hAbove (hMove.symm ▸ hG) hA0 hCap₀
    simpa only [hMove, x, div_div_eq_mul_div] using h
  have hHeadDen := (armNative_prime_height D M hn hp hLarge).2 t ht
  have hS' : s ∈ D.shifts := by simpa only [s, hShift] using hMem
  have hClass := armPrimeClass_modEq D s hS' p
  have hCoprime : u.Coprime s.den := by
    apply (ZMod.isUnit_iff_coprime u s.den).mp
    rw [← (ZMod.natCast_eq_natCast_iff p u s.den).mpr hClass]
    exact (ZMod.isUnit_iff_coprime p s.den).mpr
      ((hp.coprime_iff_not_dvd).mpr hHeadDen.2.1)
  have hEarly (k : ℕ) (hk : k < ⌊g * (n : ℚ)⌋₊) : ¬ lownerPoleAt p k s :=
    armNative_early_no_pole D M hD hM hn hp hLarge hAbove t ht k hk
  obtain ⟨hLeft, hRight, _⟩ := armClass_good_endpoints hn hRead hg
  have hValue := armFolded_native_head_sum s g c head.label n p u σ.val j a.periods 1 hn hp.pos
    hs hs₁ hG hHeadDen.1 hCoprime hClass hEarly ((by norm_num : (1 : ℚ) ≤ 2).trans_lt hLeft)
    ((by norm_num : (1 : ℚ) ≤ 2).trans_lt hRight) ((by norm_num : (1 : ℚ) ≤ 2).trans_lt hCut) hCap
  have hDeriv := armFolded_native_head_sum s g (-c) head.label n p u σ.val j a.periods 2 hn hp.pos
    hs hs₁ hG hHeadDen.1 hCoprime hClass hEarly ((by norm_num : (1 : ℚ) ≤ 2).trans_lt hLeft)
    ((by norm_num : (1 : ℚ) ≤ 2).trans_lt hRight) ((by norm_num : (1 : ℚ) ≤ 2).trans_lt hCut) hCap
  have hPrefix := (lownerHurwitz_prefix_read ⟨head.label, θ, 1, c⟩ a.periods).2 key (min_le_left _ _)
  rw [hPha, hK, hPrefix]
  simp only [Option.getD_some]
  congr 1
  · exact hValue.symm
  · refine (Finset.sum_congr rfl fun k _ => ?_).trans hDeriv.symm
    rw [lownerHurwitz_simple_derivative]
    simp [LownerHurwitzTerm.digit, div_eq_mul_inv, inv_pow, θ]

#print axioms armClass_native_head_digit

end CatalanCore.Uniform.Content.Generic.UR
