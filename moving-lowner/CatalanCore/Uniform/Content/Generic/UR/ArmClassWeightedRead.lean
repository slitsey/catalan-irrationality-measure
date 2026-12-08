module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassGaussCandidate
public import CatalanCore.Uniform.Content.Generic.UR.ArmFibreWeighted
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeWindows
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassEarlyNative
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

private theorem armCountedWindowFibre_parity (a : LownerArmClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) {r s : ℕ} (h : r % 2 = s % 2) :
    armCountedWindowFibre a i w r = armCountedWindowFibre a i w s := by
  have h' : (r + 1) % 2 = (s + 1) % 2 := by
    rw [Nat.add_mod r, Nat.add_mod s, h]
  let B := armCountedWindowBounds i w
  let digits := armCountedWindowDigit i w a.periods a.prefixes
  let block (l t : ℕ) : ArmFibreClass :=
    ⟨(B.labels l).toFinset, (B.labels t).toFinset,
      fun r c => lownerBlockEntry digits r.val c.val, fun j => (digits j).value,
      fun j => armCountedWindowEarly i w (a.heads.map LownerArmHead.label) j = true,
      lownerArmPaired a.prefixes⟩
  change block (r % 2) ((r + 1) % 2) = block (s % 2) ((s + 1) % 2)
  rw [h, h']

/-- The loss bound from the actual folded windows and the declared deletion
budget, for one bounded layer of rational fibre scores. -/
def armClassWindowError (D : TranslatedArmDesign) (i : LownerFormulaIndex) (limit : ℕ) : ℕ :=
  (i.groups.windows.length * 2) * limit * (5 * (i.groups.interior.length + 2) + D.depth + 2)

set_option maxHeartbeats 1200000 in
/-- The actual native frame reads the weighted rational candidate on the
counted windows, with a fixed debit for the omitted residue strips. -/
theorem armClass_native_weighted_read (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hpOdd : p % 2 = 1)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hSimple : ∀ a ∈ D.collectedTerms, a.2.1 = 1)
    (i : LownerFormulaIndex) (deleted : List ℕ) (hDel : deleted.length ≤ D.depth)
    (level : ArmCountedLevel) (limit : ℕ) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x := (p : ℚ) / n
    ArmClassCutRead a x i → a.lowerEnd < x → a.periods < p →
    (∀ w ∈ i.groups.windows, ∀ b < 2,
      let A := armCountedWindowFibre a i w (b + n)
      armFibreClassHeight A level < p ∧ armFibreCandidateCount A level ≤ limit) →
    (∀ w ∈ i.groups.windows, ∀ j < a.periods,
      let digits := armCountedWindowDigit i w a.periods a.prefixes j
      ¬ p ∣ digits.value.den ∧ ¬ p ∣ digits.derivative.den) →
    let mass (k : Fin i.groups.windows.length × Fin 2) :=
      (n : ℝ) * (i.groups.windows[k.1.val].weight.eval x : ℝ)
    let weight (k : Fin i.groups.windows.length × Fin 2) :=
      armFibreCandidateCount (armCountedWindowFibre a i i.groups.windows[k.1.val] (k.2.val + n)) level
    (⌊(∑ k, mass k * (weight k : ℝ)) -
      2 * (1 + (a.sigma : ℝ)) * (n : ℝ) - armClassWindowError D i limit⌋ : WithTop ℤ) ≤
      armNativeValuation D M n deleted p := by
  classical
  dsimp only
  intro hRead hAbove hPeriod hHeight hDen
  have hp : p.Prime := Fact.out
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  let α := Fin i.groups.windows.length × Fin 2
  let good (k : α) := armClassGoodResidues i n p deleted i.groups.windows[k.1.val] k.2.val
  let mass (k : α) := (n : ℝ) * (i.groups.windows[k.1.val].weight.eval x : ℝ)
  let weight (k : α) := armFibreCandidateCount
    (armCountedWindowFibre a i i.groups.windows[k.1.val] (k.2.val + n)) level
  let classes (σ : Fin p) : Option ArmFibreClass :=
    if h : ∃ k : α, σ ∈ good k then
      some (armCountedWindowFibre a i i.groups.windows[(Classical.choose h).1.val] (σ.val + n))
    else none
  let score (σ : Fin p) := ((classes σ).map (armFibreCandidateCount · level)).getD 0
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let E := 5 * (i.groups.interior.length + 2) + D.depth + 2
  have hDisj : (Set.univ : Set α).PairwiseDisjoint good := armClass_good_disjoint deleted hRead
  have hChoice (k : α) (σ : Fin p) (hg : σ ∈ good k) :
      classes σ = some (armCountedWindowFibre a i i.groups.windows[k.1.val] (σ.val + n)) := by
    have h : ∃ j : α, σ ∈ good j := ⟨k, hg⟩
    have he : Classical.choose h = k := by
      by_contra! hn
      exact (Finset.disjoint_left.mp (hDisj (Set.mem_univ _) (Set.mem_univ _) hn))
        (Classical.choose_spec h) hg
    simp only [classes, dif_pos h, he]
  have hParity (k : α) (σ : Fin p) (hg : σ ∈ good k) :
      armCountedWindowFibre a i i.groups.windows[k.1.val] (σ.val + n) =
        armCountedWindowFibre a i i.groups.windows[k.1.val] (k.2.val + n) := by
    apply armCountedWindowFibre_parity
    have h := (armClass_good_data hg).2.1
    rw [Nat.add_mod σ.val, Nat.add_mod k.2.val, h, Nat.mod_eq_of_lt k.2.isLt]
  have hDet := armClass_native_candidate D M hD hM hn hpOdd hLarge hSimple i deleted classes level
    hRead hAbove hPeriod (by
      intro σ A hu
      by_cases h : ∃ k : α, σ ∈ good k
      · let k := Classical.choose h
        have hg : σ ∈ good k := Classical.choose_spec h
        have hk : i.groups.windows[k.1.val] ∈ i.groups.windows := List.getElem_mem _
        have hA := Option.some.inj (hu.symm.trans (hChoice k σ hg))
        refine ⟨armFibreCalibrated_of_height A level ?_, _, hk, k.2.val, hg, hA,
          hDen _ hk⟩
        rw [hA, hParity k σ hg]
        exact (hHeight _ hk k.2.val k.2.isLt).1
      · simp [classes, h] at hu)
  have hCuts : (armClassPhysicalCuts i x).card ≤ i.groups.interior.length + 2 := by
    unfold armClassPhysicalCuts
    refine (List.toFinset_card_le _).trans ?_
    simp only [List.length_map, List.length_cons, List.length_append, List.length_nil]
    omega
  have hBad : (armResidueBad (armClassPhysicalCuts i x) n p 2 deleted).card + 2 ≤ E := by
    have h := (armResidueBad_card (armClassPhysicalCuts i x) n p 2 deleted).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hCuts) hDel)
    dsimp only [E]
    simpa only [mul_comm _ 5] using Nat.add_le_add_right h 2
  have hSize (k : α) :
      mass k - (E : ℝ) ≤ ((good k).card : ℝ) := by
    have hk : i.groups.windows[k.1.val] ∈ i.groups.windows := List.getElem_mem _
    have h := armClass_good_width (deleted := deleted) hn hp.pos k.2.isLt hRead hk
    have hb : (((armResidueBad (armClassPhysicalCuts i x) n p 2 deleted).card : ℝ) + 2) ≤ (E : ℝ) := by
      exact_mod_cast hBad
    exact (sub_le_sub_left hb _).trans h
  have hMode := hD.2.2.2.2.2 M hM
  have hDebit : ((2 * F.n : ℕ) : ℝ) ≤ 2 * (1 + (a.sigma : ℝ)) * (n : ℝ) := by
    have hs : (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n :=
      Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hMode).le (by positivity))
    have hn' := armNative_size D M (betaGaussX p) n deleted
    have hFin : (F.n : ℚ) ≤ (n : ℚ) + armModeSuffixAt M n := by exact_mod_cast hn'
    have hSig : a.sigma = armModeRankSuffix M := by
      change (lownerArmClass D M u).sigma = _
      rw [lownerArmClass]
      rfl
    rw [hSig]
    exact_mod_cast (show (2 : ℚ) * F.n ≤ 2 * (1 + armModeRankSuffix M) * n by linarith only [hFin, hs])
  have h := armResidue_weighted_floor (Finset.univ : Finset α) good mass weight score
    (L := limit) (debit := 2 * F.n) (E := (E : ℝ)) (by positivity)
    (by simpa only [Finset.coe_univ] using hDisj)
    (fun k _ => hSize k)
    (fun k _ => (hHeight _ (List.getElem_mem _) k.2.val k.2.isLt).2)
    (fun k _ σ hσ => by simp only [score, hChoice k σ hσ, Option.map_some, Option.getD_some,
      hParity k σ hσ, weight, le_refl])
    hDebit hDet
  simpa only [armClassWindowError, α, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mass, weight, E] using h

private theorem armCountedWindowFibreOf_parity (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (N : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    {r s : ℕ} (h : r % 2 = s % 2) :
    armCountedWindowFibreOf i w N heads sources r = armCountedWindowFibreOf i w N heads sources s := by
  have h' : (r + 1) % 2 = (s + 1) % 2 := by rw [Nat.add_mod r, Nat.add_mod s, h]
  dsimp only [armCountedWindowFibreOf]
  rw [h, h']

/-- The two parity classes cut out by distinct projected windows are
disjoint even when the omission strips come from a finer cut index. -/
private theorem armCountedGood_disjoint (fine i : LownerFormulaIndex) (n p : ℕ) (deleted : List ℕ)
    (hOrdered : (i.groups.bottom :: (i.groups.interior ++ [i.groups.top])).Pairwise
      (fun f g => f.form.eval ((p : ℚ) / n) < g.form.eval ((p : ℚ) / n))) :
    (Set.univ : Set (Fin i.groups.windows.length × Fin 2)).PairwiseDisjoint
      (fun j => armClassGoodResidues fine n p deleted i.groups.windows[j.1.val] j.2.val) := by
  intro f _ g _ hne
  apply Finset.disjoint_left.mpr
  intro σ hf hg
  obtain ⟨_, hpF, hloF, hhiF⟩ := armClass_good_data hf
  obtain ⟨_, hpG, hloG, hhiG⟩ := armClass_good_data hg
  have hIndex : f.1 ≠ g.1 := fun he => hne (Prod.ext he (Fin.ext (hpF.symm.trans hpG)))
  have hs := armCutWindows_ordered i.groups ((p : ℚ) / n) hOrdered
  have hGap {j k : Fin i.groups.windows.length} (hjk : j < k) :
      (n : ℝ) * (i.groups.windows[j.val].upper.form.eval ((p : ℚ) / n) : ℝ) ≤
        (n : ℝ) * (i.groups.windows[k.val].lower.form.eval ((p : ℚ) / n) : ℝ) :=
    mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (hs.rel_getElem_of_lt j.isLt k.isLt hjk)) (by positivity)
  rcases lt_or_gt_of_ne hIndex with h | h
  · exact ((hhiF.trans_le (hGap h)).trans hloG).false
  · exact ((hhiG.trans_le (hGap h)).trans hloF).false

private theorem armCountedGood_width (fine i : LownerFormulaIndex) {n p : ℕ}
    {deleted : List ℕ} {w : LownerFormulaWindow} {b : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hb : b < 2)
    (hBottom : i.groups.bottom.form = lownerBottomForm)
    (hTop : i.groups.top.form = lownerTopForm)
    (hOrdered : (i.groups.bottom :: (i.groups.interior ++ [i.groups.top])).Pairwise
      (fun f g => f.form.eval ((p : ℚ) / n) < g.form.eval ((p : ℚ) / n)))
    (hw : w ∈ i.groups.windows) :
    let x := (p : ℚ) / n
    (n : ℝ) * (w.weight.eval x : ℝ) -
      (((armResidueBad (armClassPhysicalCuts fine x) n p 2 deleted).card : ℝ) + 2) ≤
      ((armClassGoodResidues fine n p deleted w b).card : ℝ) := by
  let x := (p : ℚ) / n
  have hB : i.groups.bottom.form.eval x = 0 := by simp [hBottom, lownerBottomForm, Form.eval]
  have hT : i.groups.top.form.eval x = x := by simp [hTop, lownerTopForm, Form.eval]
  obtain ⟨hL, hLU, hU⟩ := armCutWindow_range i.groups x w hOrdered hw
  rw [hB] at hL
  rw [hT] at hU
  have hN : (n : ℚ) * x = p := by
    simpa only [one_mul, mul_one] using armClass_rank_mul n p hn 1
  have hp' : (n : ℝ) * (w.upper.form.eval x : ℝ) ≤ p := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hU (show (0 : ℚ) ≤ n by positivity)).trans_eq hN
  have h := armGoodResidues_card hp hb (Rat.cast_nonneg.mpr hL) (Rat.cast_le.mpr hLU.le)
    hp' (armResidueBad (armClassPhysicalCuts fine x) n p 2 deleted)
  dsimp only
  rw [armCutWindow_weight, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, ← mul_div_assoc]
  exact h

/-- The finite strip debit uses the cut set that was actually omitted, while
the number of weighted terms uses the formula's projected windows. -/
def armCountedWindowError (D : TranslatedArmDesign) (fine i : LownerFormulaIndex) (limit : ℕ) : ℕ :=
  (i.groups.windows.length * 2) * limit * (5 * (fine.groups.interior.length + 2) + D.depth + 2)

set_option maxHeartbeats 1200000 in
theorem armClass_native_counted_weighted (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p d : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hd : 0 < d) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (hOrder : ∀ t ∈ D.collectedTerms, ∀ k < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 → t.2.1 ≤ d)
    (fine i : LownerFormulaIndex) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (deleted : List ℕ) (hDel : deleted.length ≤ D.depth) (level : ArmCountedLevel) (limit : ℕ) :
    let a := lownerArmClass D M (p : ZMod (armConductor D)).val
    let x := (p : ℚ) / n
    let α := Fin i.groups.windows.length × Fin 2
    let good (k : α) := armClassGoodResidues fine n p deleted i.groups.windows[k.1.val] k.2.val
    let fibre (w : LownerFormulaWindow) (b : ℕ) :=
      armCountedWindowFibreOf i w a.periods heads sources (b + n)
    a.lowerEnd < x → a.periods < p →
    i.groups.bottom.form = lownerBottomForm → i.groups.top.form = lownerTopForm →
    (i.groups.bottom :: (i.groups.interior ++ [i.groups.top])).Pairwise
      (fun f g => f.form.eval x < g.form.eval x) →
    (∀ k : α, armFibreClassHeight (fibre i.groups.windows[k.1.val] k.2.val) level < p ∧
      armFibreCandidateCount (fibre i.groups.windows[k.1.val] k.2.val) level ≤ limit) →
    (∀ k : α, ∀ σ ∈ good k,
      let w := i.groups.windows[k.1.val]
      let digits := armCountedWindowDigit i w a.periods sources
      ArmCountedFibreAt D M n p d deleted σ (fibre w σ.val) digits ∧
        ∀ j < a.periods, (¬ p ∣ (digits j).value.den) ∧ (¬ p ∣ (digits j).derivative.den)) →
    let mass (k : α) := (n : ℝ) * (i.groups.windows[k.1.val].weight.eval x : ℝ)
    let weight (k : α) := armFibreCandidateCount (fibre i.groups.windows[k.1.val] k.2.val) level
    (⌊(∑ k, mass k * (weight k : ℝ)) -
      ((d : ℝ) + 1) * (1 + (a.sigma : ℝ)) * (n : ℝ) -
      armCountedWindowError D fine i limit⌋ : WithTop ℤ) ≤ armNativeValuation D M n deleted p := by
  classical
  dsimp only
  intro hAbove hPeriod hBottom hTop hOrdered hHeight hPhysical
  have hp : p.Prime := Fact.out
  let a := lownerArmClass D M (p : ZMod (armConductor D)).val
  let x := (p : ℚ) / n
  let α := Fin i.groups.windows.length × Fin 2
  let good (k : α) := armClassGoodResidues fine n p deleted i.groups.windows[k.1.val] k.2.val
  let fibre (k : α) (r : ℕ) :=
    armCountedWindowFibreOf i i.groups.windows[k.1.val] a.periods heads sources (r + n)
  let mass (k : α) := (n : ℝ) * (i.groups.windows[k.1.val].weight.eval x : ℝ)
  let weight (k : α) := armFibreCandidateCount (fibre k k.2.val) level
  let classes (σ : Fin p) : Option ArmFibreClass :=
    if h : ∃ k : α, σ ∈ good k then some (fibre (Classical.choose h) σ.val) else none
  let score (σ : Fin p) := ((classes σ).map (armFibreCandidateCount · level)).getD 0
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let E := 5 * (fine.groups.interior.length + 2) + D.depth + 2
  have hDisj : (Set.univ : Set α).PairwiseDisjoint good :=
    armCountedGood_disjoint fine i n p deleted hOrdered
  have hChoice (k : α) (σ : Fin p) (hg : σ ∈ good k) : classes σ = some (fibre k σ.val) := by
    have h : ∃ j : α, σ ∈ good j := ⟨k, hg⟩
    have he : Classical.choose h = k := by
      by_contra! hn
      exact (Finset.disjoint_left.mp (hDisj (Set.mem_univ _) (Set.mem_univ _) hn))
        (Classical.choose_spec h) hg
    simp only [classes, dif_pos h, he]
  have hParity (k : α) (σ : Fin p) (hg : σ ∈ good k) : fibre k σ.val = fibre k k.2.val := by
    apply armCountedWindowFibreOf_parity
    have h := (armClass_good_data hg).2.1
    rw [Nat.add_mod σ.val, Nat.add_mod k.2.val, h, Nat.mod_eq_of_lt k.2.isLt]
  have hDet := armClass_native_counted_candidate D M hD hM hn hd hLarge hOrder deleted classes level
    hAbove hPeriod (by
      intro σ A hu
      by_cases h : ∃ k : α, σ ∈ good k
      · let k := Classical.choose h
        have hg : σ ∈ good k := Classical.choose_spec h
        have hA := Option.some.inj (hu.symm.trans (hChoice k σ hg))
        subst A
        obtain ⟨hRead, hDen⟩ := hPhysical k σ hg
        refine ⟨armFibreCalibrated_of_height _ level ?_, _, hRead, hDen⟩
        rw [hParity k σ hg]
        exact (hHeight k).1
      · simp [classes, h] at hu)
  have hCuts : (armClassPhysicalCuts fine x).card ≤ fine.groups.interior.length + 2 := by
    unfold armClassPhysicalCuts
    refine (List.toFinset_card_le _).trans ?_
    simp only [List.length_map, List.length_cons, List.length_append, List.length_nil]
    omega
  have hBad : (armResidueBad (armClassPhysicalCuts fine x) n p 2 deleted).card + 2 ≤ E := by
    have h := (armResidueBad_card (armClassPhysicalCuts fine x) n p 2 deleted).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hCuts) hDel)
    dsimp only [E]
    simpa only [mul_comm _ 5] using Nat.add_le_add_right h 2
  have hSize (k : α) : mass k - (E : ℝ) ≤ ((good k).card : ℝ) := by
    have hw : i.groups.windows[k.1.val] ∈ i.groups.windows := List.getElem_mem _
    have h := armCountedGood_width fine i (deleted := deleted) hn hp.pos k.2.isLt
      hBottom hTop hOrdered hw
    have hb : (((armResidueBad (armClassPhysicalCuts fine x) n p 2 deleted).card : ℝ) + 2) ≤
        (E : ℝ) := by exact_mod_cast hBad
    exact (sub_le_sub_left hb _).trans h
  have hMode := hD.2.2.2.2.2 M hM
  have hDebit : ((((d + 1) * F.n : ℕ) : ℝ)) ≤
      ((d : ℝ) + 1) * (1 + (a.sigma : ℝ)) * (n : ℝ) := by
    have hs : (armModeSuffixAt M n : ℚ) ≤ armModeRankSuffix M * n :=
      Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hMode).le (by positivity))
    have hSize := armNative_size D M (betaGaussX p) n deleted
    have hFin : (F.n : ℚ) ≤ (n : ℚ) + armModeSuffixAt M n := by exact_mod_cast hSize
    have hSig : a.sigma = armModeRankSuffix M := by
      change (lownerArmClass D M (p : ZMod (armConductor D)).val).sigma = _
      rw [lownerArmClass]
      rfl
    have hFinR : (F.n : ℝ) ≤ (1 + (a.sigma : ℝ)) * n := by
      rw [hSig]
      exact_mod_cast (show (F.n : ℚ) ≤ (1 + armModeRankSuffix M) * n by linarith only [hFin, hs])
    have hh := mul_le_mul_of_nonneg_left hFinR (show 0 ≤ (d : ℝ) + 1 by positivity)
    push_cast
    rwa [mul_assoc]
  have h := armResidue_weighted_floor (Finset.univ : Finset α) good mass weight score
    (L := limit) (debit := (d + 1) * F.n) (E := (E : ℝ)) (by positivity)
    (by simpa only [Finset.coe_univ] using hDisj)
    (fun k _ => hSize k) (fun k _ => (hHeight k).2)
    (fun k _ σ hσ => by simp only [score, hChoice k σ hσ, Option.map_some, Option.getD_some,
      hParity k σ hσ, weight, le_refl])
    hDebit hDet
  simpa only [armCountedWindowError, α, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, mass, weight, E, fibre] using h

private def armCutGroupTrim (keep : ℕ → Bool) (g : LownerCutGroup) : LownerCutGroup :=
  {g with labels := g.labels.filter keep}

private theorem armCutView_list (groups : LownerCutGroups) (keep : ℕ → Bool) :
    let view := groups.view keep
    view.bottom :: (view.interior ++ [view.top]) =
      (groups.bottom :: ((groups.interior.filter fun g => !(armCutGroupTrim keep g).labels.isEmpty) ++
        [groups.top])).map (armCutGroupTrim keep) := by
  dsimp only
  simp only [LownerCutGroups.view, armCutGroupTrim, List.map_cons, List.map_append, List.map_singleton]
  congr 2
  induction groups.interior with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.filterMap_cons, List.filter_cons, ih]
    cases he : (g.labels.filter keep).isEmpty <;> simp [he, armCutGroupTrim]

/-- Cut projection retains the physical order and the two boundary forms. -/
theorem armCutView_ordered (groups : LownerCutGroups) (keep : ℕ → Bool) (x : ℚ)
    (hOrdered : (groups.bottom :: (groups.interior ++ [groups.top])).Pairwise
      (fun f g => f.form.eval x < g.form.eval x)) :
    let view := groups.view keep
    (view.bottom :: (view.interior ++ [view.top])).Pairwise
      (fun f g => f.form.eval x < g.form.eval x) := by
  dsimp only
  rw [armCutView_list, List.pairwise_map]
  exact hOrdered.sublist (List.Sublist.cons_cons groups.bottom (List.filter_sublist.append_right [groups.top]))

private theorem armCutView_label (groups : LownerCutGroups) (keep : ℕ → Bool) (s : ℕ)
    (hs : keep s = true) (f : Form) :
    let view := groups.view keep
    (∃ g ∈ view.bottom :: (view.interior ++ [view.top]), g.form = f ∧ s ∈ g.labels) ↔
      ∃ g ∈ groups.bottom :: (groups.interior ++ [groups.top]), g.form = f ∧ s ∈ g.labels := by
  dsimp only
  rw [armCutView_list]
  constructor
  · rintro ⟨g, hg, he, hLabel⟩
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hg
    have hSub : List.Sublist (groups.bottom ::
        ((groups.interior.filter fun g => !(armCutGroupTrim keep g).labels.isEmpty) ++ [groups.top]))
        (groups.bottom :: (groups.interior ++ [groups.top])) :=
      List.Sublist.cons_cons groups.bottom (List.filter_sublist.append_right [groups.top])
    exact ⟨old, hSub.subset hOld, he, List.mem_of_mem_filter hLabel⟩
  · rintro ⟨g, hg, he, hLabel⟩
    have hTrim : s ∈ (armCutGroupTrim keep g).labels := List.mem_filter.mpr ⟨hLabel, hs⟩
    have hList : g ∈ groups.bottom ::
        ((groups.interior.filter fun a => !(armCutGroupTrim keep a).labels.isEmpty) ++ [groups.top]) := by
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hg ⊢
      rcases hg with he | hi | he
      · exact Or.inl he
      · refine Or.inr (Or.inl (List.mem_filter.mpr ⟨hi, ?_⟩))
        cases hEmpty : (armCutGroupTrim keep g).labels with
        | nil => simp [hEmpty] at hTrim
        | cons => simp [hEmpty]
      · exact Or.inr (Or.inr he)
    exact ⟨armCutGroupTrim keep g, List.mem_map.mpr ⟨g, hList, rfl⟩, he, hTrim⟩

/-- The bit and distance comparison for any retained cut. Omission uses the
full cut set, so the same separation estimate applies to its projection. -/
theorem armClass_projected_good_source_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {fine : LownerFormulaIndex} {n p u : ℕ} {deleted : List ℕ}
    {w : LownerFormulaWindow} {b : ℕ} {σ : Fin p}
    (hn : 0 < n) (hp : 0 < p) (keep : ℕ → Bool)
    (hr : ArmClassCutRead (lownerArmClass D M u) ((p : ℚ) / n) fine)
    (hw : w ∈ (fine.groups.view keep).windows)
    (hg : σ ∈ armClassGoodResidues fine n p deleted w b)
    (s : LownerCutSource) (hs : s ∈ (lownerArmClass D M u).cuts) (hKeep : keep s.label = true) :
    let q := s.slope + s.intercept / ((p : ℚ) / n)
    fine.floors[s.label]?.getD 0 = ⌊q⌋ ∧
      (w.cutBelow s.label = true ↔ q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p) ∧
      (2 : ℚ) < |(σ.val : ℚ) - p * (q - (⌊q⌋ : ℤ))| := by
  dsimp only
  let x := (p : ℚ) / n
  let y := (σ.val : ℚ) / n
  let q := s.slope + s.intercept / x
  let f := s.cut ⌊q⌋
  let view := fine.groups.view keep
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : 0 < x := div_pos hpQ hnQ
  obtain ⟨hBad, _, hBelow, hAbove⟩ := armClass_good_data hg
  have hL : w.lower.form.eval x < y :=
    (lt_div_iff₀ hnQ).mpr (by simpa only [mul_comm (n : ℚ)] using
      (show (n : ℚ) * w.lower.form.eval x < σ.val by exact_mod_cast hBelow))
  have hU : y < w.upper.form.eval x :=
    (div_lt_iff₀ hnQ).mpr (by simpa only [mul_comm (n : ℚ)] using
      (show (σ.val : ℚ) < (n : ℚ) * w.upper.form.eval x by exact_mod_cast hAbove))
  have hVal : f.eval x = (q - (⌊q⌋ : ℤ)) * x := armCut_eval_fraction s x hx
  have hScale : (n : ℚ) * f.eval x = p * (q - (⌊q⌋ : ℤ)) := by
    rw [hVal]
    exact armClass_rank_mul n p hn _
  have hNorm : f.eval x < y ↔ q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p := by
    change f.eval x < (σ.val : ℚ) / n ↔ _
    rw [lt_div_iff₀ hnQ, mul_comm (f.eval x), hScale, lt_div_iff₀ hpQ, mul_comm (p : ℚ)]
  have hLabel (g : Form) :=
    (armCutView_label fine.groups keep s.label hKeep g).trans (hr.labels s hs g)
  have hBit : w.cutBelow s.label = true ↔ f.eval x < y := by
    rw [armCutWindow_cutBelow view x y w (armCutView_ordered fine.groups keep x hr.ordered) hw hL hU s.label]
    constructor
    · rintro ⟨g, hg, hL, hv⟩
      have he := (hLabel g.form).mp ⟨g, hg, rfl, hL⟩
      simpa only [he] using hv
    · intro hf
      obtain ⟨g, hg, he, hL⟩ := (hLabel f).mpr rfl
      exact ⟨g, hg, hL, by rwa [he]⟩
  have hCut : f.eval x ∈ armClassPhysicalCuts fine x := by
    obtain ⟨g, hg, he, _⟩ := (hr.labels s hs f).mpr rfl
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, by rw [he]⟩)
  have hMargin : (2 : ℚ) < |(σ.val : ℚ) - (n : ℚ) * f.eval x| := by
    exact_mod_cast armResidueBad_margin hBad hCut
  refine ⟨?_, hBit.trans hNorm, by simpa only [hScale] using hMargin⟩
  rw [hr.floors, armClass_cutFloor D M u s hs]
  rfl

/-- The actual alternating frame sides have exactly the counted label
bounds at each retained residue of the window. -/
theorem armClass_native_projected_labels (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {fine : LownerFormulaIndex} {n p u : ℕ} {deleted : List ℕ}
    {w : LownerFormulaWindow} {b : ℕ} {σ : Fin p}
    (hn : 0 < n) (hp : 0 < p) (hpOdd : p % 2 = 1) (hM : M.Covers D.shifts)
    (keep : ℕ → Bool) (hZero : keep 0 = true) (hOne : keep 1 = true)
    (hr : ArmClassCutRead (lownerArmClass D M u) ((p : ℚ) / n) fine)
    (hw : w ∈ (fine.groups.view keep).windows) (hg : σ ∈ armClassGoodResidues fine n p deleted w b) :
    let B := lownerWindowLabelBounds w 0 1 (fine.floors[0]?.getD 0) (fine.floors[1]?.getD 0)
    (∀ j : ℕ, σ.val + p * j < n + 2 * armModeSuffixAt M n ↔ j < B.upper) ∧
    ∀ d < 2, ∀ j : ℕ,
      ((σ.val + p * j : ℕ) : ℤ) ∈
        (if d = 0 then rowSet n (armModeSuffixAt M n) deleted else colSet n (armModeSuffixAt M n) deleted) ↔
        j ∈ B.labels ((σ.val + n + d) % 2) := by
  dsimp only
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  let B := lownerWindowLabelBounds w 0 1 (fine.floors[0]?.getD 0) (fine.floors[1]?.getD 0)
  obtain ⟨hLeft, hRight, hDeleted⟩ := armClass_good_endpoints hn hr hg
  have hCore := armClass_projected_good_source_cut D M hn hp keep hr hw hg ⟨0, 0, 1⟩
    (by simp [LownerArmClass.cuts]) hZero
  have hSuffix := armClass_projected_good_source_cut D M hn hp keep hr hw hg ⟨1, 0, a.upper⟩
    (by simp [a, LownerArmClass.cuts]) hOne
  let q₀ := (1 : ℚ) / x
  let q₁ := a.upper / x
  have h₀ : fine.floors[0]?.getD 0 = ⌊q₀⌋ ∧
      (w.cutBelow 0 = true ↔ q₀ - (⌊q₀⌋ : ℤ) < (σ.val : ℚ) / p) ∧
      (2 : ℚ) < |(σ.val : ℚ) - p * (q₀ - (⌊q₀⌋ : ℤ))| := by
    simpa only [q₀, zero_add] using hCore
  have h₁ : fine.floors[1]?.getD 0 = ⌊q₁⌋ ∧
      (w.cutBelow 1 = true ↔ q₁ - (⌊q₁⌋ : ℤ) < (σ.val : ℚ) / p) ∧
      (2 : ℚ) < |(σ.val : ℚ) - p * (q₁ - (⌊q₁⌋ : ℤ))| := by
    simpa only [q₁, zero_add] using hSuffix
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hN₀ : (p : ℚ) * q₀ = n := by
    dsimp [q₀, x]
    rw [div_div_eq_mul_div, one_mul, mul_comm (p : ℚ), div_mul_cancel₀ _ hpQ]
  have hN₁ : (p : ℚ) * q₁ = (1 + 2 * armModeRankSuffix M) * n := by
    have hA : a.upper = 1 + 2 * armModeRankSuffix M := by
      change (lownerArmClass D M u).upper = _
      rw [LownerArmClass.upper, lownerArmClass]
      rfl
    dsimp only [q₁, x]
    rw [hA, div_div_eq_mul_div, mul_comm (p : ℚ), div_mul_cancel₀ _ hpQ]
  have hAbs₀ : |(n : ℚ) - p * q₀| ≤ 2 := by simp [hN₀]
  have hAbs₁ : |((n + 2 * armModeSuffixAt M n : ℕ) : ℚ) - p * q₁| ≤ 2 := by
    rw [hN₁]
    exact armMode_suffix_endpoint_error M hM n
  have hL (j : ℕ) : σ.val + p * j < n ↔ j < B.lower := by
    have h := armFolded_endpoint_lt q₀ n p σ.val j 2 hp (by norm_num) hLeft hRight h₀.2.2 hAbs₀
    simpa only [B, lownerWindowLabelBounds, lownerWindowLabelBound, h₀.1, h₀.2.1] using h
  have hU (j : ℕ) : σ.val + p * j < n + 2 * armModeSuffixAt M n ↔ j < B.upper := by
    have h := armFolded_endpoint_lt q₁ (n + 2 * armModeSuffixAt M n) p σ.val j 2 hp (by norm_num)
      hLeft hRight h₁.2.2 hAbs₁
    simpa only [B, lownerWindowLabelBounds, lownerWindowLabelBound, h₁.1, h₁.2.1] using h
  refine ⟨hU, ?_⟩
  intro d hd j
  exact armFolded_native_labels n (armModeSuffixAt M n) p σ.val d deleted B hpOdd hd hL hU hDeleted j

private theorem armClass_reached_early_head (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (σ : Fin p) (j : ℕ) (hLeft : (1 : ℚ) < σ.val) (hRight : (1 : ℚ) < (p : ℚ) - σ.val)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) :
    let u := (p : ZMod (armConductor D)).val
    let s := t.1
    let g := armModeRankMove M s
    let q := lownerLambdaPhase s u - g * (n : ℚ) / p
    ((j : ℤ) - ⌊q⌋ + (if q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p then 1 else 0) ≤ 0) →
    1 < |(σ.val : ℚ) - p * (q - (⌊q⌋ : ℤ))| →
    ∀ k < σ.val + p * j, ¬ lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 := by
  dsimp only
  intro hJ hCut k hk hPole
  let u := (p : ZMod (armConductor D)).val
  let s := t.1
  let g := armModeRankMove M s
  let q := lownerLambdaPhase s u - g * (n : ℚ) / p
  let G := armModeMoveAt M n s
  obtain ⟨hs, hs₁, _⟩ := hD.2.2.2.1 t ht
  have hShift : s ∈ D.shifts := by
    simpa only [TranslatedArmDesign.shifts, List.mem_eraseDups] using
      (List.mem_map.mpr ⟨t, ht, rfl⟩ : s ∈ D.collectedTerms.map Prod.fst)
  have hHeight := (armNative_prime_height D M hn hp hLarge).2 t ht
  have hClass := armPrimeClass_modEq D s hShift p
  have hu : u.Coprime s.den := by
    apply (ZMod.isUnit_iff_coprime u s.den).mp
    rw [← (ZMod.natCast_eq_natCast_iff p u s.den).mpr hClass]
    exact (ZMod.isUnit_iff_coprime p s.den).mpr
      ((hp.coprime_iff_not_dvd).mpr hHeight.2.1)
  have hNon : (s.den : ℤ) * ((k + G : ℕ) : ℤ) + s.num ≠ 0 := by
    have hz : 0 < s.num := (Rat.num_pos).mpr hs
    positivity
  obtain ⟨l, hl⟩ := (armPhysical_pole_iff s hHeight.1 hu hClass hNon).mp hPole
  have hh : (p : ℚ) * (lownerLambdaPhase s u + l) - (G : ℚ) - s < (σ.val + p * j : ℕ) := by
    rw [← hl]
    exact_mod_cast hk
  have hCount := (armFolded_native_pole_before s g n p u σ.val j l hn hp.pos hs.le hs₁
    (armModeRankMove_nonneg M (hD.2.2.2.2.2 M hM) _) hLeft hRight hCut).mp hh
  change l < ((j : ℤ) - ⌊q⌋ + if q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p then 1 else 0).toNat at hCount
  change (j : ℤ) - ⌊q⌋ + (if q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p then 1 else 0) ≤ 0 at hJ
  omega

private theorem armCountedEarly_period_zero (q z : ℚ) (j : ℕ) (hq : q ≤ 1) (hz : 0 < z)
    (hj : (j : ℤ) - ⌊q⌋ + (if q - (⌊q⌋ : ℤ) < z then 1 else 0) ≤ 0) : j = 0 := by
  have hf : ⌊q⌋ ≤ 1 := by simpa only [Int.floor_one] using Int.floor_mono hq
  by_cases h : ⌊q⌋ = 1
  · have he : q = 1 := le_antisymm hq ((Int.le_floor).mp h.ge)
    simp [he, hz] at hj
    omega
  · split at hj <;> omega

/-- The actual residue fibre associated with a projected window uses the
maximal-order digits and the early condition on every reached head. -/
theorem armClass_native_projected_fibre (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hOdd : p % 2 = 1) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (fine i : LownerFormulaIndex) (hFloors : i.floors = fine.floors)
    (reached : List ℕ) (d : ℕ) (σ : Fin p) (w : LownerFormulaWindow) (b : ℕ) (deleted : List ℕ)
    (hg : σ ∈ armClassGoodResidues fine n p deleted w b)
    (hw : w ∈ (lownerReachedCutView fine.groups [0, 1] reached).windows) :
    let a := lownerArmClass D M (p : ZMod (armConductor D)).val
    let x := (p : ℚ) / n
    let xR := (p : ℝ) / n
    a.lowerEnd < x → ArmClassCutRead a x fine →
    (∃ head ∈ a.heads, head.label ∈ reached) →
    (∀ head ∈ a.heads, (⟨head.label, head.phase, head.move⟩ : LownerPoleHead).reaches a.upper xR →
      head.label ∈ reached) →
    (∀ head ∈ a.heads, (head.phase : ℝ) * xR - head.move ≠ (a.upper : ℝ)) →
    let sources := lownerDepthPrefixes a.prefixes reached d
    let A := armCountedWindowFibreOf i w a.periods reached sources (σ.val + n)
    ArmCountedFibreAt D M n p d deleted σ A (armCountedWindowDigit i w a.periods sources) := by
  dsimp only
  intro hAbove hRead hExists hReach hOff
  let u := (p : ZMod (armConductor D)).val
  let a := lownerArmClass D M u
  let x := (p : ℚ) / n
  let keep (l : ℕ) := ([0, 1] : List ℕ).contains l || reached.contains l
  let sources := lownerDepthPrefixes a.prefixes reached d
  let A := armCountedWindowFibreOf i w a.periods reached sources (σ.val + n)
  let digits := armCountedWindowDigit i w a.periods sources
  have hMode := hD.2.2.2.2.2 M hM
  obtain ⟨hLeft, hRight, _⟩ := armClass_good_endpoints hn hRead hg
  have hOne₂ : (1 : ℚ) ≤ 2 := by norm_num
  have hL := hOne₂.trans_lt hLeft
  have hR := hOne₂.trans_lt hRight
  have hLabels := armClass_native_projected_labels D M hn hp.pos hOdd hMode keep (by simp [keep])
    (by simp [keep]) hRead hw hg
  have hCut (head : LownerArmHead) (hh : head ∈ a.heads) (hr : head.label ∈ reached) :
      let q := head.phase - head.move / x
      i.floors[head.label]?.getD 0 = ⌊q⌋ ∧
        (w.cutBelow head.label = true ↔ q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p) ∧
        1 < |(σ.val : ℚ) - p * (q - (⌊q⌋ : ℤ))| := by
    have hs : head.cut ∈ a.cuts := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨head, hh, rfl⟩))
    have hk : keep head.cut.label = true := by simp [keep, LownerArmHead.cut, hr]
    obtain ⟨hf, hb, hm⟩ := armClass_projected_good_source_cut D M hn hp.pos keep hRead hw hg
      head.cut hs hk
    simpa only [hFloors, LownerArmHead.cut, neg_div, sub_eq_add_neg] using
      And.intro hf (And.intro hb (hOne₂.trans_lt hm))
  have hNoOff (head : LownerArmHead) (hh : head ∈ a.heads) (hNot : head.label ∉ reached)
      (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (hShift : head.shift = t.1)
      (k : ℕ) (hk : k < n + 2 * armModeSuffixAt M n) :
      ¬ lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 := fun hPole =>
    hNot (hReach head hh
      (armClass_native_pole_reaches D M hD hM hn hp hLarge t ht k hk hPole head hh hShift (hOff head hh)))
  have hDigit (j : ℕ) (hj : σ.val + p * j < n + 2 * armModeSuffixAt M n) :
      (digits j).value = armNativeValueDigit D M p n d ((σ.val + p * j : ℕ) : ℤ) ∧
      (digits j).derivative = armNativeDerivativeDigit D M p n (d + 1) ((σ.val + p * j : ℕ) : ℤ) :=
    armClass_native_reached_window_digit D M hD hM hn hp hLarge i w reached d σ j hj
      hAbove hL hR hCut (fun head hh hNot t ht hShift k hk => by
        simpa only [Nat.add_comm] using hNoOff head hh hNot t ht hShift k (hk.trans hj))
  have hEarlyHead (head : LownerArmHead) (hh : head ∈ a.heads) (hr : head.label ∈ reached)
      (j : ℕ) (he : A.beforePole j) :
      let q := head.phase - head.move * (n : ℚ) / p
      ((j : ℤ) - ⌊q⌋ + (if q - (⌊q⌋ : ℤ) < (σ.val : ℚ) / p then 1 else 0) ≤ 0) ∧
        1 < |(σ.val : ℚ) - p * (q - (⌊q⌋ : ℤ))| := by
    have hj := ((armCountedWindow_early_iff i w reached j).mp he).2 head.label hr
    obtain ⟨hf, hb, hm⟩ := hCut head hh hr
    simp only [hf, hb] at hj
    simpa only [x, div_div_eq_mul_div] using And.intro hj hm
  have hEarlyNode (j : ℕ) (he : A.beforePole j) :
      σ.val + p * j < n + 2 * armModeSuffixAt M n := by
    apply (hLabels.1 j).mpr
    simpa only [armCountedWindowBounds, hFloors] using ((armCountedWindow_early_iff i w reached j).mp he).1
  have hNo (j : ℕ) (he : A.beforePole j) (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms)
      (k : ℕ) (hk : k < σ.val + p * j) :
      ¬ lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 := by
    obtain ⟨head, hh, hShift, _⟩ := armClass_collected_source D M u t ht
    by_cases hr : head.label ∈ reached
    · obtain ⟨_, hPhase, hMove⟩ := armClass_head_data D M u head hh
      rw [hShift] at hPhase hMove
      obtain ⟨hJ, hMgn⟩ := hEarlyHead head hh hr j he
      rw [hPhase, hMove] at hJ hMgn
      exact armClass_reached_early_head D M hD hM hn hp hLarge σ j hL hR t ht hJ hMgn k hk
    · exact hNoOff head hh hr t ht hShift k (hk.trans (hEarlyNode j he))
  have hSecond (hp : A.paired = true) : d = 1 := by
    obtain ⟨s, hs, h1⟩ := List.any_eq_true.mp (show lownerArmPaired sources = true from hp)
    exact ((mem_lownerDepthPrefixes_iff _ _ _ _).mp hs).2.2.symm.trans (beq_iff_eq.mp h1)
  refine ⟨?_, ?_, (fun _ => rfl), (fun _ _ => rfl), ?_, hNo, hDigit, hSecond⟩
  · intro j
    simpa only [A, armCountedWindowFibreOf, armCountedWindowBounds, hFloors,
      List.mem_toFinset, Nat.add_zero, ite_true] using hLabels.2 0 (by decide) j
  · intro j
    simpa only [A, armCountedWindowFibreOf, armCountedWindowBounds, hFloors,
      List.mem_toFinset, Nat.one_ne_zero, ite_false] using hLabels.2 1 (by decide) j
  · intro j he
    obtain ⟨head, hh, hr⟩ := hExists
    obtain ⟨_, hPhase, hMove⟩ := armClass_head_data D M u head hh
    have hQ : head.phase - head.move * (n : ℚ) / p ≤ 1 := by
      apply (sub_le_self _ ?_).trans
      · rw [hPhase]
        exact (div_le_one (by exact_mod_cast head.shift.den_pos)).mpr
          (by exact_mod_cast (lownerLambdaPoleIndex_bounds head.shift u).2)
      · rw [hMove]
        exact div_nonneg (mul_nonneg (armModeRankMove_nonneg M hMode _) (by positivity)) (by positivity)
    have hσ : (0 : ℚ) < (σ.val : ℚ) / p :=
      div_pos (by linarith only [hLeft]) (by exact_mod_cast hp.pos)
    refine ⟨armCountedEarly_period_zero _ _ j hQ hσ (hEarlyHead head hh hr j he).1, ?_⟩
    change (digits j).value = 0
    rw [(hDigit j (hEarlyNode j he)).1]
    dsimp only [armNativeValueDigit, Int.toNat_natCast]
    apply Finset.sum_eq_zero
    intro k hk
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    simp [lownerLambdaLeadingTerm, hNo j he t ht k (Finset.mem_range.mp hk)]

#print axioms armClass_native_projected_fibre

/-- Every strict counted window has ordered physical bounds, including
windows with no retained residue at the prime under consideration. -/
theorem armClass_projected_bounds_mono (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0 < x)
    {i : LownerFormulaIndex} (hr : ArmClassCutRead (lownerArmClass D M u) x i)
    (keep : ℕ → Bool) (hKeep₀ : keep 0 = true) (hKeep₁ : keep 1 = true)
    {w : LownerFormulaWindow} (hw : w ∈ (i.groups.view keep).windows) :
    (armCountedWindowBounds i w).lower ≤ (armCountedWindowBounds i w).upper := by
  let a := lownerArmClass D M u
  let view := i.groups.view keep
  have hOrdered := armCutView_ordered i.groups keep x hr.ordered
  let s₀ : LownerCutSource := ⟨0, 0, 1⟩
  let s₁ : LownerCutSource := ⟨1, 0, a.upper⟩
  have hm₀ : s₀ ∈ a.cuts := by simp [s₀, LownerArmClass.cuts]
  have hm₁ : s₁ ∈ a.cuts := by simp [s₁, LownerArmClass.cuts]
  let q₀ := (1 : ℚ) / x
  let q₁ := a.upper / x
  have f₀ : i.floors[0]?.getD 0 = ⌊q₀⌋ := by
    have h := armClass_cutFloor D M u s₀ hm₀ x
    rw [← hr.floors] at h
    change i.floors[0]? = some ⌊(0 : ℚ) + 1 / x⌋ at h
    simpa only [Option.getD_some, zero_add] using congrArg (·.getD (0 : ℤ)) h
  have f₁ : i.floors[1]?.getD 0 = ⌊q₁⌋ := by
    have h := armClass_cutFloor D M u s₁ hm₁ x
    rw [← hr.floors] at h
    change i.floors[1]? = some ⌊(0 : ℚ) + a.upper / x⌋ at h
    simpa only [zero_add, Option.getD_some] using congrArg (·.getD (0 : ℤ)) h
  have hA : a.upper = 1 + 2 * armModeRankSuffix M := by
    change (lownerArmClass D M u).upper = _
    rw [LownerArmClass.upper, lownerArmClass]
    rfl
  have hq : q₀ ≤ q₁ :=
    div_le_div_of_nonneg_right (by rw [hA]; linarith [armModeRankSuffix_pos M hM]) hx.le
  have hFloor := Int.floor_mono hq
  simp only [armCountedWindowBounds, lownerWindowLabelBounds, lownerWindowLabelBound, f₀, f₁]
  apply Int.toNat_le_toNat
  obtain hlt | he := hFloor.lt_or_eq
  · cases w.cutBelow 0 <;> cases w.cutBelow 1 <;> simp_all <;> omega
  · obtain ⟨y, hyL, hyU⟩ := exists_between (armCutWindow_endpoints view x w hOrdered hw).2.2
    have hBelow (s : LownerCutSource) (hm : s ∈ a.cuts) (hk : keep s.label = true) :
        w.cutBelow s.label = true ↔ (s.cut ⌊s.slope + s.intercept / x⌋).eval x < y := by
      rw [armCutWindow_cutBelow view x y w hOrdered hw hyL hyU s.label]
      have hLabel (f : Form) := (armCutView_label i.groups keep s.label hk f).trans (hr.labels s hm f)
      constructor
      · rintro ⟨g, hg, hs, hv⟩
        have hg' := (hLabel g.form).mp ⟨g, hg, rfl, hs⟩
        simpa only [hg'] using hv
      · intro hv
        obtain ⟨g, hg, hg', hs⟩ := (hLabel _).mpr rfl
        exact ⟨g, hg, hs, by rwa [hg']⟩
    have hv₀ : (s₀.cut ⌊q₀⌋).eval x = (q₀ - (⌊q₀⌋ : ℤ)) * x := by
      simpa only [s₀, q₀, zero_add] using armCut_eval_fraction s₀ x hx
    have hv₁ : (s₁.cut ⌊q₁⌋).eval x = (q₁ - (⌊q₁⌋ : ℤ)) * x := by
      simpa only [s₁, q₁, zero_add] using armCut_eval_fraction s₁ x hx
    have hVal : (s₀.cut ⌊q₀⌋).eval x ≤ (s₁.cut ⌊q₁⌋).eval x := by
      rw [hv₀, hv₁, he]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hq _) hx.le
    have hb₀ : w.cutBelow 0 = true ↔ (s₀.cut ⌊q₀⌋).eval x < y := by
      simpa only [s₀, q₀, zero_add] using hBelow s₀ hm₀ hKeep₀
    have hb₁ : w.cutBelow 1 = true ↔ (s₁.cut ⌊q₁⌋).eval x < y := by
      simpa only [s₁, q₁, zero_add] using hBelow s₁ hm₁ hKeep₁
    have himp : w.cutBelow 1 = true → w.cutBelow 0 = true :=
      fun h => hb₀.mpr (hVal.trans_lt (hb₁.mp h))
    rw [he]
    cases h₀ : w.cutBelow 0 <;> cases h₁ : w.cutBelow 1 <;> simp_all <;> omega

#print axioms armClass_projected_good_source_cut

#print axioms armClass_native_counted_weighted

#print axioms armClass_native_weighted_read

end CatalanCore.Uniform.Content.Generic.UR
