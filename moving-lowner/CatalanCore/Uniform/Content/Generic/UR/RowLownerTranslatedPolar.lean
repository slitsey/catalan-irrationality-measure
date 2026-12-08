module

public import Mathlib.Data.List.Sigma
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherCandidates
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaOrdinary
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPencil
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedValuation
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherGExprC15Assignment
import all CatalanCore.Uniform.Content.Generic.UR.LownerRankCopied

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL Finset Copied

section

variable {K : Type*} [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)} {p : ℕ}

private def poleNumerator (a : ℚ) (i : ℕ) : ℤ :=
  (a.den : ℤ) * (i : ℤ) + a.num

private theorem pole_argument (a : ℚ) (i : ℕ) :
    (((i : ℚ) + a : ℚ) : K) = (poleNumerator a i : K) / (a.den : K) := by
  have ha : (a : K) = (a.num : K) / (a.den : K) := by exact_mod_cast a.num_div_den.symm
  rw [Rat.cast_add, Rat.cast_natCast, ha, poleNumerator, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, add_div, mul_comm (a.den : K), mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr a.den_ne_zero

private theorem pole_argument_val (hp : p.Prime) (hpv : PAdicVal v p) (a : ℚ) (i : ℕ)
    (hDen : ¬ p ∣ a.den) (h0 : poleNumerator a i ≠ 0)
    (hspan : (poleNumerator a i).natAbs < p ^ 2) :
    v (((i : ℚ) + a : ℚ) : K) =
      (if (p : ℤ) ∣ poleNumerator a i then 1 else 0) := by
  have hd : v (a.den : K) = 0 :=
    (hpv.nat _ a.den_pos).trans (by rw [multiplicity_eq_zero_of_not_dvd hDen]; rfl)
  rw [pole_argument, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hd, neg_zero, add_zero]
  split
  · rename_i h
    exact translatedLownerInt_one hp hpv h0 h hspan
  · rename_i h
    exact translatedLownerInt_unit hpv h

private def poleDigit (a c : ℚ) (p j n : ℕ) : ℚ :=
  ((List.range n).map fun i =>
    if (p : ℤ) ∣ poleNumerator a i then c / (((i : ℚ) + a) / (p : ℚ)) ^ j
    else 0).sum

private def poleRest (a c : ℚ) (p j n : ℕ) : ℚ :=
  ((List.range n).map fun i =>
    if (p : ℤ) ∣ poleNumerator a i then 0 else c / ((i : ℚ) + a) ^ j).sum

private theorem pole_split (hp : p.Prime) (a c : ℚ) (j n : ℕ) :
    translatedLownerPrefix a c j n =
      poleRest a c p j n + poleDigit a c p j n / (p : ℚ) ^ j := by
  have hpn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hTerm (i : ℕ) :
      c / ((i : ℚ) + a) ^ j =
        (if (p : ℤ) ∣ poleNumerator a i then 0 else c / ((i : ℚ) + a) ^ j) +
          (if (p : ℤ) ∣ poleNumerator a i then c / (((i : ℚ) + a) / p) ^ j else 0) /
            (p : ℚ) ^ j := by
    split_ifs <;> simp only [zero_add, zero_div, add_zero]
    rw [div_pow, div_div_eq_mul_div, mul_comm c, mul_div_assoc]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ hpn)).symm
  unfold translatedLownerPrefix poleDigit poleRest
  rw [if_pos (Int.natCast_nonneg n)]
  simp only [Int.toNat_natCast, bind_pure_comp]
  change (((List.range n).map fun i : ℕ => (i : ℚ)).map (fun i => c / (i + a) ^ j)).sum = _
  have sumDiv (xs : List ℚ) (q : ℚ) : (xs.map (· / q)).sum = xs.sum / q := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, add_div]
  rw [← sumDiv, List.map_map, List.map_map]
  induction List.range n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    nth_rw 1 [hTerm i]
    rw [ih]
    abel

private theorem pole_digits_integral (hp : p.Prime) (hpv : PAdicVal v p)
    (a c : ℚ) (j n : ℕ) (hc : 0 ≤ v (c : K)) (hDen : ¬ p ∣ a.den)
    (hArg : ∀ i < n, poleNumerator a i ≠ 0 ∧ (poleNumerator a i).natAbs < p ^ 2) :
    0 ≤ v (poleRest a c p j n : K) ∧ 0 ≤ v (poleDigit a c p j n : K) := by
  have hpi : Irreducible p := hp
  have hpv1 : v (p : K) = 1 := by rw [hpv.nat _ hp.pos, hpi.multiplicity_self]; rfl
  have hFrac {q : K} (hq : v q = 0) : 0 ≤ v ((c : K) / q ^ j) := by
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hq,
      nsmul_zero, neg_zero, add_zero]
    exact hc
  constructor
  · unfold poleRest
    change 0 ≤ v ((algebraMap ℚ K) ((List.range n).map (fun i =>
      if (p : ℤ) ∣ poleNumerator a i then 0 else c / ((i : ℚ) + a) ^ j)).sum)
    rw [map_list_sum, List.map_map]
    apply translatedLownerListSum_bound 0 le_rfl
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h0, hs⟩ := hArg i (List.mem_range.mp hi)
    dsimp only [Function.comp_apply]
    split
    · simp

    · rename_i h
      have hv := pole_argument_val hp hpv a i hDen h0 hs
      simp only [h, ite_false] at hv
      change 0 ≤ v ((c / ((i : ℚ) + a) ^ j : ℚ) : K)
      rw [Rat.cast_div, Rat.cast_pow]
      exact hFrac hv
  · unfold poleDigit
    change 0 ≤ v ((algebraMap ℚ K) ((List.range n).map (fun i =>
      if (p : ℤ) ∣ poleNumerator a i then c / (((i : ℚ) + a) / p) ^ j else 0)).sum)
    rw [map_list_sum, List.map_map]
    apply translatedLownerListSum_bound 0 le_rfl
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h0, hs⟩ := hArg i (List.mem_range.mp hi)
    dsimp only [Function.comp_apply]
    split
    · rename_i h
      have hv := pole_argument_val hp hpv a i hDen h0 hs
      simp only [h, ite_true] at hv
      have hq : v ((((i : ℚ) + a : ℚ) : K) / (p : K)) = 0 := by
        rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hv, hpv1]
        rfl
      change 0 ≤ v ((c / (((i : ℚ) + a) / p) ^ j : ℚ) : K)
      rw [Rat.cast_div, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast]
      exact hFrac hq
    · simp

private def cosetMove (S : CauchyScheme) (P : CauchyRankParams) (k : ℕ) (s : ℚ) : ℕ :=
  let g := P.geometryAt k
  ((S.terms.zipIdx.find? (fun t => t.1.1 = s)).map
    (fun t => P.move g.commonRank g.mode t.2)).getD 0

private theorem cosetMove_eq (S : CauchyScheme) (P : CauchyRankParams) (k : ℕ)
    (hs : translatedLownerSharedMoves S P (P.geometryAt k).commonRank (P.geometryAt k).mode)
    {a : (ℚ × ℕ × ℚ) × ℕ} (ha : a ∈ S.terms.zipIdx) :
    cosetMove S P k a.1.1 = P.move (P.geometryAt k).commonRank (P.geometryAt k).mode a.2 := by
  unfold cosetMove
  dsimp only
  cases h : S.terms.zipIdx.find? (fun t => decide (t.1.1 = a.1.1)) with
  | none => exact ((List.find?_eq_none.mp h) a ha (by simp)).elim
  | some b =>
    have hb := List.mem_of_find?_eq_some h
    have hh := List.find?_some (p := fun (t : (ℚ × ℕ × ℚ) × ℕ) => decide (t.1.1 = a.1.1)) h
    have he : b.1.1 = a.1.1 := of_decide_eq_true hh
    rw [Option.map_some, Option.getD_some]
    exact hs b hb a ha he

private def coeffKey (a : (ℚ × ℕ × ℚ) × ℕ) : ℚ × ℕ := (a.1.1, a.1.2.1)

private theorem active_fibre (S : CauchyScheme) (s : ℚ × ℕ) (hs : s ∈ lownerActiveTerms S) :
    ∃ a ∈ S.terms.zipIdx, coeffKey a = s := by
  have hm := (Finset.mem_filter.mp hs).1
  rw [List.mem_toFinset, List.mem_map] at hm
  obtain ⟨a, ha, rfl⟩ := hm
  rw [← List.zipIdx_map_fst 0 S.terms, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨b, hb, rfl⟩

private theorem group_coefficients (S : CauchyScheme) (P : CauchyRankParams) (k : ℕ)
    (hs : translatedLownerSharedMoves S P (P.geometryAt k).commonRank (P.geometryAt k).mode)
    (V : ℚ → ℕ → ℕ → ℚ) :
    ((S.terms.zipIdx.map fun a => a.1.2.2 *
      V a.1.1 a.1.2.1 (P.move (P.geometryAt k).commonRank (P.geometryAt k).mode a.2))).sum =
      ∑ s ∈ lownerActiveTerms S, S.netCoeff s.1 s.2 * V s.1 s.2 (cosetMove S P k s.1) := by
  classical
  let raw := S.terms.zipIdx
  let terms := raw.toFinset
  let keys := (S.terms.map fun t => (t.1, t.2.1)).toFinset
  let f : (ℚ × ℕ × ℚ) × ℕ → ℚ := fun a =>
    a.1.2.2 * V a.1.1 a.1.2.1 (P.move (P.geometryAt k).commonRank (P.geometryAt k).mode a.2)
  have hn : raw.Nodup := List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd S.terms)
  have hKey (a : (ℚ × ℕ × ℚ) × ℕ) (ha : a ∈ terms) : coeffKey a ∈ keys := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a.1, rank_zip_mem
      (List.mem_toFinset.mp ha), rfl⟩)
  have hnet (s : ℚ × ℕ) : (∑ a ∈ terms.filter (fun a => coeffKey a = s), a.1.2.2) =
      S.netCoeff s.1 s.2 := by
    have hPred (a : (ℚ × ℕ × ℚ) × ℕ) :
        coeffKey a = s ↔ a.1.1 = s.1 ∧ a.1.2.1 = s.2 := by
      cases s
      simp only [coeffKey, Prod.mk.injEq]
    rw [show terms.filter (fun a => coeffKey a = s) =
        (raw.filter (fun a => a.1.1 = s.1 ∧ a.1.2.1 = s.2)).toFinset by
      ext a; simp [terms, hPred]]
    rw [List.sum_toFinset _ (hn.filter _)]
    unfold CauchyScheme.netCoeff
    rw [← List.zipIdx_map_fst 0 S.terms, List.filter_map, List.map_map]
    rfl
  change (raw.map f).sum = _
  rw [← List.sum_toFinset _ hn, ← Finset.sum_fiberwise_of_maps_to (g := coeffKey) hKey f]
  calc
    (∑ s ∈ keys, ∑ a ∈ terms.filter (fun a => coeffKey a = s), f a) =
        ∑ s ∈ keys, S.netCoeff s.1 s.2 * V s.1 s.2 (cosetMove S P k s.1) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← hnet, sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp ha
      have hm' := List.mem_toFinset.mp hm
      have hG := cosetMove_eq S P k hs hm'
      rcases s with ⟨s, j⟩
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      simpa only [f, h₁, h₂] using congrArg (fun n => a.1.2.2 * V s j n) hG.symm
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro s hs₁ hs₂
      have hn : S.netCoeff s.1 s.2 = 0 := by
        by_contra h
        exact hs₂ (Finset.mem_filter.mpr ⟨hs₁, h⟩)
      simp [hn]

private def powerFor (d : Bool) (j : ℕ) : ℕ := j + if d then 1 else 0

private def coeffFor (d : Bool) (j : ℕ) (c : ℚ) : ℚ :=
  (if d then -(j : ℚ) else 1) * c

private theorem prefix_linear (a c : ℚ) (j n : ℕ) :
    translatedLownerPrefix a c j n = c * translatedLownerPrefix a 1 j n := by
  unfold translatedLownerPrefix
  simp only [if_pos (Int.natCast_nonneg n)]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro i _
  ring

private theorem digit_linear (a c : ℚ) (p j n : ℕ) :
    poleDigit a c p j n = c * poleDigit a 1 p j n := by
  unfold poleDigit
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs <;> ring

private theorem coeff_factor (d : Bool) (j : ℕ) (c w : ℚ) :
    coeffFor d j c * w = c * (coeffFor d j 1 * w) := by
  unfold coeffFor
  ring

private theorem grouped_prefix (S : CauchyScheme) (P : CauchyRankParams) (k t : ℕ) (d : Bool)
    (hm : translatedLownerSharedMoves S P (P.geometryAt k).commonRank (P.geometryAt k).mode) :
    translatedLownerPhysicalPrefix S P k d t =
      ∑ s ∈ lownerActiveTerms S, translatedLownerPrefix s.1 (coeffFor d s.2 (S.netCoeff s.1 s.2))
        (powerFor d s.2) ((t + cosetMove S P k s.1 : ℕ) : ℤ) := by
  let W : ℚ → ℕ → ℕ → ℚ := fun a j m =>
    coeffFor d j 1 * translatedLownerPrefix a 1 (powerFor d j) ((t + m : ℕ) : ℤ)
  have h := group_coefficients S P k hm W
  have hPoint (a : (ℚ × ℕ × ℚ) × ℕ) :
      (if d then -(a.1.2.1 : ℚ) * a.1.2.2 else a.1.2.2) =
        coeffFor d a.1.2.1 a.1.2.2 := by cases d <;> simp [coeffFor]
  unfold translatedLownerPhysicalPrefix
  convert h using 1
  · dsimp only
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨a, i⟩ _
    let m := P.move (P.geometryAt k).commonRank (P.geometryAt k).mode i
    have hp := hPoint (a, i)
    dsimp only at hp ⊢
    rw [hp]
    change translatedLownerPrefix a.1 (coeffFor d a.2.1 a.2.2)
       (powerFor d a.2.1) ((t + m : ℕ) : ℤ) = _
    rw [prefix_linear a.1 _ (powerFor d a.2.1) (t + m), coeff_factor]
  · apply Finset.sum_congr rfl
    intro a _
    rw [prefix_linear, coeff_factor]

private theorem grouped_digit (S : CauchyScheme) (P : CauchyRankParams) (k t p j : ℕ) (d : Bool)
    (hm : translatedLownerSharedMoves S P (P.geometryAt k).commonRank (P.geometryAt k).mode) :
    translatedLownerPolarDigit S P k p j d (t : ℤ) =
      ∑ s ∈ lownerActiveTerms S,
        if s.2 = j then poleDigit s.1 (coeffFor d j (S.netCoeff s.1 s.2))
          p (powerFor d j) (t + cosetMove S P k s.1)
        else 0 := by
  unfold translatedLownerPolarDigit
  dsimp only
  simp only [Int.toNat_natCast]
  let W : ℚ → ℕ → ℕ → ℚ := fun s i m =>
    if i = j then coeffFor d j 1 * poleDigit s 1 p (powerFor d j) (t + m) else 0
  have h := group_coefficients S P k hm W
  convert h using 1
  · congr 1
    apply List.map_congr_left
    rintro ⟨⟨s,i,c⟩,m⟩ _
    let g := P.geometryAt k
    let n := t + P.move g.commonRank g.mode m
    simp only [bind_pure_comp, List.map_map, Function.comp_def, Int.cast_natCast]
    have hcast : ((Nat.cast <$> List.range n) : List ℤ) =
        (List.range n).map (fun k : ℕ => (k : ℤ)) := rfl
    rw [hcast, List.map_map]
    simp only [Function.comp_def, Int.cast_natCast]
    change (if i = j then poleDigit s (if d then -(j : ℚ) * c else c)
      p (powerFor d j) n else 0) = c * W s i (P.move g.commonRank g.mode m)
    dsimp only [W]
    by_cases he : i = j
    · simp only [if_pos he]
      have hc : (if d then -(j : ℚ) * c else c) = coeffFor d j c := by cases d <;> simp [coeffFor]
      rw [hc, digit_linear s (coeffFor d j c), coeff_factor]
    · simp only [if_neg he, mul_zero]
  · apply Finset.sum_congr rfl
    intro s _
    dsimp only [W]
    split_ifs with he
    · rw [digit_linear, coeff_factor]
    · simp

private theorem coeff_integral (hpv : PAdicVal v p) (d : Bool) (j : ℕ)
    (c : ℚ) (hc : ¬ p ∣ c.den) : 0 ≤ v (coeffFor d j c : K) := by
  unfold coeffFor
  rw [Rat.cast_mul, AddValuation.map_mul]
  apply add_nonneg _ (translatedLownerRat_integral hpv c hc)
  cases d
  · simp
  · simpa only [Bool.true_eq, ite_true, Rat.cast_neg, Rat.cast_natCast, AddValuation.map_neg]
      using hpv.nat_nonneg j

private theorem physical_pole_range (S : CauchyScheme) (P : CauchyRankParams) (k p t : ℕ)
    (hCover : P.Covers S)
    (hShare : translatedLownerSharedMoves S P (P.geometryAt k).commonRank (P.geometryAt k).mode)
    (hBulk : P.heightFactor S * (P.geometryAt k).commonRank < p ^ 2)
    (ht : t ≤ (P.geometryAt k).commonRank + 2 * (P.geometryAt k).suffix)
    (s : ℚ × ℕ) (hs : s ∈ lownerActiveTerms S) :
    ∀ i < t + cosetMove S P k s.1, poleNumerator s.1 i ≠ 0 ∧
      (poleNumerator s.1 i).natAbs < p ^ 2 := by
  obtain ⟨a, ha, he⟩ := active_fibre S s hs
  have hat := rank_zip_mem ha
  have hMove := cosetMove_eq S P k hShare ha
  have hkey : a.1.1 = s.1 := congrArg Prod.fst he
  have haPos : 0 < a.1.1 := (hCover.2.2.2 a.1 hat).1
  have hnum : 0 < a.1.1.num := Rat.num_pos.mpr haPos
  obtain ⟨_, height⟩ := rank_height_bounds P S hCover k
  have hh := (height a.1 a.2 hat).2
  intro i hi
  rw [← hkey, hMove] at hi
  rw [← hkey]
  have hz : 0 < poleNumerator a.1.1 i := by unfold poleNumerator; positivity
  refine ⟨ne_of_gt hz, ?_⟩
  have hAbs : (poleNumerator a.1.1 i).natAbs =
      a.1.1.den * i + a.1.1.num.natAbs := by
    unfold poleNumerator
    exact Int.natAbs_add_of_nonneg (by positivity : 0 ≤ (a.1.1.den : ℤ) * (i : ℤ)) hnum.le
  rw [hAbs, add_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_lt (hh.trans_lt hBulk)

private theorem physical_polar_split_of (hp : p.Prime) (hpv : PAdicVal v p)
    (S : CauchyScheme) (P : CauchyRankParams) (k H t : ℕ) (d : Bool)
    (hCover : P.Covers S)
    (hShare : translatedLownerSharedMoves S P (P.geometryAt k).commonRank (P.geometryAt k).mode)
    (hOrders : ∀ a ∈ lownerActiveTerms S, a.2 ≤ H)
    (hUnits : ∀ a ∈ lownerActiveTerms S,
      ¬ p ∣ a.1.den ∧ ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hLarge : P.heightFactor S * (P.geometryAt k).commonRank < p ^ 2)
    (ht : t ≤ (P.geometryAt k).commonRank + 2 * (P.geometryAt k).suffix) :
    ∃ E : K, 0 ≤ v E ∧
      (translatedLownerPhysicalPrefix S P k d t : K) =
        E + ∑ j ∈ range (H + 1),
          (translatedLownerPolarDigit S P k p j d (t : ℤ) : K) / (p : K) ^ powerFor d j ∧
      ∀ j ≤ H, 0 ≤ v (translatedLownerPolarDigit S P k p j d (t : ℤ) : K) := by
  let st := lownerActiveTerms S
  let n (s : ℚ × ℕ) := t + cosetMove S P k s.1
  let coeff (s : ℚ × ℕ) := coeffFor d s.2 (S.netCoeff s.1 s.2)
  let rest (s : ℚ × ℕ) := poleRest s.1 (coeff s) p (powerFor d s.2) (n s)
  let digit (s : ℚ × ℕ) := poleDigit s.1 (coeff s) p (powerFor d s.2) (n s)
  let E := ∑ s ∈ st, (rest s : K)
  have hTerm (s : ℚ × ℕ) (hs : s ∈ st) : 0 ≤ v (rest s : K) ∧ 0 ≤ v (digit s : K) :=
    pole_digits_integral hp hpv s.1 (coeff s) (powerFor d s.2) (n s)
      (coeff_integral hpv d s.2 _ (hUnits s hs).2) (hUnits s hs).1
      (physical_pole_range S P k p t hCover hShare hLarge ht s hs)
  have hDigits (j : ℕ) : (translatedLownerPolarDigit S P k p j d (t : ℤ) : K) =
      ∑ s ∈ st, if s.2 = j then (digit s : K) else 0 := by
    rw [grouped_digit S P k t p j d hShare, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with he <;> simp [digit, coeff, n, he]
  refine ⟨E, AddValuation.map_le_sum v (fun s hs => (hTerm s hs).1), ?_, ?_⟩
  · rw [grouped_prefix S P k t d hShare, Rat.cast_sum]
    have hExp :
        (∑ s ∈ st, (translatedLownerPrefix s.1 (coeff s) (powerFor d s.2)
          ((n s : ℕ) : ℤ) : K)) =
          E + ∑ s ∈ st, (digit s : K) / (p : K) ^ powerFor d s.2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [pole_split hp, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
    rw [hExp]
    congr 1
    simp_rw [hDigits, div_eq_mul_inv, sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← div_eq_mul_inv]
    rw [show (∑ j ∈ range (H + 1),
        (if s.2 = j then (digit s : K) else 0) * ((p : K) ^ powerFor d j)⁻¹) =
        ∑ j ∈ range (H + 1),
          if s.2 = j then (digit s : K) * ((p : K) ^ powerFor d j)⁻¹ else 0 by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hOrders s hs))),
      div_eq_mul_inv]
  · intro j _
    rw [hDigits]
    apply AddValuation.map_le_sum v
    intro s hs
    split_ifs
    · exact (hTerm s hs).2
    · simp

private theorem physical_polar_split (hp : p.Prime) (hpv : PAdicVal v p)
    (S : CauchyScheme) (P : CauchyRankParams) (k H t : ℕ) (d : Bool)
    (hCover : P.Covers S) (hHigh : translatedLownerHigherGuard S P k p H)
    (ht : t ≤ (P.geometryAt k).commonRank + 2 * (P.geometryAt k).suffix) :
    ∃ E : K, 0 ≤ v E ∧
      (translatedLownerPhysicalPrefix S P k d t : K) =
        E + ∑ j ∈ range (H + 1),
          (translatedLownerPolarDigit S P k p j d (t : ℤ) : K) / (p : K) ^ powerFor d j ∧
      ∀ j ≤ H, 0 ≤ v (translatedLownerPolarDigit S P k p j d (t : ℤ) : K) := by
  obtain ⟨_, _, _, _, _, hShare, _, hOrders, hUnits, hLarge⟩ := hHigh
  exact physical_polar_split_of hp hpv S P k H t d hCover hShare
    (fun a ha => (hOrders a ha).1) (fun a ha => ⟨(hUnits a ha).1, (hUnits a ha).2.1⟩)
    hLarge ht

private theorem le_foldl_max_seed (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left _ _).trans (ih (max a x))

private theorem le_foldl_max_mem (xs : List ℕ) (a : ℕ) {b : ℕ} (hb : b ∈ xs) :
    b ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact (List.not_mem_nil hb).elim
  | cons x xs ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact (le_max_right _ _).trans (le_foldl_max_seed xs (max a _))
    · exact ih (max a x) h

private theorem powerDebits (hp : p.Prime) (hpv : PAdicVal v p) (d : Bool) (H debit : ℕ)
    (a : ℕ → K) (ha : ∀ j ≤ H, 0 ≤ v (a j))
    (hb : ∀ j ≤ H, a j ≠ 0 → powerFor d j ≤ debit) :
    ((-(debit : ℤ) : ℤ) : WithTop ℤ) ≤
      v (∑ j ∈ range (H + 1), a j / (p : K) ^ powerFor d j) := by
  have hpi : Irreducible p := hp
  have hp1 : v (p : K) = 1 := by rw [hpv.nat _ hp.pos, hpi.multiplicity_self]; rfl
  apply AddValuation.map_le_sum v
  intro j hj
  have hJ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases hz : a j = 0
  · simp [hz]
  apply (translatedLowner_negDebit_anti (hb j hJ hz)).trans
  rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hp1]
  have he : -(powerFor d j • (1 : WithTop ℤ)) =
      ((-(powerFor d j : ℤ) : ℤ) : WithTop ℤ) := by simp
  rw [he]
  exact le_add_of_nonneg_left (ha j hJ)

private theorem fullNode_bounds (S : CauchyScheme) (P : CauchyRankParams)
    (k : ℕ) (x : K) {t : ℤ}
    (ht : t ∈ ((RankCauchyScheme.ofTranslated S P).frame k x).nodes) :
    0 ≤ t ∧ t.toNat ≤ (P.geometryAt k).commonRank + 2 * (P.geometryAt k).suffix := by
  let g := P.geometryAt k
  have h := lownerLambda_node_bounds (RatData.ofTerms (P.termsAt S g.commonRank g.mode))
    (x - (P.e0At S g.commonRank g.mode : K)) g.commonRank g.suffix g.deleted ht
  change 0 ≤ t ∧ t.toNat ≤ g.commonRank + 2 * g.suffix
  exact ⟨h.1, by omega⟩

/-! Private arithmetic conversions approved at C-SP85. They do not enter any public guard. -/
private def armNativePolarSource (D : TranslatedArmDesign) : CauchyScheme :=
  ⟨D.collectedTerms, []⟩

private def armNativePolarParams (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    CauchyRankParams :=
  { stride := n, depth := 0,
    modes := [{ suffixRatio := armModeRankSuffix M
                extraSuffix := 0
                armMoves := D.collectedTerms.map fun t => armModeRankMove M t.1 }] }

private theorem native_geometry (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    (armNativePolarParams D M n).geometryAt 0 =
      ⟨n, armModeSuffixAt M n, [], 0⟩ := by
  simp [armNativePolarParams, CauchyRankParams.geometryAt, CauchyRankParams.mode,
    armModeSuffixAt, Nat.pow_pos]

private theorem native_params_cover (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes) (n : ℕ) (hn : 0 < n) :
    (armNativePolarParams D M n).Covers (armNativePolarSource D) := by
  have hm := hD.2.2.2.2.2 M hM
  refine ⟨hn, by simp [armNativePolarParams], ?_, ?_⟩
  · intro R hR
    simp only [armNativePolarParams, List.mem_singleton] at hR
    subst R
    refine ⟨(armModeRankSuffix_pos M hm).le, by simp [armNativePolarSource], ?_⟩
    intro q hq
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
    exact armModeRankMove_nonneg M hm t.1
  · intro t ht
    have hh := hD.2.2.2.1 t ht
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩

private theorem native_move (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    {t : ℚ × ℕ × ℚ} {j : ℕ} (ht : (t, j) ∈ D.collectedTerms.zipIdx) :
    (armNativePolarParams D M n).move n 0 j = armModeMoveAt M n t.1 := by
  have hj : D.collectedTerms[j]? = some t := List.mem_zipIdx_iff_getElem?.mp ht
  simp only [CauchyRankParams.move, armNativePolarParams, CauchyRankParams.mode,
    List.getElem?_cons_zero, Option.getD_some, List.getElem?_map, hj,
    Option.map_some, armModeMoveAt]

private theorem native_shared (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    translatedLownerSharedMoves (armNativePolarSource D) (armNativePolarParams D M n) n 0 := by
  rintro ⟨a, i⟩ ha ⟨b, j⟩ hb he
  change (a, i) ∈ D.collectedTerms.zipIdx at ha
  change (b, j) ∈ D.collectedTerms.zipIdx at hb
  dsimp only at he
  rw [native_move D M n ha, native_move D M n hb, he]

private theorem native_active_source (D : TranslatedArmDesign) {a : ℚ × ℕ}
    (ha : a ∈ lownerActiveTerms (armNativePolarSource D)) :
    ∃ t ∈ D.collectedTerms, (t.1, t.2.1) = a := by
  have hkey := (Finset.mem_filter.mp ha).1
  exact List.mem_map.mp (List.mem_toFinset.mp hkey)

private theorem native_order_bound (D : TranslatedArmDesign) {a : ℚ × ℕ}
    (ha : a ∈ lownerActiveTerms (armNativePolarSource D)) : a.2 ≤ armHigherOrder D := by
  obtain ⟨t, ht, he⟩ := native_active_source D ha
  rw [← he]
  simpa only [List.foldl_map, armHigherOrder] using
    (le_foldl_max_mem (D.collectedTerms.map fun t => t.2.1) 0
      (List.mem_map_of_mem (f := fun t => t.2.1) ht))

private theorem native_active_units (D : TranslatedArmDesign) (p : ℕ)
    (hLarge : lownerLambdaArithmeticHeight (armNativePolarSource D) < p)
    {a : ℚ × ℕ} (ha : a ∈ lownerActiveTerms (armNativePolarSource D)) :
    ¬ p ∣ a.1.den ∧ ¬ p ∣ ((armNativePolarSource D).netCoeff a.1 a.2).den := by
  have hh : max a.1.den
      (max a.1.num.natAbs ((armNativePolarSource D).netCoeff a.1 a.2).den) ≤
      lownerLambdaArithmeticHeight (armNativePolarSource D) :=
    (Finset.le_sup (f := fun a => max a.1.den
      (max a.1.num.natAbs ((armNativePolarSource D).netCoeff a.1 a.2).den)) ha).trans
        (le_max_right _ _)
  have hnot {b : ℕ} (hb : 0 < b) (hle : b ≤ lownerLambdaArithmeticHeight (armNativePolarSource D)) :
      ¬ p ∣ b := fun hd => (not_le_of_gt (hle.trans_lt hLarge)) (Nat.le_of_dvd hb hd)
  exact ⟨hnot a.1.den_pos ((le_max_left _ _).trans hh),
    hnot ((armNativePolarSource D).netCoeff a.1 a.2).den_pos
      (le_trans (le_max_right _ _) ((le_max_right _ _).trans hh))⟩

private theorem native_terms (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    (armNativePolarParams D M n).termsAt (armNativePolarSource D) n 0 = armModeTermsAt D M n := by
  unfold CauchyRankParams.termsAt armModeTermsAt
  change D.collectedTerms.zipIdx.map _ = D.collectedTerms.map _
  calc
    _ = D.collectedTerms.zipIdx.map
        (fun (t, _) => (t.1 + (armModeMoveAt M n t.1 : ℚ), t.2)) := by
      apply List.map_congr_left
      rintro ⟨t, j⟩ ht
      dsimp only
      rw [native_move D M n ht]
    _ = _ := by
      change D.collectedTerms.zipIdx.map
        ((fun t : ℚ × ℕ × ℚ => (t.1 + (armModeMoveAt M n t.1 : ℚ), t.2)) ∘ Prod.fst) = _
      rw [← List.map_map, List.zipIdx_map_fst]

private theorem native_offset (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    (armNativePolarParams D M n).e0At (armNativePolarSource D) n 0 = armModeOffsetAt D M n := by
  unfold CauchyRankParams.e0At armModeOffsetAt
  change (D.collectedTerms.zipIdx.map _).sum = (D.collectedTerms.map _).sum
  congr 1
  calc
    _ = D.collectedTerms.zipIdx.map (fun (t, _) =>
        (t.2.1 : ℚ) * t.2.2 * ((List.range (armModeMoveAt M n t.1)).map fun j =>
          ((t.1 + (j : ℚ)) ^ (t.2.1 + 1))⁻¹).sum) := by
      apply List.map_congr_left
      rintro ⟨t, j⟩ ht
      dsimp only
      rw [native_move D M n ht]
      apply congrArg (fun q : ℚ => (t.2.1 : ℚ) * t.2.2 * q)
      change (∑ v ∈ Finset.range (armModeMoveAt M n t.1),
          ((t.1 + (v : ℚ)) ^ (t.2.1 + 1))⁻¹) =
        (((List.range (armModeMoveAt M n t.1)).flatMap fun v : ℕ => [(v : ℚ)]).map
          fun v : ℚ => ((t.1 + v) ^ (t.2.1 + 1))⁻¹).sum
      rw [← List.map_eq_flatMap, List.map_map]
      simpa only [List.toFinset_range, Function.comp_def] using
        (List.sum_toFinset (fun v : ℕ => ((t.1 + (v : ℚ)) ^ (t.2.1 + 1))⁻¹)
          List.nodup_range)
    _ = _ := by
      change D.collectedTerms.zipIdx.map
        ((fun t : ℚ × ℕ × ℚ => (t.2.1 : ℚ) * t.2.2 *
          ((List.range (armModeMoveAt M n t.1)).map fun j =>
            ((t.1 + (j : ℚ)) ^ (t.2.1 + 1))⁻¹).sum) ∘ Prod.fst) = _
      rw [← List.map_map, List.zipIdx_map_fst]

private theorem native_frame_zero (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (x : K) :
    (RankCauchyScheme.ofTranslated (armNativePolarSource D) (armNativePolarParams D M n)).frame 0 x =
      armNativeFrame D M n [] x := by
  simp only [RankCauchyScheme.frame, RankCauchyScheme.ofTranslated, native_geometry,
    native_terms, native_offset, armNativeFrame]

private theorem native_node_bounds (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (x : K) {t : ℤ}
    (ht : t ∈ (armNativeFrame D M n deleted x).nodes) :
    0 ≤ t ∧ t.toNat ≤ n + 2 * armModeSuffixAt M n := by
  have h := lownerLambda_node_bounds (RatData.ofTerms (armModeTermsAt D M n))
    (x - (armModeOffsetAt D M n : K)) n (armModeSuffixAt M n) deleted ht
  exact ⟨h.1, by omega⟩

/- Private native core. C-SP85 requires A1 guards on the final public wrapper;
the converted rank guard and native BulkRange are discharged internally there. -/
set_option maxHeartbeats 700000 in
private theorem native_polarCost_of (hp : p.Prime) (hpv : PAdicVal v p)
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n H : ℕ) (hn : 0 < n) (x : K) (hx : 0 ≤ v x) (deleted : List ℕ)
    (hShare : translatedLownerSharedMoves (armNativePolarSource D)
      (armNativePolarParams D M n) n 0)
    (hOrders : ∀ a ∈ lownerActiveTerms (armNativePolarSource D), a.2 ≤ H)
    (hUnits : ∀ a ∈ lownerActiveTerms (armNativePolarSource D),
      ¬ p ∣ a.1.den ∧ ¬ p ∣ ((armNativePolarSource D).netCoeff a.1 a.2).den)
    (hLarge : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) * n < p ^ 2)
    {q : ℕ} (i j : Fin q ↪ Fin (armNativeFrame D M n deleted x).n)
    (hBulk : (lownerSubframe (armNativeFrame D M n deleted x) i j).BulkRange p)
    (r c : Fin q) :
    let F := lownerSubframe (armNativeFrame D M n deleted x) i j
    ((-(translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p H (F.xs r) (F.ys c) : ℤ) : ℤ) : WithTop ℤ) ≤ v (F.lowner r c) := by
  let S := armNativePolarSource D
  let P := armNativePolarParams D M n

  dsimp only
  let R := RankCauchyScheme.ofTranslated S P
  let F := lownerSubframe (armNativeFrame D M n deleted x) i j
  have hCover := native_params_cover D hD M hM n hn
  have hShare' : translatedLownerSharedMoves S P (P.geometryAt 0).commonRank
      (P.geometryAt 0).mode := by simpa only [P, S, native_geometry] using hShare
  have hLarge' : P.heightFactor S * (P.geometryAt 0).commonRank < p ^ 2 := by
    simpa only [P, S, native_geometry] using hLarge
  have hfn (z : ℤ) : (armNativeFrame D M n deleted x).f z = (R.frame 0 x).f z := by
    change (armNativeFrame D M n deleted x).f z =
      ((RankCauchyScheme.ofTranslated (armNativePolarSource D) (armNativePolarParams D M n)).frame 0 x).f z
    rw [native_frame_zero]
    rfl
  have hdn (z : ℤ) : (armNativeFrame D M n deleted x).d z = (R.frame 0 x).d z := by
    change (armNativeFrame D M n deleted x).d z =
      ((RankCauchyScheme.ofTranslated (armNativePolarSource D) (armNativePolarParams D M n)).frame 0 x).d z
    rw [native_frame_zero]
    rfl
  let t := F.xs r
  let u := F.ys c
  have ht : t ∈ (armNativeFrame D M n deleted x).nodes := (armNativeFrame D M n deleted x).xs_mem_nodes (i r)
  have hu : u ∈ (armNativeFrame D M n deleted x).nodes := (armNativeFrame D M n deleted x).ys_mem_nodes (j c)
  obtain ⟨ht0, htB⟩ := native_node_bounds D M n deleted x ht
  obtain ⟨hu0, huB⟩ := native_node_bounds D M n deleted x hu
  have htB' : t.toNat ≤ (P.geometryAt 0).commonRank + 2 * (P.geometryAt 0).suffix := by
    simpa only [P, native_geometry] using htB
  have huB' : u.toNat ≤ (P.geometryAt 0).commonRank + 2 * (P.geometryAt 0).suffix := by
    simpa only [P, native_geometry] using huB
  have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
  have hun : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu0
  change ((-(translatedLownerPolarCost S P 0 p H t u : ℤ) : ℤ) : WithTop ℤ) ≤ v (F.lowner r c)
  by_cases he : t = u
  · rw [CauchyFrame.lowner_apply_diag F r c he, translatedLownerPolarCost, if_pos he]
    let d := ((List.range (H + 1)).map fun j =>
      if translatedLownerPolarDigit S P 0 p j true t ≠ 0 then j + 1 else 0).foldl max 0
    change ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ v ((armNativeFrame D M n deleted x).d t)
    rw [hdn t]
    obtain ⟨E, hE, hEq, hDigits⟩ := physical_polar_split_of hp hpv S P 0 H t.toNat true hCover hShare' hOrders hUnits hLarge' htB'
    simp only [htn] at hEq hDigits
    rw [← htn, translatedLownerPhysical_d, hEq]
    have hb := powerDebits hp hpv true H d
      (fun q => (translatedLownerPolarDigit S P 0 p q true t : K)) hDigits (by
        intro q hq hz
        have hq' : translatedLownerPolarDigit S P 0 p q true t ≠ 0 := by
          intro h
          exact hz (by rw [h, Rat.cast_zero])
        have hh := le_foldl_max_mem
          ((List.range (H + 1)).map (fun j => if translatedLownerPolarDigit S P 0 p j true t ≠ 0 then j+1 else 0))
          0 (List.mem_map_of_mem (f := fun j => if translatedLownerPolarDigit S P 0 p j true t ≠ 0 then j+1 else 0)
            (List.mem_range.mpr (Nat.lt_succ_of_le hq)))
        simpa [powerFor, hq', d] using hh)
    have hnon : ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ 0 := by norm_cast; omega
    exact (le_min (hnon.trans hx)
      ((le_min (hnon.trans hE) hb).trans (v.map_add _ _))).trans (v.map_add _ _)
  · rw [CauchyFrame.lowner_apply_ne F r c he, translatedLownerPolarCost, if_neg he]
    let d := ((List.range (H + 1)).map fun j =>
      if translatedLownerPolarDigit S P 0 p j false t ≠
        translatedLownerPolarDigit S P 0 p j false u then j else 0).foldl max 0
    let b : ℕ := if t % p = u % p then 1 else 0
    change ((-((d + b : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      v ((((u - t : ℤ) : K))⁻¹ *
        ((armNativeFrame D M n deleted x).f u - (armNativeFrame D M n deleted x).f t))
    rw [hfn u, hfn t]
    have hs := hBulk _ (F.ys_mem_nodes c) _ (F.xs_mem_nodes r)
    have hval := translatedLownerInt_sub_val hp hpv he hs
    change v ((u - t : ℤ) : K) = (b : WithTop ℤ) at hval
    rw [translatedLowner_negDebit_add, add_comm, AddValuation.map_mul, AddValuation.map_inv, hval]
    refine add_le_add (le_refl _) ?_
    obtain ⟨E₁, hE₁, hEq₁, hDigits₁⟩ := physical_polar_split_of hp hpv S P 0 H t.toNat false hCover hShare' hOrders hUnits hLarge' htB'
    obtain ⟨E₂, hE₂, hEq₂, hDigits₂⟩ := physical_polar_split_of hp hpv S P 0 H u.toNat false hCover hShare' hOrders hUnits hLarge' huB'
    simp only [htn, hun] at hEq₁ hEq₂ hDigits₁ hDigits₂
    rw [← htn, ← hun, translatedLownerPhysical_f_sub, Rat.cast_sub, hEq₂, hEq₁]
    let val (q : ℕ) : K := (translatedLownerPolarDigit S P 0 p q false u : K) -
      (translatedLownerPolarDigit S P 0 p q false t : K)
    have hsum :
        (E₂ + ∑ q ∈ range (H + 1), (translatedLownerPolarDigit S P 0 p q false u : K) /
          (p : K) ^ powerFor false q) -
        (E₁ + ∑ q ∈ range (H + 1), (translatedLownerPolarDigit S P 0 p q false t : K) /
          (p : K) ^ powerFor false q) =
        (E₂ - E₁) + ∑ q ∈ range (H + 1), val q / (p : K) ^ powerFor false q := by
      simp only [val, sub_div, Finset.sum_sub_distrib]
      ring
    rw [hsum]
    have hb := powerDebits hp hpv false H d val
      (fun q hq => v.map_le_sub (hDigits₂ q hq) (hDigits₁ q hq)) (by
        intro q hq hz
        have hne : translatedLownerPolarDigit S P 0 p q false t ≠
            translatedLownerPolarDigit S P 0 p q false u := by
          intro heq
          exact hz (by simp [val, heq])
        have hh := le_foldl_max_mem
          ((List.range (H + 1)).map (fun j =>
            if translatedLownerPolarDigit S P 0 p j false t ≠
              translatedLownerPolarDigit S P 0 p j false u then j else 0))
          0 (List.mem_map_of_mem (f := fun j =>
            if translatedLownerPolarDigit S P 0 p j false t ≠
              translatedLownerPolarDigit S P 0 p j false u then j else 0)
            (List.mem_range.mpr (Nat.lt_succ_of_le hq)))
        simpa [powerFor, hne, d] using hh)
    have hnon : ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ 0 := by norm_cast; omega
    exact (le_min (hnon.trans (v.map_le_sub hE₂ hE₁)) hb).trans (v.map_add _ _)


set_option maxHeartbeats 700000 in
private theorem native_polarCost_sound (hp : p.Prime) (hpv : PAdicVal v p)
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n H : ℕ) (hn : 0 < n) (x : K) (hx : 0 ≤ v x) (deleted : List ℕ)
    (hHigh : translatedLownerHigherGuard (armNativePolarSource D)
      (armNativePolarParams D M n) 0 p H)
    {q : ℕ} (i j : Fin q ↪ Fin (armNativeFrame D M n deleted x).n)
    (hBulk : (lownerSubframe (armNativeFrame D M n deleted x) i j).BulkRange p)
    (r c : Fin q) :
    let F := lownerSubframe (armNativeFrame D M n deleted x) i j
    ((-(translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p H (F.xs r) (F.ys c) : ℤ) : ℤ) : WithTop ℤ) ≤ v (F.lowner r c) := by
  obtain ⟨_, _, _, _, _, hShare, _, hOrders, hUnits, hLarge⟩ := hHigh
  have hShare' : translatedLownerSharedMoves (armNativePolarSource D)
      (armNativePolarParams D M n) n 0 := by
    simpa only [native_geometry] using hShare
  have hLarge' : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) * n < p ^ 2 := by
    simpa only [native_geometry] using hLarge
  exact native_polarCost_of hp hpv D hD M hM n H hn x hx deleted hShare'
    (fun a ha => (hOrders a ha).1) (fun a ha => ⟨(hUnits a ha).1, (hUnits a ha).2.1⟩)
    hLarge' i j hBulk r c

#print axioms native_polarCost_of
#print axioms native_polarCost_sound


set_option maxHeartbeats 700000 in
theorem translatedLownerPolarCost_sound (hp : p.Prime) (hpv : PAdicVal v p)
    (S : CauchyScheme) (P : CauchyRankParams) (k H : ℕ) (x : K) (hx : 0 ≤ v x)
    (hCover : P.Covers S) (hHigh : translatedLownerHigherGuard S P k p H)
    {n : ℕ} (i j : Fin n ↪ Fin ((RankCauchyScheme.ofTranslated S P).frame k x).n)
    (hBulk : (lownerSubframe ((RankCauchyScheme.ofTranslated S P).frame k x) i j).BulkRange p)
    (r c : Fin n) :
    let F := lownerSubframe ((RankCauchyScheme.ofTranslated S P).frame k x) i j
    ((-(translatedLownerPolarCost S P k p H (F.xs r) (F.ys c) : ℤ) : ℤ) : WithTop ℤ) ≤
      v (F.lowner r c) := by
  dsimp only
  let D := RankCauchyScheme.ofTranslated S P
  let F := lownerSubframe (D.frame k x) i j
  let t := F.xs r
  let u := F.ys c
  have ht : t ∈ (D.frame k x).nodes := (D.frame k x).xs_mem_nodes (i r)
  have hu : u ∈ (D.frame k x).nodes := (D.frame k x).ys_mem_nodes (j c)
  obtain ⟨ht0, htB⟩ := fullNode_bounds S P k x ht
  obtain ⟨hu0, huB⟩ := fullNode_bounds S P k x hu
  have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
  have hun : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu0
  change ((-(translatedLownerPolarCost S P k p H t u : ℤ) : ℤ) : WithTop ℤ) ≤ v (F.lowner r c)
  by_cases he : t = u
  · rw [CauchyFrame.lowner_apply_diag F r c he, translatedLownerPolarCost, if_pos he]
    let d := ((List.range (H + 1)).map fun j =>
      if translatedLownerPolarDigit S P k p j true t ≠ 0 then j + 1 else 0).foldl max 0
    change ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ v ((D.frame k x).d t)
    obtain ⟨E, hE, hEq, hDigits⟩ := physical_polar_split hp hpv S P k H t.toNat true hCover hHigh htB
    simp only [htn] at hEq hDigits
    rw [← htn, translatedLownerPhysical_d, hEq]
    have hb := powerDebits hp hpv true H d
      (fun q => (translatedLownerPolarDigit S P k p q true t : K)) hDigits (by
        intro q hq hz
        have hq' : translatedLownerPolarDigit S P k p q true t ≠ 0 := by
          intro h
          exact hz (by rw [h, Rat.cast_zero])
        have hh := le_foldl_max_mem
          ((List.range (H + 1)).map (fun j => if translatedLownerPolarDigit S P k p j true t ≠ 0 then j+1 else 0))
          0 (List.mem_map_of_mem (f := fun j => if translatedLownerPolarDigit S P k p j true t ≠ 0 then j+1 else 0)
            (List.mem_range.mpr (Nat.lt_succ_of_le hq)))
        simpa [powerFor, hq', d] using hh)
    have hnon : ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ 0 := by norm_cast; omega
    exact (le_min (hnon.trans hx)
      ((le_min (hnon.trans hE) hb).trans (v.map_add _ _))).trans (v.map_add _ _)
  · rw [CauchyFrame.lowner_apply_ne F r c he, translatedLownerPolarCost, if_neg he]
    let d := ((List.range (H + 1)).map fun j =>
      if translatedLownerPolarDigit S P k p j false t ≠
        translatedLownerPolarDigit S P k p j false u then j else 0).foldl max 0
    let b : ℕ := if t % p = u % p then 1 else 0
    change ((-((d + b : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      v ((((u - t : ℤ) : K))⁻¹ * ((D.frame k x).f u - (D.frame k x).f t))
    have hs := hBulk _ (F.ys_mem_nodes c) _ (F.xs_mem_nodes r)
    have hval := translatedLownerInt_sub_val hp hpv he hs
    change v ((u - t : ℤ) : K) = (b : WithTop ℤ) at hval
    rw [translatedLowner_negDebit_add, add_comm, AddValuation.map_mul, AddValuation.map_inv, hval]
    refine add_le_add (le_refl _) ?_
    obtain ⟨E₁, hE₁, hEq₁, hDigits₁⟩ := physical_polar_split hp hpv S P k H t.toNat false hCover hHigh htB
    obtain ⟨E₂, hE₂, hEq₂, hDigits₂⟩ := physical_polar_split hp hpv S P k H u.toNat false hCover hHigh huB
    simp only [htn, hun] at hEq₁ hEq₂ hDigits₁ hDigits₂
    rw [← htn, ← hun, translatedLownerPhysical_f_sub, Rat.cast_sub, hEq₂, hEq₁]
    let val (q : ℕ) : K := (translatedLownerPolarDigit S P k p q false u : K) -
      (translatedLownerPolarDigit S P k p q false t : K)
    have hsum :
        (E₂ + ∑ q ∈ range (H + 1), (translatedLownerPolarDigit S P k p q false u : K) /
          (p : K) ^ powerFor false q) -
        (E₁ + ∑ q ∈ range (H + 1), (translatedLownerPolarDigit S P k p q false t : K) /
          (p : K) ^ powerFor false q) =
        (E₂ - E₁) + ∑ q ∈ range (H + 1), val q / (p : K) ^ powerFor false q := by
      simp only [val, sub_div, Finset.sum_sub_distrib]
      ring
    rw [hsum]
    have hb := powerDebits hp hpv false H d val
      (fun q hq => v.map_le_sub (hDigits₂ q hq) (hDigits₁ q hq)) (by
        intro q hq hz
        have hne : translatedLownerPolarDigit S P k p q false t ≠
            translatedLownerPolarDigit S P k p q false u := by
          intro heq
          exact hz (by simp [val, heq])
        have hh := le_foldl_max_mem
          ((List.range (H + 1)).map (fun j =>
            if translatedLownerPolarDigit S P k p j false t ≠
              translatedLownerPolarDigit S P k p j false u then j else 0))
          0 (List.mem_map_of_mem (f := fun j =>
            if translatedLownerPolarDigit S P k p j false t ≠
              translatedLownerPolarDigit S P k p j false u then j else 0)
            (List.mem_range.mpr (Nat.lt_succ_of_le hq)))
        simpa [powerFor, hne, d] using hh)
    have hnon : ((-(d : ℤ) : ℤ) : WithTop ℤ) ≤ 0 := by norm_cast; omega
    exact (le_min (hnon.trans (v.map_le_sub hE₂ hE₁)) hb).trans (v.map_add _ _)

end

end CatalanCore.Uniform.Content.Generic.UR
