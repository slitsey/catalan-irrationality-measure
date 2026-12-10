module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaLeading
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

/-- The rational first digit directly from the actual shifted prefix,
available even at representatives omitted from the folded windows. -/
def armNativeValueDigit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (p n d : ℕ) (t : ℤ) : ℚ :=
  ∑ i ∈ range t.toNat, (D.collectedTerms.map fun a =>
    lownerLambdaLeadingTerm p (i + armModeMoveAt M n a.1) d a.2.1 a.1 a.2.2).sum

/-- The leading derivative prefix of the actual translated terms. An integral
recentered constant disappears after multiplication by a positive power of p. -/
def armNativeDerivativeDigit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (p n e : ℕ) (t : ℤ) : ℚ :=
  ∑ i ∈ range t.toNat, (D.collectedTerms.map fun a =>
    lownerLambdaLeadingTerm p (i + armModeMoveAt M n a.1) e (a.2.1 + 1) a.1
      (-((a.2.1 : ℚ) * a.2.2))).sum

section

variable {K : Type*} [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)}

private theorem armDigit_list_difference {ι : Type*} (xs : List ι) (a b : ι → K)
    {w : WithTop ℤ} (h : ∀ x ∈ xs, w ≤ v (a x - b x)) :
    w ≤ v ((xs.map a).sum - (xs.map b).sum) := by
  induction xs with
  | nil => simp [AddValuation.map_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show a x + (xs.map a).sum - (b x + (xs.map b).sum) =
      (a x - b x) + ((xs.map a).sum - (xs.map b).sum) by ring]
    exact (le_min (h x List.mem_cons_self)
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))).trans (v.map_add _ _)

/-- Normalize the ordinary value at a physical node and compare its first
valuation digit to the rational finite prefix. -/
theorem armNative_value_digit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {p n d : ℕ} (hp : p.Prime) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (hd : 0 < d) (X : K) (deleted : List ℕ) (t : ℤ)
    (ht : t.toNat ≤ n + 2 * armModeSuffixAt M n)
    (hCoeff : ∀ a ∈ D.collectedTerms, ¬ p ∣ a.2.2.den)
    (hDen : ∀ a ∈ D.collectedTerms, ¬ p ∣ a.1.den)
    (hHeight : ∀ a ∈ D.collectedTerms, ∀ i < n + 2 * armModeSuffixAt M n,
      ((a.1.den : ℤ) * ((i + armModeMoveAt M n a.1 : ℕ) : ℤ) + a.1.num).natAbs < p ^ 2)
    (hOrder : ∀ a ∈ D.collectedTerms, ∀ i < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (i + armModeMoveAt M n a.1) a.1 → a.2.1 ≤ d) :
    (1 : WithTop ℤ) ≤ v ((p : K) ^ d * (armNativeFrame D M n deleted X).f t -
      (armNativeValueDigit D M p n d t : K)) := by
  let data : RatData K := RatData.ofTerms (armModeTermsAt D M n)
  change (1 : WithTop ℤ) ≤ v ((p : K) ^ d * (∑ i ∈ range t.toNat, data.r (i : K)) -
    (armNativeValueDigit D M p n d t : K))
  rw [armNativeValueDigit, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply AddValuation.map_le_sum
  intro i hi
  have hi' := (Finset.mem_range.mp hi).trans_le ht
  simp only [data, RatData.r, RatData.ofTerms, armModeTermsAt, List.map_map,
    Polynomial.eval_zero, add_zero, Rat.cast_list_sum]
  rw [← List.sum_map_mul_left]
  try simp only [List.map_map]
  apply armDigit_list_difference
  intro a ha
  have hc := lownerRatIntegral hpv a.2.2 (hCoeff a ha)
  simpa [Function.comp_apply, Nat.cast_add, Rat.cast_add, Rat.cast_natCast,
    add_assoc, add_left_comm, add_comm] using
      (lownerLambda_arm_first_digit hp hpv hP hd a.1 a.2.2 hc
        (hDen a ha) (hHeight a ha i hi') (hOrder a ha i hi'))

/-- Normalize the actual diagonal. The derivative prefix supplies its first
digit once the (unscaled) Gauss probe and rational centre are integral. -/
theorem armNative_diagonal_digit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {p n e : ℕ} (hp : p.Prime) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (he : 0 < e) (X : K) (deleted : List ℕ) (t : ℤ)
    (ht : t.toNat ≤ n + 2 * armModeSuffixAt M n)
    (hCentre : 0 ≤ v (X - (armModeOffsetAt D M n : K)))
    (hCoeff : ∀ a ∈ D.collectedTerms, ¬ p ∣ a.2.2.den)
    (hDen : ∀ a ∈ D.collectedTerms, ¬ p ∣ a.1.den)
    (hHeight : ∀ a ∈ D.collectedTerms, ∀ i < n + 2 * armModeSuffixAt M n,
      ((a.1.den : ℤ) * ((i + armModeMoveAt M n a.1 : ℕ) : ℤ) + a.1.num).natAbs < p ^ 2)
    (hOrder : ∀ a ∈ D.collectedTerms, ∀ i < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (i + armModeMoveAt M n a.1) a.1 → a.2.1 + 1 ≤ e) :
    (1 : WithTop ℤ) ≤ v ((p : K) ^ e * (armNativeFrame D M n deleted X).d t -
      (armNativeDerivativeDigit D M p n e t : K)) := by
  let data : RatData K := RatData.ofTerms (armModeTermsAt D M n)
  have hf : (armNativeFrame D M n deleted X).d t =
      X - (armModeOffsetAt D M n : K) + ∑ i ∈ range t.toNat, data.dr (i : K) := by
    simp only [armNativeFrame, frameOfCell, CauchyFrame.ofRat, RatData.diag,
      RatData.dsum, mul_one, sub_zero]
    rfl
  rw [hf, mul_add, add_sub_assoc]
  have hC : (1 : WithTop ℤ) ≤ v ((p : K) ^ e * (X - (armModeOffsetAt D M n : K))) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one]
    exact (show (1 : WithTop ℤ) ≤ (e : WithTop ℤ) by exact_mod_cast he).trans
      (le_add_of_nonneg_right hCentre)
  refine (le_min hC ?_).trans (v.map_add _ _)
  rw [armNativeDerivativeDigit, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply AddValuation.map_le_sum
  intro i hi
  have hi' := (Finset.mem_range.mp hi).trans_le ht
  simp only [data, RatData.dr, RatData.ofTerms, armModeTermsAt, List.map_map,
    Polynomial.derivative_zero, Polynomial.eval_zero, add_zero, Rat.cast_list_sum]
  rw [← List.sum_map_mul_left]
  try simp only [List.map_map]
  apply armDigit_list_difference
  intro a ha
  let c : ℚ := -((a.2.1 : ℚ) * a.2.2)
  have hc : 0 ≤ v (c : K) := by
    dsimp [c]
    rw [Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, AddValuation.map_neg, AddValuation.map_mul]
    exact add_nonneg (hpv.nat_nonneg a.2.1) (lownerRatIntegral hpv a.2.2 (hCoeff a ha))
  simpa [Function.comp_apply, c, Nat.cast_add, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_neg, Rat.cast_mul, neg_mul, mul_assoc, add_assoc, add_left_comm, add_comm] using
      (lownerLambda_arm_first_digit hp hpv hP he a.1 c hc
        (hDen a ha) (hHeight a ha i hi') (hOrder a ha i hi'))

omit [CharZero K] in
private theorem armPrime_le_int {p : ℕ} (hpv : PAdicVal v p) (hP : v (p : K) = 1) (z : ℤ)
    (hz : (p : ℤ) ∣ z) : (1 : WithTop ℤ) ≤ v (z : K) := by
  obtain ⟨w, rfl⟩ := hz
  rw [Int.cast_mul, Int.cast_natCast, AddValuation.map_mul, hP]
  exact le_add_of_nonneg_right (hpv.int_nonneg w)

/-- Over one whole period the unit arguments of a shifted arm have inverses summing to zero
modulo p. -/
private theorem armPeriod_inverse_sum {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpv : PAdicVal v p) (hP : v (p : K) = 1) (s : ℚ) (hs : ¬ p ∣ s.den) (b : ℕ) :
    (1 : WithTop ℤ) ≤ v (∑ k ∈ range p,
      if lownerPoleAt p (k + b) s then (0 : K) else (((k + b : ℕ) : K) + (s : K))⁻¹) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let N (k : ℕ) : ℤ := (s.den : ℤ) * ((k + b : ℕ) : ℤ) + s.num
  let I (k : ℕ) : ℤ := (s.den : ℤ) * ((((N k : ℤ) : ZMod p)⁻¹).val : ℤ)
  have hDen : ((s.den : ℕ) : ZMod p) ≠ 0 := fun h =>
    hs ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hUnit := lownerNatUnitVal hpv hs
  have hTerm (k : ℕ) : (1 : WithTop ℤ) ≤ v ((if lownerPoleAt p (k + b) s then (0 : K)
      else (((k + b : ℕ) : K) + (s : K))⁻¹) - (I k : K)) := by
    by_cases h : lownerPoleAt p (k + b) s
    · have hN : ((N k : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
      have hI : I k = 0 := by simp [I, hN]
      rw [if_pos h, hI, Int.cast_zero, sub_zero, AddValuation.map_zero]
      exact le_top
    · rw [if_neg h]
      have hNz : ((N k : ℤ) : ZMod p) ≠ 0 := fun e =>
        h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
      have hv : v ((N k : ℤ) : K) = 0 := lownerIntVal_zero hpv _ h
      have hNK : ((N k : ℤ) : K) ≠ 0 := by
        intro e
        rw [e, AddValuation.map_zero] at hv
        exact WithTop.top_ne_coe hv
      have hDK : (s.den : K) ≠ 0 := by
        intro e
        rw [e, AddValuation.map_zero] at hUnit
        exact WithTop.top_ne_coe hUnit
      have hArg : (((k + b : ℕ) : K) + (s : K)) = ((N k : ℤ) : K) / (s.den : K) := by
        rw [Rat.cast_def s]
        simp only [N]
        push_cast
        field_simp
      have hdvd : (p : ℤ) ∣ 1 - N k * (((N k : ℤ) : ZMod p)⁻¹).val := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        push_cast
        rw [ZMod.natCast_val, ZMod.cast_id', id_eq, mul_inv_cancel₀ hNz, sub_self]
      have he : (((k + b : ℕ) : K) + (s : K))⁻¹ - (I k : K) =
          (s.den : K) * (((N k : ℤ) : K)⁻¹ *
            ((1 - N k * (((N k : ℤ) : ZMod p)⁻¹).val : ℤ) : K)) := by
        rw [hArg, inv_div]
        simp only [I]
        push_cast
        field_simp
      rw [he, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_inv, hv, hUnit,
        neg_zero, zero_add, zero_add]
      exact armPrime_le_int hpv hP _ hdvd
  have hSum : (p : ℤ) ∣ ∑ k ∈ range p, I k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    let F (x : ZMod p) : ZMod p :=
      ((s.den : ℕ) : ZMod p) * (((s.den : ℕ) : ZMod p) * (x + (b : ZMod p)) + (s.num : ZMod p))⁻¹
    have h1 : ((∑ k ∈ range p, I k : ℤ) : ZMod p) = ∑ k ∈ range p, F (k : ZMod p) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [I, N, F]
      push_cast
      rw [ZMod.natCast_val, ZMod.cast_id', id_eq]
    have h2 : ∑ k ∈ range p, F (k : ZMod p) = ∑ x : ZMod p, F x := by
      refine Finset.sum_nbij' (fun k => (k : ZMod p)) ZMod.val ?_ ?_ ?_ ?_ ?_
      · intro k _; exact mem_univ _
      · intro x _; exact mem_range.mpr (ZMod.val_lt x)
      · intro k hk; exact ZMod.val_cast_of_lt (mem_range.mp hk)
      · intro x _; exact ZMod.natCast_zmod_val x
      · intro k _; rfl
    let e : ZMod p ≃ ZMod p := ((Equiv.addRight (b : ZMod p)).trans
      (Equiv.mulLeft₀ ((s.den : ℕ) : ZMod p) hDen)).trans ((Equiv.addRight (s.num : ZMod p)).trans
        (Equiv.inv (ZMod p)))
    have h3 : ∑ x : ZMod p, F x = ((s.den : ℕ) : ZMod p) * ∑ x : ZMod p, x := by
      rw [← e.sum_comp (fun x : ZMod p => x), Finset.mul_sum]
      rfl
    have h4 : ∑ x : ZMod p, x = 0 := by
      have h := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 1 (by rw [ZMod.card]; omega)
      simpa only [pow_one] using h
    rw [h1, h2, h3, h4, mul_zero]
  have hI := armPrime_le_int hpv hP _ hSum
  have hd : (1 : WithTop ℤ) ≤ v (∑ k ∈ range p, ((if lownerPoleAt p (k + b) s then (0 : K)
      else (((k + b : ℕ) : K) + (s : K))⁻¹) - (I k : K))) :=
    AddValuation.map_le_sum v fun k _ => hTerm k
  rw [Finset.sum_sub_distrib] at hd
  rw [Int.cast_sum] at hI
  have h := (le_min hd hI).trans (v.map_add _ _)
  rwa [sub_add_cancel] at h

omit [CharZero K] in
private theorem armPeriod_pole {p : ℕ} (hp : p.Prime) (s : ℚ) (hs : ¬ p ∣ s.den) (b : ℕ) :
    ∃ k < p, lownerPoleAt p (k + b) s := by
  letI : Fact p.Prime := ⟨hp⟩
  have hDen : ((s.den : ℕ) : ZMod p) ≠ 0 := fun h =>
    hs ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let x : ZMod p := -(s.num : ZMod p) / ((s.den : ℕ) : ZMod p) - (b : ZMod p)
  refine ⟨x.val, ZMod.val_lt x, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id_eq]
  simp only [x]
  field_simp
  ring

/-- At reached order one the difference of the normalized values at two nodes of one residue
class equals the difference of their rational digits modulo p². -/
theorem armNative_value_second (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (X : K) (deleted : List ℕ) (σ : ℕ)
    (hPos : ∀ a ∈ D.collectedTerms, 1 ≤ a.2.1)
    (hCoeff : ∀ a ∈ D.collectedTerms, ¬ p ∣ a.2.2.den)
    (hDen : ∀ a ∈ D.collectedTerms, ¬ p ∣ a.1.den)
    (hOrder : ∀ a ∈ D.collectedTerms, ∀ i < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (i + armModeMoveAt M n a.1) a.1 → a.2.1 ≤ 1)
    (j l : ℕ) (hj : σ + p * j < n + 2 * armModeSuffixAt M n)
    (hl : σ + p * l < n + 2 * armModeSuffixAt M n) :
    let F := armNativeFrame D M n deleted X
    let V := armNativeValueDigit D M p n 1
    (2 : WithTop ℤ) ≤ v ((p : K) ^ 1 * F.f ((σ + p * j : ℕ) : ℤ) -
      (p : K) ^ 1 * F.f ((σ + p * l : ℕ) : ℤ) -
      ((V ((σ + p * j : ℕ) : ℤ) - V ((σ + p * l : ℕ) : ℤ) : ℚ) : K)) := by
  dsimp only
  let H (k : ℕ) (a : ℚ × ℕ × ℚ) : K :=
    (p : K) ^ 1 * ((a.2.2 : K) * ((((k + armModeMoveAt M n a.1 : ℕ) : K) + (a.1 : K)) ^ a.2.1)⁻¹) -
      (lownerLambdaLeadingTerm p (k + armModeMoveAt M n a.1) 1 a.2.1 a.1 a.2.2 : K)
  let g (t : ℕ) : K := ∑ k ∈ range t, (D.collectedTerms.map (H k)).sum
  have hg (t : ℕ) : (p : K) ^ 1 * (armNativeFrame D M n deleted X).f (t : ℤ) -
      (armNativeValueDigit D M p n 1 (t : ℤ) : K) = g t := by
    let data : RatData K := RatData.ofTerms (armModeTermsAt D M n)
    change (p : K) ^ 1 * (∑ i ∈ range (t : ℤ).toNat, data.r (i : K)) - _ = _
    rw [armNativeValueDigit, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Int.toNat_natCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [data, RatData.r, RatData.ofTerms, armModeTermsAt, List.map_map,
      Polynomial.eval_zero, add_zero, Rat.cast_list_sum]
    rw [← List.sum_map_mul_left]
    generalize D.collectedTerms = xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply] at ih ⊢
      rw [← ih]
      simp only [H]
      push_cast
      ring
  have hSwap (xs : List (ℚ × ℕ × ℚ)) (t : ℕ) :
      ∑ k ∈ range p, (xs.map (H (t + k))).sum = (xs.map fun a => ∑ k ∈ range p, H (t + k) a).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hPeriod (t : ℕ) (ht : t + p ≤ n + 2 * armModeSuffixAt M n) :
      (2 : WithTop ℤ) ≤ v (g (t + p) - g t) := by
    have he : g (t + p) - g t = ∑ k ∈ range p, (D.collectedTerms.map (H (t + k))).sum := by
      simp only [g, Finset.sum_range_add]
      ring
    rw [he, hSwap]
    have hList : ∀ xs : List (ℚ × ℕ × ℚ), (∀ a ∈ xs, a ∈ D.collectedTerms) →
        (2 : WithTop ℤ) ≤ v ((xs.map fun a => ∑ k ∈ range p, H (t + k) a).sum) := by
      intro xs
      induction xs with
      | nil =>
        intro _
        simp [AddValuation.map_zero]
      | cons a xs ih =>
        intro hx
        rw [List.map_cons, List.sum_cons]
        refine (le_min ?_ (ih fun c hc => hx c (List.mem_cons_of_mem _ hc))).trans (v.map_add _ _)
        have ha := hx a List.mem_cons_self
        obtain ⟨k, hk, hPole⟩ := armPeriod_pole hp a.1 (hDen a ha) (t + armModeMoveAt M n a.1)
        have hm : a.2.1 = 1 := le_antisymm
          (hOrder a ha (t + k) (by omega) (by
            rwa [show t + k + armModeMoveAt M n a.1 = k + (t + armModeMoveAt M n a.1) by omega]))
          (hPos a ha)
        have hSum : ∑ k ∈ range p, H (t + k) a = (p : K) * ((a.2.2 : K) * ∑ k ∈ range p,
            if lownerPoleAt p (k + (t + armModeMoveAt M n a.1)) a.1 then (0 : K)
            else (((k + (t + armModeMoveAt M n a.1) : ℕ) : K) + (a.1 : K))⁻¹) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hi : t + k + armModeMoveAt M n a.1 = k + (t + armModeMoveAt M n a.1) := by omega
          simp only [H, hi, hm, pow_one, lownerLambdaLeadingTerm, true_and]
          split_ifs
          · push_cast
            ring
          · simp
        rw [hSum, AddValuation.map_mul, AddValuation.map_mul, hP]
        have hc := lownerRatIntegral hpv a.2.2 (hCoeff a ha)
        have hs := armPeriod_inverse_sum (v := v) hp hp2 hpv hP a.1 (hDen a ha)
          (t + armModeMoveAt M n a.1)
        exact (show (1 : WithTop ℤ) + 1 = 2 by norm_num) ▸
          add_le_add le_rfl (hs.trans (le_add_of_nonneg_left hc))
    exact hList _ fun a ha => ha
  have hBase (i : ℕ) (hi : σ + p * i < n + 2 * armModeSuffixAt M n) :
      (2 : WithTop ℤ) ≤ v (g (σ + p * i) - g σ) := by
    induction i with
    | zero => simp [AddValuation.map_zero]
    | succ i ih =>
      have he : σ + p * (i + 1) = σ + p * i + p := by ring
      rw [he] at hi ⊢
      have h := (le_min (hPeriod (σ + p * i) hi.le) (ih (by omega))).trans (v.map_add _ _)
      rwa [sub_add_sub_cancel] at h
  have h := v.map_le_sub (hBase j hj) (hBase l hl)
  rw [sub_sub_sub_cancel_right, ← hg, ← hg] at h
  rw [Rat.cast_sub]
  convert h using 2
  ring

/-- At reached order one the normalized diagonal equals its rational digit modulo p². -/
theorem armNative_diagonal_second (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {p n : ℕ} (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (X : K) (deleted : List ℕ) (t : ℤ)
    (ht : t.toNat ≤ n + 2 * armModeSuffixAt M n)
    (hCentre : 0 ≤ v (X - (armModeOffsetAt D M n : K)))
    (hPos : ∀ a ∈ D.collectedTerms, 1 ≤ a.2.1)
    (hCoeff : ∀ a ∈ D.collectedTerms, ¬ p ∣ a.2.2.den)
    (hDen : ∀ a ∈ D.collectedTerms, ¬ p ∣ a.1.den)
    (hOrder : ∀ a ∈ D.collectedTerms, ∀ i < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (i + armModeMoveAt M n a.1) a.1 → a.2.1 ≤ 1) :
    (2 : WithTop ℤ) ≤ v ((p : K) ^ 2 * (armNativeFrame D M n deleted X).d t -
      (armNativeDerivativeDigit D M p n 2 t : K)) := by
  let data : RatData K := RatData.ofTerms (armModeTermsAt D M n)
  have hf : (armNativeFrame D M n deleted X).d t =
      X - (armModeOffsetAt D M n : K) + ∑ i ∈ range t.toNat, data.dr (i : K) := by
    simp only [armNativeFrame, frameOfCell, CauchyFrame.ofRat, RatData.diag,
      RatData.dsum, mul_one, sub_zero]
    rfl
  have hp2 : v ((p : K) ^ 2) = 2 := by
    rw [AddValuation.map_pow, hP]
    rfl
  rw [hf, mul_add, add_sub_assoc]
  have hC : (2 : WithTop ℤ) ≤ v ((p : K) ^ 2 * (X - (armModeOffsetAt D M n : K))) := by
    rw [AddValuation.map_mul, hp2]
    exact le_add_of_nonneg_right hCentre
  refine (le_min hC ?_).trans (v.map_add _ _)
  rw [armNativeDerivativeDigit, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply AddValuation.map_le_sum
  intro i hi
  have hi' := (Finset.mem_range.mp hi).trans_le ht
  simp only [data, RatData.dr, RatData.ofTerms, armModeTermsAt, List.map_map,
    Polynomial.derivative_zero, Polynomial.eval_zero, add_zero, Rat.cast_list_sum]
  rw [← List.sum_map_mul_left]
  try simp only [List.map_map]
  apply armDigit_list_difference
  intro a ha
  let c : ℚ := -((a.2.1 : ℚ) * a.2.2)
  have hc : 0 ≤ v (c : K) := by
    dsimp [c]
    rw [Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, AddValuation.map_neg, AddValuation.map_mul]
    exact add_nonneg (hpv.nat_nonneg a.2.1) (lownerRatIntegral hpv a.2.2 (hCoeff a ha))
  have hTerm : (2 : WithTop ℤ) ≤ v ((p : K) ^ 2 * ((c : K) *
      ((((i + armModeMoveAt M n a.1 : ℕ) : K) + (a.1 : K)) ^ (a.2.1 + 1))⁻¹) -
      (lownerLambdaLeadingTerm p (i + armModeMoveAt M n a.1) 2 (a.2.1 + 1) a.1 c : K)) := by
    by_cases h : lownerPoleAt p (i + armModeMoveAt M n a.1) a.1
    · have hm : a.2.1 = 1 := le_antisymm (hOrder a ha i hi' h) (hPos a ha)
      simp only [lownerLambdaLeadingTerm, hm, h, and_self, if_true]
      push_cast
      rw [div_pow, div_eq_mul_inv, show (p : K) ^ 2 * ((c : K) *
        (((i : K) + (armModeMoveAt M n a.1 : K) + (a.1 : K)) ^ 2)⁻¹) -
        (c : K) * ((p : K) ^ 2 * (((i : K) + (armModeMoveAt M n a.1 : K) + (a.1 : K)) ^ 2)⁻¹) = 0
        by ring, AddValuation.map_zero]
      exact le_top
    · have hU : v (((i + armModeMoveAt M n a.1 : ℕ) : K) + (a.1 : K)) = 0 :=
        lownerShiftUnit hpv a.1 (hDen a ha) _ h
      simp only [lownerLambdaLeadingTerm, h, and_false, if_false, Rat.cast_zero, sub_zero]
      rw [AddValuation.map_mul, hp2, AddValuation.map_mul, AddValuation.map_inv,
        AddValuation.map_pow, hU, nsmul_zero, neg_zero, add_zero]
      exact le_add_of_nonneg_right hc
  simpa [Function.comp_apply, c, Nat.cast_add, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_neg, Rat.cast_mul, neg_mul, mul_assoc, add_assoc, add_left_comm, add_comm] using hTerm

end

#print axioms armNative_value_digit
#print axioms armNative_value_second
#print axioms armNative_diagonal_second
#print axioms armNative_diagonal_digit

end CatalanCore.Uniform.Content.Generic.UR
