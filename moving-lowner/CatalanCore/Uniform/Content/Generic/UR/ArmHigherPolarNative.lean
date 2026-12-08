module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherEntryNative
import all CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedPolar
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherEntryNative

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField Copied

/-- The paper's fixed arithmetic potentials, evaluated at one physical label. -/
private def native_polar_weight (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (t : ℤ) : ℕ :=
  if p ≤ t.toNat + armModeMoveAt M n 1 then armHigherOrder D + 1
  else if (1 / 2 : ℚ) ∈ D.shifts ∧ (p + 1) / 2 ≤ t.toNat + armModeMoveAt M n (1 / 2)
    then 1 else 0

private theorem native_digit_zero (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p j : ℕ) (derivative : Bool) (t : ℤ)
    (h : ∀ a ∈ D.collectedTerms, a.2.1 = j →
      ∀ k < t.toNat + armModeMoveAt M n a.1,
        ¬ (p : ℤ) ∣ (a.1.den : ℤ) * (k : ℤ) + a.1.num) :
    translatedLownerPolarDigit (armNativePolarSource D) (armNativePolarParams D M n)
      0 p j derivative t = 0 := by
  unfold translatedLownerPolarDigit
  simp only [native_geometry]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨⟨a, i⟩, hai, rfl⟩ := List.mem_map.mp hz
  have ha : a ∈ D.collectedTerms := by
    have hmem := List.mem_map_of_mem (f := Prod.fst) hai
    simpa only [armNativePolarSource, List.zipIdx_map_fst] using hmem
  dsimp only
  by_cases hj : a.2.1 = j
  · rw [if_pos hj, native_move D M n hai]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
    change k ∈ (List.range (t.toNat + armModeMoveAt M n a.1)).flatMap
      (fun v : ℕ => [(v : ℤ)]) at hk
    obtain ⟨v, hv, hvk⟩ := List.mem_flatMap.mp hk
    have he : k = (v : ℤ) := List.mem_singleton.mp hvk
    rw [he]
    exact if_neg (h a ha hj v (List.mem_range.mp hv))
  · exact if_neg hj

private theorem unit_prefix_no_pole (p k N : ℕ) (hN : N < p) (hk : k < N) :
    ¬ (p : ℤ) ∣ ((1 : ℚ).den : ℤ) * (k : ℤ) + (1 : ℚ).num := by
  norm_num only [Rat.den_one, Rat.num_one, Nat.cast_one, one_mul]
  intro hd
  have hd' : p ∣ k + 1 := by exact_mod_cast hd
  have hle := Nat.le_of_dvd (by omega : 0 < k + 1) hd'
  omega

private theorem half_prefix_no_pole (p k N : ℕ) (hN : N < (p + 1) / 2) (hk : k < N) :
    ¬ (p : ℤ) ∣ ((1 / 2 : ℚ).den : ℤ) * (k : ℤ) + (1 / 2 : ℚ).num := by
  norm_num
  intro hd
  have hd' : p ∣ 2 * k + 1 := by exact_mod_cast hd
  have hle := Nat.le_of_dvd (by omega : 0 < 2 * k + 1) hd'
  omega

private theorem native_high_digit_zero (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p j : ℕ) (derivative : Bool) (t : ℤ)
    (hSupport : armHigherStructuredSupport D) (hj : j ≠ 1)
    (hUnit : t.toNat + armModeMoveAt M n 1 < p) :
    translatedLownerPolarDigit (armNativePolarSource D) (armNativePolarParams D M n)
      0 p j derivative t = 0 := by
  apply native_digit_zero D M n p j derivative t
  intro a ha haj k hk
  have hs := hSupport.2.2 a ha
  rcases hs with hs | ⟨_, _, ho⟩
  · rw [hs] at hk ⊢
    exact unit_prefix_no_pole p k _ hUnit hk
  · exact (hj (haj.symm.trans ho)).elim

private theorem native_all_digit_zero (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p j : ℕ) (derivative : Bool) (t : ℤ)
    (hSupport : armHigherStructuredSupport D)
    (hUnit : t.toNat + armModeMoveAt M n 1 < p)
    (hHalf : (1 / 2 : ℚ) ∈ D.shifts →
      t.toNat + armModeMoveAt M n (1 / 2) < (p + 1) / 2) :
    translatedLownerPolarDigit (armNativePolarSource D) (armNativePolarParams D M n)
      0 p j derivative t = 0 := by
  apply native_digit_zero D M n p j derivative t
  intro a ha _ k hk
  rcases hSupport.2.2 a ha with hs | ⟨_, hs, _⟩
  · rw [hs] at hk ⊢
    exact unit_prefix_no_pole p k _ hUnit hk
  · rw [hs] at hk ⊢
    have hmem : (1 / 2 : ℚ) ∈ D.shifts := by
      simp only [TranslatedArmDesign.shifts, List.mem_eraseDups, List.mem_map]
      exact ⟨a, ha, hs⟩
    exact half_prefix_no_pole p k _ (hHalf hmem) hk

private theorem native_low_residue_ne (M : TranslatedArmMode) (n p : ℕ) (t u : ℤ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (he : t ≠ u)
    (hT : t.toNat + armModeMoveAt M n 1 < p)
    (hU : u.toNat + armModeMoveAt M n 1 < p) : t % (p : ℤ) ≠ u % (p : ℤ) := by
  have htlt : t < (p : ℤ) := by
    have htn := Int.toNat_of_nonneg ht
    have h : t.toNat < p := by omega
    have h' : (t.toNat : ℤ) < p := by exact_mod_cast h
    simpa only [htn] using h'
  have hult : u < (p : ℤ) := by
    have hun := Int.toNat_of_nonneg hu
    have h : u.toNat < p := by omega
    have h' : (u.toNat : ℤ) < p := by exact_mod_cast h
    simpa only [hun] using h'
  simpa only [Int.emod_eq_of_lt ht htlt, Int.emod_eq_of_lt hu hult] using he

private theorem native_low_offdiag_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (t u : ℤ) (hSupport : armHigherStructuredSupport D)
    (he : t ≠ u) (hResidue : t % (p : ℤ) ≠ u % (p : ℤ))
    (hT : t.toNat + armModeMoveAt M n 1 < p)
    (hU : u.toNat + armModeMoveAt M n 1 < p) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p (armHigherOrder D) t u ≤ 1 := by
  unfold translatedLownerPolarCost
  rw [if_neg he, if_neg hResidue, add_zero]
  apply foldl_max_upper _ _ _ (by omega)
  intro b hb
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  by_cases hj : j = 1
  · subst j
    split <;> omega
  · rw [native_high_digit_zero D M n p j false t hSupport hj hT,
      native_high_digit_zero D M n p j false u hSupport hj hU]
    simp

private theorem native_low_diag_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (t : ℤ) (hSupport : armHigherStructuredSupport D)
    (hT : t.toNat + armModeMoveAt M n 1 < p) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p (armHigherOrder D) t t ≤ 2 := by
  unfold translatedLownerPolarCost
  rw [if_pos rfl]
  apply foldl_max_upper _ _ _ (by omega)
  intro b hb
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  by_cases hj : j = 1
  · subst j
    split <;> omega
  · rw [native_high_digit_zero D M n p j true t hSupport hj hT]
    simp

private theorem native_zero_cost (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (t u : ℤ) (hSupport : armHigherStructuredSupport D)
    (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hT : t.toNat + armModeMoveAt M n 1 < p)
    (hU : u.toNat + armModeMoveAt M n 1 < p)
    (hHalfT : (1 / 2 : ℚ) ∈ D.shifts → t.toNat + armModeMoveAt M n (1 / 2) < (p + 1) / 2)
    (hHalfU : (1 / 2 : ℚ) ∈ D.shifts → u.toNat + armModeMoveAt M n (1 / 2) < (p + 1) / 2) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p (armHigherOrder D) t u ≤ 0 := by
  have hzT (j : ℕ) (d : Bool) := native_all_digit_zero D M n p j d t hSupport hT hHalfT
  have hzU (j : ℕ) (d : Bool) := native_all_digit_zero D M n p j d u hSupport hU hHalfU
  unfold translatedLownerPolarCost
  by_cases he : t = u
  · rw [if_pos he]
    apply foldl_max_upper _ _ _ le_rfl
    intro b hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    simp only [hzT, ne_self_iff_false, ite_false, le_refl]
  · rw [if_neg he, if_neg (native_low_residue_ne M n p t u ht hu he hT hU), add_zero]
    apply foldl_max_upper _ _ _ le_rfl
    intro b hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    simp only [hzT, hzU, ne_self_iff_false, ite_false, le_refl]

/-- The fixed polar weights cover every arithmetic entry debit. -/
private theorem native_polar_weight_covers (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (t u : ℤ) (hSupport : armHigherStructuredSupport D)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    translatedLownerPolarCost (armNativePolarSource D) (armNativePolarParams D M n)
      0 p (armHigherOrder D) t u ≤
      native_polar_weight D M n p t + native_polar_weight D M n p u := by
  by_cases hT : p ≤ t.toNat + armModeMoveAt M n 1
  · exact (polar_cost_upper _ _ _ _ _ _ _).trans (by simp only [native_polar_weight, if_pos hT]; omega)
  by_cases hU : p ≤ u.toNat + armModeMoveAt M n 1
  · exact (polar_cost_upper _ _ _ _ _ _ _).trans (by simp only [native_polar_weight, if_pos hU]; omega)
  have hT' : t.toNat + armModeMoveAt M n 1 < p := by omega
  have hU' : u.toNat + armModeMoveAt M n 1 < p := by omega
  by_cases hHalfT : (1 / 2 : ℚ) ∈ D.shifts ∧ (p + 1) / 2 ≤ t.toNat + armModeMoveAt M n (1 / 2)
  · by_cases he : t = u
    · subst u
      simpa only [native_polar_weight, if_neg hT, if_pos hHalfT] using
        native_low_diag_cost D M n p t hSupport hT'
    · exact (native_low_offdiag_cost D M n p t u hSupport he
        (native_low_residue_ne M n p t u ht hu he hT' hU') hT' hU').trans
        (by simp only [native_polar_weight, if_neg hT, if_pos hHalfT]; omega)
  by_cases hHalfU : (1 / 2 : ℚ) ∈ D.shifts ∧ (p + 1) / 2 ≤ u.toNat + armModeMoveAt M n (1 / 2)
  · have he : t ≠ u := by intro he; subst u; exact hHalfT hHalfU
    exact (native_low_offdiag_cost D M n p t u hSupport he
      (native_low_residue_ne M n p t u ht hu he hT' hU') hT' hU').trans
      (by simp only [native_polar_weight, if_neg hU, if_pos hHalfU]; omega)
  · exact (native_zero_cost D M n p t u hSupport ht hu hT' hU'
      (by intro hs; by_contra hh; exact hHalfT ⟨hs, by omega⟩)
      (by intro hs; by_contra hh; exact hHalfU ⟨hs, by omega⟩)).trans (Nat.zero_le _)

#print axioms native_polar_weight_covers

theorem armHigher_physical_weight_sum_le {K : Type*} [Field K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    (deleted : List ℕ) (x : K) (f : ℤ → ℕ) :
    let F := armNativeFrame D M n deleted x
    (∑ i, f (F.xs i)) + (∑ j, f (F.ys j)) ≤
      (∑ i ∈ Finset.range n, f (i : ℤ)) +
        (∑ i ∈ Finset.range (n + 2 * armModeSuffixAt M n), f (i : ℤ)) := by
  dsimp only
  let F := armNativeFrame D M n deleted x
  have hRows : (∑ i, f (F.xs i)) = ∑ t ∈ F.R, f t := by
    symm
    change (∑ t ∈ Finset.univ.image F.xs, f t) = _
    rw [Finset.sum_image (fun a _ b _ hab => F.hxs hab)]
  have hCols : (∑ j, f (F.ys j)) = ∑ t ∈ F.C, f t := by
    symm
    change (∑ t ∈ Finset.univ.image F.ys, f t) = _
    rw [Finset.sum_image (fun a _ b _ hab => F.hys hab)]
  have hInter : F.R ∩ F.C = coreSet n deleted := by
    rw [show F.R = rowSet n (armModeSuffixAt M n) deleted from frameOfCell_R _ _ _ _ _,
      show F.C = colSet n (armModeSuffixAt M n) deleted from frameOfCell_C _ _ _ _ _,
      rowSet_inter_colSet]
  have hCore : coreSet n deleted ⊆ (Finset.range n).image (fun i : ℕ => (i : ℤ)) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩
  have hUnion : F.R ∪ F.C ⊆
      (Finset.range (n + 2 * armModeSuffixAt M n)).image (fun i : ℕ => (i : ℤ)) := by
    intro t ht
    have hb := lownerLambda_node_bounds (RatData.ofTerms (armModeTermsAt D M n))
      (x - (armModeOffsetAt D M n : K)) n (armModeSuffixAt M n) deleted ht
    have htN : t.toNat < n + 2 * armModeSuffixAt M n := by omega
    exact Finset.mem_image.mpr ⟨t.toNat, Finset.mem_range.mpr htN, Int.toNat_of_nonneg hb.1⟩
  have hSum := add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hUnion (fun _ _ _ => Nat.zero_le _))
    (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hCore (fun _ _ _ => Nat.zero_le _))
  rw [← hInter, Finset.sum_union_inter] at hSum
  rw [hRows, hCols]
  have castSum (N : ℕ) :
      (∑ i ∈ (Finset.range N).image (fun i : ℕ => (i : ℤ)), f i) =
        ∑ i ∈ Finset.range N, f (i : ℤ) := by
    apply Finset.sum_image
    intro a ha b hb hab
    change (a : ℤ) = (b : ℤ) at hab
    exact Int.ofNat_inj.mp hab
  rw [castSum, castSum] at hSum
  simpa only [add_comm] using hSum

private theorem range_above_count (N a : ℕ) :
    (∑ i ∈ Finset.range N, if a ≤ i then 1 else 0 : ℕ) = N - a := by
  have he : (Finset.range N).filter (fun i => a ≤ i) = Finset.Ico a N := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, he, Nat.card_Ico]

private theorem native_weight_nat_cut (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p i : ℕ) :
    native_polar_weight D M n p (i : ℤ) =
      if p - armModeMoveAt M n 1 ≤ i then armHigherOrder D + 1
      else if (1 / 2 : ℚ) ∈ D.shifts ∧ (p + 1) / 2 - armModeMoveAt M n (1 / 2) ≤ i
        then 1 else 0 := by
  unfold native_polar_weight
  simp only [Int.toNat_natCast, Nat.sub_le_iff_le_add]

private theorem native_polar_mass_nat {K : Type*} [Field K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ)
    (deleted : List ℕ) (x : K) :
    let F := armNativeFrame D M n deleted x
    let a := p - armModeMoveAt M n 1
    let b := (p + 1) / 2 - armModeMoveAt M n (1 / 2)
    let A := fun c => (n - c) + (n + 2 * armModeSuffixAt M n - c)
    (∑ i, native_polar_weight D M n p (F.xs i)) +
      (∑ j, native_polar_weight D M n p (F.ys j)) ≤
      if (1 / 2 : ℚ) ∈ D.shifts then
        max ((armHigherOrder D + 1) * A a) (armHigherOrder D * A a + A b)
      else (armHigherOrder D + 1) * A a := by
  dsimp only
  let a := p - armModeMoveAt M n 1
  let b := (p + 1) / 2 - armModeMoveAt M n (1 / 2)
  let H := armHigherOrder D
  let N := n + 2 * armModeSuffixAt M n
  have hs := armHigher_physical_weight_sum_le D M n deleted x (native_polar_weight D M n p)
  by_cases hHalf : (1 / 2 : ℚ) ∈ D.shifts
  · rw [if_pos hHalf]
    by_cases hab : b ≤ a
    · have he (i : ℕ) : native_polar_weight D M n p (i : ℤ) =
          H * (if a ≤ i then 1 else 0) + (if b ≤ i then 1 else 0) := by
        rw [native_weight_nat_cut]
        change (if a ≤ i then H + 1 else if (1 / 2 : ℚ) ∈ D.shifts ∧ b ≤ i then 1 else 0) = _
        by_cases hai : a ≤ i
        · have hbi : b ≤ i := hab.trans hai
          simp only [if_pos hai, if_pos hbi, mul_one]
        · simp only [if_neg hai, zero_mul, mul_zero, zero_add, hHalf, true_and]
      simp_rw [he] at hs
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, range_above_count] at hs
      refine hs.trans (le_trans ?_ (le_max_right _ _))
      dsimp [H, a, b]
      exact le_of_eq (by ring)
    · have he (i : ℕ) : native_polar_weight D M n p (i : ℤ) =
          (H + 1) * (if a ≤ i then 1 else 0) := by
        rw [native_weight_nat_cut]
        change (if a ≤ i then H + 1 else if (1 / 2 : ℚ) ∈ D.shifts ∧ b ≤ i then 1 else 0) = _
        by_cases hai : a ≤ i
        · simp only [if_pos hai, mul_one]
        · have hbi : ¬ b ≤ i := by omega
          simp only [if_neg hai, hbi, and_false, ite_false, mul_zero]
      simp_rw [he] at hs
      simp only [← Finset.mul_sum, range_above_count] at hs
      refine hs.trans (le_trans ?_ (le_max_left _ _))
      dsimp [H, a]
      exact le_of_eq (by ring)
  · rw [if_neg hHalf]
    have he (i : ℕ) : native_polar_weight D M n p (i : ℤ) =
        (H + 1) * (if a ≤ i then 1 else 0) := by
      rw [native_weight_nat_cut]
      change (if a ≤ i then H + 1 else if (1 / 2 : ℚ) ∈ D.shifts ∧ b ≤ i then 1 else 0) = _
      simp only [hHalf, false_and, ite_false]
      split <;> simp_all
    simp_rw [he] at hs
    simp only [← Finset.mul_sum, range_above_count] at hs
    refine hs.trans ?_
    dsimp [H, a]
    exact le_of_eq (by ring)

private theorem cast_nat_sub (N a : ℕ) :
    ((N - a : ℕ) : ℝ) = max 0 ((N : ℝ) - a) := by
  by_cases ha : a ≤ N
  · rw [Nat.cast_sub ha, max_eq_right (sub_nonneg.mpr (by exact_mod_cast ha))]
  · have hN : N ≤ a := by omega
    rw [Nat.sub_eq_zero_of_le hN, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast hN))]

private theorem native_count_le_length (n m a : ℕ) (s y : ℝ)
    (hn : 0 ≤ (n : ℝ)) (hm : (m : ℝ) ≤ s * n)
    (ha : (n : ℝ) * max 0 y ≤ (a : ℝ)) :
    (((n - a) + (n + 2 * m - a) : ℕ) : ℝ) ≤
      (n : ℝ) * (max 0 (1 - max 0 y) + max 0 (1 + 2 * s - max 0 y)) := by
  rw [Nat.cast_add, cast_nat_sub, cast_nat_sub]
  have h₁ : max 0 ((n : ℝ) - a) ≤ max 0 ((n : ℝ) - n * max 0 y) :=
    max_le_max le_rfl (sub_le_sub_left ha _)
  have h₂' : max 0 (((n + 2 * m : ℕ) : ℝ) - a) ≤
      max 0 ((n : ℝ) + 2 * s * n - n * max 0 y) := by
    apply max_le_max le_rfl
    push_cast
    linarith
  refine (add_le_add h₁ h₂').trans_eq ?_
  have scale (z : ℝ) : max 0 ((n : ℝ) * z) = (n : ℝ) * max 0 z := by
    rw [mul_max_of_nonneg _ _ hn, mul_zero]
  calc
    _ = max 0 ((n : ℝ) * (1 - max 0 y)) +
        max 0 ((n : ℝ) * (1 + 2 * s - max 0 y)) := by congr 2 <;> ring
    _ = _ := by rw [scale, scale]; ring

private theorem native_unit_cut_lower (M : TranslatedArmMode) (n p : ℕ)
    (hn : 0 < n) (hM : 0 ≤ armModeRankMove M 1) :
    (n : ℝ) * max 0 ((p : ℝ) / n - (armModeRankMove M 1 : ℝ)) ≤
      ((p - armModeMoveAt M n 1 : ℕ) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : (armModeMoveAt M n 1 : ℚ) ≤ armModeRankMove M 1 * n :=
    Nat.floor_le (mul_nonneg hM (by positivity))
  have hg' : (armModeMoveAt M n 1 : ℝ) ≤ (armModeRankMove M 1 : ℝ) * n := by exact_mod_cast hg
  have hpG : (p : ℝ) ≤ ((p - armModeMoveAt M n 1 : ℕ) : ℝ) + armModeMoveAt M n 1 := by
    exact_mod_cast (show p ≤ (p - armModeMoveAt M n 1) + armModeMoveAt M n 1 by omega)
  rw [mul_max_of_nonneg _ _ hn'.le, mul_zero]
  apply max_le (by positivity)
  have he : (n : ℝ) * ((p : ℝ) / n - (armModeRankMove M 1 : ℝ)) =
      (p : ℝ) - (armModeRankMove M 1 : ℝ) * n := by field_simp <;> ring
  rw [he]
  linarith

private theorem native_half_cut_lower (M : TranslatedArmMode) (n p : ℕ)
    (hn : 0 < n) (hM : 0 ≤ armModeRankMove M (1 / 2)) :
    (n : ℝ) * max 0 (((p : ℝ) / n) / 2 - (armModeRankMove M (1 / 2) : ℝ)) ≤
      (((p + 1) / 2 - armModeMoveAt M n (1 / 2) : ℕ) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : (armModeMoveAt M n (1 / 2) : ℚ) ≤ armModeRankMove M (1 / 2) * n :=
    Nat.floor_le (mul_nonneg hM (by positivity))
  have hg' : (armModeMoveAt M n (1 / 2) : ℝ) ≤ (armModeRankMove M (1 / 2) : ℝ) * n := by exact_mod_cast hg
  have hpG : (((p + 1) / 2 : ℕ) : ℝ) ≤
      (((p + 1) / 2 - armModeMoveAt M n (1 / 2) : ℕ) : ℝ) + armModeMoveAt M n (1 / 2) := by
    exact_mod_cast (show (p + 1) / 2 ≤ ((p + 1) / 2 - armModeMoveAt M n (1 / 2)) + armModeMoveAt M n (1 / 2) by omega)
  have hpHalf : (p : ℝ) ≤ 2 * (((p + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show p ≤ 2 * ((p + 1) / 2) by omega)
  rw [mul_max_of_nonneg _ _ hn'.le, mul_zero]
  apply max_le (by positivity)
  have he : (n : ℝ) * (((p : ℝ) / n) / 2 - (armModeRankMove M (1 / 2) : ℝ)) =
      (p : ℝ) / 2 - (armModeRankMove M (1 / 2) : ℝ) * n := by field_simp <;> ring
  rw [he]
  linarith

private theorem native_polar_mass_le {K : Type*} [Field K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (hM : armHigherModeGuard D M)
    (u n p : ℕ) (hn : 0 < n) (deleted : List ℕ) (x : K) :
    let F := armNativeFrame D M n deleted x
    (((∑ i, native_polar_weight D M n p (F.xs i)) +
      (∑ j, native_polar_weight D M n p (F.ys j)) : ℕ) : ℝ) ≤
        -(n : ℝ) * armHigherPolar D M u ((p : ℝ) / n) := by
  let F := armNativeFrame D M n deleted x
  let T := (∑ i, native_polar_weight D M n p (F.xs i)) +
    (∑ j, native_polar_weight D M n p (F.ys j))
  let H := armHigherOrder D
  let m := armModeSuffixAt M n
  let a := p - armModeMoveAt M n 1
  let b := (p + 1) / 2 - armModeMoveAt M n (1 / 2)
  let A := fun c => (n - c) + (n + 2 * m - c)
  let s : ℝ := armModeRankSuffix M
  let lengthAfter := fun y : ℝ => max 0 (1 - max 0 y) + max 0 (1 + 2 * s - max 0 y)
  let U := lengthAfter ((p : ℝ) / n - (armModeRankMove M 1 : ℝ))
  let V := lengthAfter (((p : ℝ) / n) / 2 - (armModeRankMove M (1 / 2) : ℝ))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (m : ℚ) ≤ armModeRankSuffix M * n :=
    Nat.floor_le (mul_nonneg (armModeRankSuffix_pos M hM).le (by positivity))
  have hm' : (m : ℝ) ≤ s * n := by
    dsimp only [s]
    exact_mod_cast hm
  have hU : (A a : ℝ) ≤ (n : ℝ) * U := native_count_le_length n m a s _ hn'.le hm'
    (native_unit_cut_lower M n p hn (armModeRankMove_nonneg M hM 1))
  have hV : (A b : ℝ) ≤ (n : ℝ) * V := native_count_le_length n m b s _ hn'.le hm'
    (native_half_cut_lower M n p hn (armModeRankMove_nonneg M hM (1 / 2)))
  have hMass := native_polar_mass_nat D M n p deleted x
  dsimp only at hMass
  by_cases hHalf : (1 / 2 : ℚ) ∈ D.shifts
  · rw [if_pos hHalf] at hMass
    have hMassR : (T : ℝ) ≤ max (((H : ℝ) + 1) * (A a : ℝ))
        ((H : ℝ) * (A a : ℝ) + (A b : ℝ)) := by exact_mod_cast hMass
    have hFinal : (T : ℝ) ≤ (n : ℝ) * (((H : ℝ) + 1) * U + max 0 (V - U)) := by
      refine hMassR.trans (max_le ?_ ?_)
      · have hh := mul_le_mul_of_nonneg_left hU (show 0 ≤ (H : ℝ) + 1 by positivity)
        have hz := mul_nonneg hn'.le (le_max_left (0 : ℝ) (V - U))
        nlinarith only [hh, hz]
      · have hh := mul_le_mul_of_nonneg_left hU (show 0 ≤ (H : ℝ) by positivity)
        have hz := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (V - U)) hn'.le
        nlinarith only [hh, hV, hz]
    change (T : ℝ) ≤ _
    unfold armHigherPolar
    simp only [List.contains_iff_mem, hHalf, ite_true]
    change (T : ℝ) ≤ -(n : ℝ) * -(((H : ℝ) + 1) * U + max 0 (V - U))
    convert hFinal using 1 <;> ring
  · rw [if_neg hHalf] at hMass
    have hMassR : (T : ℝ) ≤ ((H : ℝ) + 1) * (A a : ℝ) := by exact_mod_cast hMass
    have hFinal : (T : ℝ) ≤ (n : ℝ) * (((H : ℝ) + 1) * U) := by
      have hh := mul_le_mul_of_nonneg_left hU (show 0 ≤ (H : ℝ) + 1 by positivity)
      nlinarith only [hMassR, hh]
    change (T : ℝ) ≤ _
    unfold armHigherPolar
    simp only [List.contains_iff_mem, hHalf, ite_false, add_zero]
    change (T : ℝ) ≤ -(n : ℝ) * -(((H : ℝ) + 1) * U)
    convert hFinal using 1 <;> ring

#print axioms native_polar_mass_le


/-- Apply the fixed arithmetic potentials to every entry of the actual native matrix. -/
private theorem native_polar_assignment
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n p : ℕ) [Fact p.Prime] (hn : 0 < n) (deleted : List ℕ)
    (hUnits : ∀ a ∈ lownerActiveTerms (armNativePolarSource D),
      ¬ p ∣ a.1.den ∧ ¬ p ∣ ((armNativePolarSource D).netCoeff a.1 a.2).den)
    (hLarge : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) * n < p ^ 2)
    (hBulk : (armNativeFrame D M n deleted (betaGaussX p)).BulkRange p)
    (hSupport : armHigherStructuredSupport D) :
    let F := armNativeFrame D M n deleted (betaGaussX p)
    ((-(((∑ i, native_polar_weight D M n p (F.xs i)) +
      (∑ j, native_polar_weight D M n p (F.ys j)) : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        armNativeValuation D M n deleted p := by
  classical
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let rows := fun i : Fin F.n => -(native_polar_weight D M n p (F.xs i) : ℤ)
  let cols := fun j : Fin F.n => -(native_polar_weight D M n p (F.ys j) : ℤ)
  have hedge (i j : Fin F.n) : ((rows i + cols j : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (F.lowner i j) := by
    have hv := native_polarCost_of (Fact.out : p.Prime) (gaussVal_padicVal p Unit)
      D hD M hM n (armHigherOrder D) hn (betaGaussX p) (betaGaussX_nonneg p) deleted
      (native_shared D M n) (fun _ ha => native_order_bound D ha) hUnits hLarge
      (Function.Embedding.refl (Fin F.n)) (Function.Embedding.refl (Fin F.n)) hBulk i j
    have hw := native_polar_weight_covers D M n p (F.xs i) (F.ys j) hSupport
      (native_node_bounds D M n deleted (betaGaussX p) (F.xs_mem_nodes i)).1
      (native_node_bounds D M n deleted (betaGaussX p) (F.ys_mem_nodes j)).1
    have h := (translatedLowner_negDebit_anti hw).trans hv
    have he : rows i + cols j =
        -((native_polar_weight D M n p (F.xs i) +
          native_polar_weight D M n p (F.ys j) : ℕ) : ℤ) := by
      dsimp [rows, cols]
      push_cast
      ring
    rw [he]
    exact h
  have hdet := lownerTranslated_assignment_bound (gaussVal p Unit) F.lowner rows cols hedge
  rw [armNativeValuation, dif_pos (Fact.out : p.Prime)]
  simpa only [rows, cols, Finset.sum_neg_distrib, ← Nat.cast_sum,
    ← Nat.cast_add, ← neg_add] using hdet

#print axioms native_polar_assignment

/-- Explicit constant debit in the CL02 discrete template. -/
def armHigherPolarDebit (_D : TranslatedArmDesign) (_M : TranslatedArmMode) : ℕ := 0

/-- P in the uniform per-mode coordinates consumed by CL02 package C. -/
theorem armHigherPolar_bound (D : TranslatedArmDesign) (hD : D.Covers) :
    ∀ M ∈ D.modes, ∃ (offset : ℕ) (L : ℝ), 0 < L ∧
      ∀ (k p : ℕ) [Fact p.Prime],
        let n := armScale D k
        let u := (p : ZMod (armConductor D))
        let x : ℚ := (p : ℚ) / n
        0 < n → L * n < (p : ℝ) ^ 2 → p ≤ n * armModePrimeEnd D M →
        p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
        ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
          armHigherPolarGuard D M u.val (x : ℝ) →
          ∃ w : ℤ, (w : WithTop ℤ) ≤ armNativeValuation D M n deleted p ∧
            (n : ℝ) * armHigherPolar D M u.val (x : ℝ) -
              (armHigherPolarDebit D M : ℝ) ≤ w := by
  intro M hM
  let A := (armNativePolarParams D M 1).heightFactor (armNativePolarSource D)
  let H := lownerLambdaArithmeticHeight (armNativePolarSource D)
  let C := armModePrimeEnd D M + A + H + 1
  have hC : 0 < C := by dsimp [C]; omega
  refine ⟨0, (C : ℝ) ^ 2, by positivity, ?_⟩
  intro k p _
  dsimp only
  intro hn hLarge _ _ _ deleted _ _ hGuard
  let n := armScale D k
  have hNat : C ^ 2 * n < p ^ 2 := by exact_mod_cast hLarge
  have hCp : C < p := by
    have hle := Nat.le_mul_of_pos_right (C ^ 2) hn
    nlinarith
  have hHp : H < p := (show H ≤ C by dsimp [C]; omega).trans_lt hCp
  have hA : A ≤ C ^ 2 := by
    have ha : A ≤ C := by dsimp [C]; omega
    nlinarith
  have hAn : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) * n < p ^ 2 := by
    have he : (armNativePolarParams D M n).heightFactor (armNativePolarSource D) = A := rfl
    rw [he]
    exact (Nat.mul_le_mul_right n hA).trans_lt hNat
  have hEnd : armModePrimeEnd D M ≤ C ^ 2 := by
    have he : armModePrimeEnd D M ≤ C := by dsimp [C]; omega
    nlinarith
  have hSpan : n + 2 * armModeSuffixAt M n < p ^ 2 :=
    (armModeLast_bound D M n).trans_lt ((Nat.mul_le_mul_right n hEnd).trans_lt hNat)
  let F := armNativeFrame D M n deleted (betaGaussX p)
  have hBulk : F.BulkRange p := by
    intro a ha b hb
    have ha' := native_node_bounds D M n deleted (betaGaussX p) ha
    have hb' := native_node_bounds D M n deleted (betaGaussX p) hb
    have hs : ((n + 2 * armModeSuffixAt M n : ℕ) : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hSpan
    have hz : ((a - b).natAbs : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> omega
    exact_mod_cast hz
  let T := (∑ i, native_polar_weight D M n p (F.xs i)) +
    (∑ j, native_polar_weight D M n p (F.ys j))
  refine ⟨-(T : ℤ), ?_, ?_⟩
  · exact native_polar_assignment D hD M hM n p hn deleted
      (fun _ ha => native_active_units D p hHp ha) hAn hBulk hGuard.1
  · have hm := native_polar_mass_le D M hGuard.2.1
      (p : ZMod (armConductor D)).val n p hn deleted (betaGaussX p)
    have hm' : (T : ℝ) ≤ -(n : ℝ) * armHigherPolar D M
        (p : ZMod (armConductor D)).val ((p : ℝ) / n) := hm
    simp only [armHigherPolarDebit, Nat.cast_zero, sub_zero, Rat.cast_div, Rat.cast_natCast]
    push_cast
    linarith

#print axioms armHigher_physical_weight_sum_le
#print axioms armHigherPolar_bound
end CatalanCore.Uniform.Content.Generic.UR
