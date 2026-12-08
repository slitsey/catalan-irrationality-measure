module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherBordered
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotDigits
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedGauss

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied HOL

/- Native geometry and term lookup use the descriptor bodies from
RowLownerTranslatedPolar.native_geometry/native_move. -/
private theorem ambient_native_geometry (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    (armHigherBorderedParams D M n).geometryAt 0 = ⟨n, armModeSuffixAt M n, [], 0⟩ := by
  simp [armHigherBorderedParams, CauchyRankParams.geometryAt, CauchyRankParams.mode,
    armModeSuffixAt, Nat.pow_pos]

private theorem ambient_native_move (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ)
    {t : ℚ × ℕ × ℚ} {j : ℕ} (ht : (t, j) ∈ D.collectedTerms.zipIdx) :
    (armHigherBorderedParams D M n).move n 0 j = armModeMoveAt M n t.1 := by
  have hj : D.collectedTerms[j]? = some t := List.mem_zipIdx_iff_getElem?.mp ht
  simp only [CauchyRankParams.move, armHigherBorderedParams, CauchyRankParams.mode,
    List.getElem?_cons_zero, Option.getD_some, List.getElem?_map, hj,
    Option.map_some, armModeMoveAt]

/-- The highest unit pole recenters at the actual native unit move. -/
theorem armHigherBordered_unitMove (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (hSupport : armHigherStructuredSupport D) :
    translatedLownerUnitMove (armHigherBorderedSource D) (armHigherBorderedParams D M n)
      0 (armHigherOrder D) = armModeMoveAt M n 1 := by
  classical
  obtain ⟨t, ht, ht1, htH⟩ := hSupport.2.1
  have ht0 : t.2.2 ≠ 0 := (D.mem_collectedTerms_iff t.1 t.2.1 t.2.2).mp ht |>.2.2
  have hzip : ∃ i, (t, i) ∈ D.collectedTerms.zipIdx := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ht
    exact ⟨i, List.mem_zipIdx_iff_getElem?.mpr (by simpa [he] using List.getElem?_eq_getElem hi)⟩
  unfold translatedLownerUnitMove
  rw [ambient_native_geometry]
  dsimp only [armHigherBorderedSource]
  split
  · rename_i a ha
    have hdec := List.find?_some ha
    have hp : a.1.1 = 1 ∧ a.1.2.1 = armHigherOrder D ∧ a.1.2.2 ≠ 0 := of_decide_eq_true hdec
    rw [ambient_native_move D M n (List.mem_of_find?_eq_some ha), hp.1]
  · rename_i ha
    obtain ⟨i, hi⟩ := hzip
    have hh := List.find?_eq_none.mp ha (t, i) hi
    exact (hh (by simpa [ht1, htH, ht0])).elim

/-- Exact nativePrefixFun expression of the native ambient pencil, including virtual labels. -/
theorem armHigherBorderedAmbient_prefix {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n p : ℕ) (Q : ArmHigherPivotShape)
    (z : K) (hSupport : armHigherStructuredSupport D) (w t : ℕ) :
    armHigherBorderedAmbient D M n p Q z w t =
      if w = t then
        (p : K) ^ (armHigherOrder D + 1) * (armHigherNativePrefix D M n true w : K) +
          (p : K) ^ Q.probeDegree * z
      else (p : K) ^ (armHigherOrder D + 1) *
        (((armHigherNativePrefix D M n false t - armHigherNativePrefix D M n false w) /
          ((t : ℚ) - w) : ℚ) : K) := by
  let nativePrefixFun : Bool → ℕ → ℚ := fun derivative w =>
    ((armHigherBorderedSource D).terms.zipIdx.map fun (b, i) =>
      translatedLownerPrefix b.1 (if derivative then -(b.2.1 : ℚ) * b.2.2 else b.2.2)
        (b.2.1 + if derivative then 1 else 0)
        ((w : ℤ) - (armModeMoveAt M n 1 : ℤ) +
          ((armHigherBorderedParams D M n).move n 0 i : ℤ))).sum
  have hpre : nativePrefixFun = armHigherNativePrefix D M n := by
    funext derivative w
    unfold armHigherNativePrefix
    dsimp only [nativePrefixFun, armHigherBorderedSource]
    congr 1
    calc
      _ = D.collectedTerms.zipIdx.map (fun (b, _) =>
        translatedLownerPrefix b.1 (if derivative then -(b.2.1 : ℚ) * b.2.2 else b.2.2)
          (b.2.1 + if derivative then 1 else 0)
          ((w : ℤ) - (armModeMoveAt M n 1 : ℤ) + (armModeMoveAt M n b.1 : ℤ))) := by
        apply List.map_congr_left
        rintro ⟨b, i⟩ hi
        dsimp only
        rw [ambient_native_move D M n hi]
      _ = _ := by
        change D.collectedTerms.zipIdx.map ((fun b : ℚ × ℕ × ℚ =>
          translatedLownerPrefix b.1 (if derivative then -(b.2.1 : ℚ) * b.2.2 else b.2.2)
            (b.2.1 + if derivative then 1 else 0)
            ((w : ℤ) - (armModeMoveAt M n 1 : ℤ) + (armModeMoveAt M n b.1 : ℤ))) ∘ Prod.fst) = _
        rw [← List.map_map, List.zipIdx_map_fst]
  unfold armHigherBorderedAmbient translatedLownerAmbient
  rw [ambient_native_geometry, armHigherBordered_unitMove D M n hSupport]
  change (if w = t then
    (p : K)^(armHigherOrder D + 1) * (nativePrefixFun true w : K) + (p : K)^Q.probeDegree*z
    else (p : K)^(armHigherOrder D + 1) * (((nativePrefixFun false t - nativePrefixFun false w) /
      ((t : ℚ) - w) : ℚ) : K)) = _
  rw [hpre]

/- Descriptor term/offset bridges retain the existing clean native proof
bodies from RowLownerTranslatedPolar. Deletion does not change f or d. -/
private theorem ambient_native_terms (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    (armHigherBorderedParams D M n).termsAt (armHigherBorderedSource D) n 0 = armModeTermsAt D M n := by
  unfold CauchyRankParams.termsAt armModeTermsAt
  change D.collectedTerms.zipIdx.map _ = D.collectedTerms.map _
  calc
    _ = D.collectedTerms.zipIdx.map
        (fun (t, _) => (t.1 + (armModeMoveAt M n t.1 : ℚ), t.2)) := by
      apply List.map_congr_left
      rintro ⟨t, j⟩ ht
      dsimp only
      rw [ambient_native_move D M n ht]
    _ = _ := by
      change D.collectedTerms.zipIdx.map
        ((fun t : ℚ × ℕ × ℚ => (t.1 + (armModeMoveAt M n t.1 : ℚ), t.2)) ∘ Prod.fst) = _
      rw [← List.map_map, List.zipIdx_map_fst]

private theorem ambient_native_offset (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    (armHigherBorderedParams D M n).e0At (armHigherBorderedSource D) n 0 = armModeOffsetAt D M n := by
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
      rw [ambient_native_move D M n ht]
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

private theorem ambient_native_frame_zero {K : Type*} [Field K] (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (x : K) :
    (RankCauchyScheme.ofTranslated (armHigherBorderedSource D) (armHigherBorderedParams D M n)).frame 0 x =
      armNativeFrame D M n [] x := by
  simp only [RankCauchyScheme.frame, RankCauchyScheme.ofTranslated, ambient_native_geometry,
    ambient_native_terms, ambient_native_offset, armNativeFrame]

theorem armHigherNativePrefix_physical_bridge (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (derivative : Bool) (t : ℕ) :
    armHigherNativePrefix D M n derivative (t + armModeMoveAt M n 1) =
      translatedLownerPhysicalPrefix (armHigherBorderedSource D) (armHigherBorderedParams D M n)
        0 derivative t := by
  let f (a : ℚ × ℕ × ℚ) : ℚ :=
    translatedLownerPrefix a.1 (if derivative then -(a.2.1 : ℚ) * a.2.2 else a.2.2)
      (a.2.1 + if derivative then 1 else 0)
      (((t + armModeMoveAt M n 1 : ℕ) : ℤ) - (armModeMoveAt M n 1 : ℤ) +
        (armModeMoveAt M n a.1 : ℤ))
  unfold armHigherNativePrefix translatedLownerPhysicalPrefix
  rw [ambient_native_geometry]
  dsimp only [armHigherBorderedSource]
  change (D.collectedTerms.map f).sum = (D.collectedTerms.zipIdx.map _).sum
  congr 1
  calc
    _ = D.collectedTerms.zipIdx.map (f ∘ Prod.fst) := by
      rw [← List.map_map, List.zipIdx_map_fst]
    _ = _ := by
      apply List.map_congr_left
      rintro ⟨a, i⟩ ha
      dsimp only [f, Function.comp_apply]
      rw [ambient_native_move D M n ha]
      congr 1
      omega

/-- The selected physical ambient matrix is exactly the normalized native
minor at the supplied probe rescaling. This is an entry identity, without
pivot admission, period bounds, or a determinant hypothesis. -/
theorem armHigherBorderedAmbient_physical {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z y : K) (hSupport : armHigherStructuredSupport D)
    (hy : (p : K) ^ (armHigherOrder D + 1) * y = (p : K) ^ Q.probeDegree * z)
    (i j : Fin (armNativeFrame D M n deleted (0 : ℚ)).n) :
    armHigherBorderedAmbient D M n p Q z
      ((armHigherNativePhysicalLabels D M n deleted true).getD i.val 0)
      ((armHigherNativePhysicalLabels D M n deleted false).getD j.val 0) =
      (armNativeFrame D M n deleted y).normA (p : K) (armHigherOrder D) i j := by
  let F₀ := armNativeFrame D M n deleted (0 : ℚ)
  let F := armNativeFrame D M n deleted y
  let t := F₀.xs i
  let u := F₀.ys j
  have ht : 0 ≤ t := lownerCellRows_nonneg _ _ _ _ _ i
  have hu : 0 ≤ u := lownerCellCols_nonneg _ _ _ _ _ j
  have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
  have hun : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu
  have ht' : F.xs i = t := rfl
  have hu' : F.ys j = u := rfl
  have hd (a : ℕ) : F.d (a : ℤ) = y +
      (translatedLownerPhysicalPrefix (armHigherBorderedSource D)
        (armHigherBorderedParams D M n) 0 true a : K) := by
    have hh := translatedLownerPhysical_d (armHigherBorderedSource D)
      (armHigherBorderedParams D M n) 0 y a
    rw [ambient_native_frame_zero] at hh
    exact hh
  have hf (a b : ℕ) : F.f (b : ℤ) - F.f (a : ℤ) =
      ((translatedLownerPhysicalPrefix (armHigherBorderedSource D)
        (armHigherBorderedParams D M n) 0 false b -
        translatedLownerPhysicalPrefix (armHigherBorderedSource D)
          (armHigherBorderedParams D M n) 0 false a : ℚ) : K) := by
    have hh := translatedLownerPhysical_f_sub (armHigherBorderedSource D)
      (armHigherBorderedParams D M n) 0 y a b
    rw [ambient_native_frame_zero] at hh
    exact hh
  rw [armHigherNativePhysicalLabels_get, armHigherNativePhysicalLabels_get]
  change armHigherBorderedAmbient D M n p Q z
    (t.toNat + armModeMoveAt M n 1) (u.toNat + armModeMoveAt M n 1) =
      F.normA (p : K) (armHigherOrder D) i j
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport]
  by_cases htu : t = u
  · have hn : t.toNat + armModeMoveAt M n 1 = u.toNat + armModeMoveAt M n 1 := by rw [htu]
    rw [if_pos hn, armHigherNativePrefix_physical_bridge]
    change _ = (p : K) ^ (armHigherOrder D + 1) * F.lowner i j
    rw [CauchyFrame.lowner_apply_diag _ _ _ (ht'.trans (htu.trans hu'.symm)), ht', ← htn, hd]
    simp only [Int.toNat_natCast]
    rw [mul_add, hy]
    ring
  · have hn : t.toNat + armModeMoveAt M n 1 ≠ u.toNat + armModeMoveAt M n 1 := by omega
    rw [if_neg hn, armHigherNativePrefix_physical_bridge, armHigherNativePrefix_physical_bridge]
    change _ = (p : K) ^ (armHigherOrder D + 1) * F.lowner i j
    have hne : F.xs i ≠ F.ys j := by rwa [ht', hu']
    rw [CauchyFrame.lowner_apply_ne _ _ _ hne, ht', hu', ← htn, ← hun, hf]
    simp only [Int.toNat_natCast, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Nat.cast_add,
      Int.cast_sub, Int.cast_natCast, Rat.cast_add, add_sub_add_right_eq_sub]
    ring

/-- Native physical determinant identity, with all deleted indices retained. -/
theorem armHigherBordered_physical_det {K : Type*} [Field K] [CharZero K]
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) (deleted : List ℕ)
    (p : ℕ) (Q : ArmHigherPivotShape) (z y : K) (hSupport : armHigherStructuredSupport D)
    (hy : (p : K) ^ (armHigherOrder D + 1) * y = (p : K) ^ Q.probeDegree * z) :
    (translatedLownerPivotBlock (armHigherBorderedAmbient D M n p Q z)
      (armHigherNativePhysicalLabels D M n deleted true)
      (armHigherNativePhysicalLabels D M n deleted false)).det =
      ((armNativeFrame D M n deleted y).normA (p : K) (armHigherOrder D)).det := by
  let e : Fin (armHigherNativePhysicalLabels D M n deleted true).length ≃
      Fin (armNativeFrame D M n deleted y).n :=
    finCongr (armHigherNativePhysicalLabels_length D M n deleted true)
  have hm : translatedLownerPivotBlock (armHigherBorderedAmbient D M n p Q z)
      (armHigherNativePhysicalLabels D M n deleted true)
      (armHigherNativePhysicalLabels D M n deleted false) =
      ((armNativeFrame D M n deleted y).normA (p : K) (armHigherOrder D)).submatrix e e := by
    ext i j
    exact armHigherBorderedAmbient_physical D M n deleted p Q z y hSupport hy (e i) (e j)
  rw [hm]
  exact Matrix.det_submatrix_equiv_self e _

/-- The actual native valuation comparison, including the physical coordinate
bridge and inverse-prime-power probe transfer. The normalization is −h*N. -/
theorem armHigherBordered_native_bound (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n : ℕ) (deleted : List ℕ) (p : ℕ) [Fact p.Prime] (Q : ArmHigherPivotShape)
    (hSupport : armHigherStructuredSupport D) (he : Q.probeDegree ≤ 1)
    (hpivot : (armHigherBorderedPivotLabels M n p Q false).length =
      (armHigherBorderedPivotLabels M n p Q true).length)
    (hu : GaussField.gaussVal p Unit
      (armHigherBorderedPivotMatrix D M n p Q (betaGaussX p)).det = 0) :
    ((-(((armHigherOrder D + 1) * (armNativeFrame D M n deleted (0 : ℚ)).n : ℕ) : ℤ)) : WithTop ℤ) +
      GaussField.gaussVal p Unit
        (armHigherBorderedMatrix D M n deleted p Q (betaGaussX p)).det ≤
      armNativeValuation D M n deleted p := by
  let K := GaussField.GaussK p Unit
  let b := armHigherOrder D + 1 - Q.probeDegree
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hP : GaussField.gaussVal p Unit (p : K) = 1 := by
    rw [(gaussVal_padicVal p Unit).nat p hp.pos, Nat.Prime.multiplicity_self]
    rfl
  have hsplit : armHigherOrder D + 1 = b + Q.probeDegree := by dsimp [b]; omega
  have hy : (p : K) ^ (armHigherOrder D + 1) * (betaGaussX p / (p : K)^b) =
      (p : K)^Q.probeDegree * betaGaussX p := by
    rw [hsplit, pow_add]
    field_simp
    <;> ring
  have h := armHigherBordered_native_compare (GaussField.gaussVal p Unit) D M n deleted p Q
    (betaGaussX p) b hp (gaussVal_padicVal p Unit) hP
    (translatedLownerGaussProbe_beta p) hpivot hu
    (armHigherBordered_physical_det D M n deleted p Q (betaGaussX p) _ hSupport hy)
  simpa only [armNativeValuation, dif_pos hp] using h

#print axioms armHigherBordered_physical_det
#print axioms armHigherBordered_native_bound

#print axioms armHigherNativePrefix_physical_bridge
#print axioms armHigherBorderedAmbient_physical

/-- A two-digit divided difference loses no accuracy along a unit divisor. -/
private theorem ambient_divided_digits {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (p a b a₀ b₀ a₁ b₁ d : K)
    (hd : v d = 0) (ha : (2 : WithTop ℤ) ≤ v (a - a₀ - p * a₁))
    (hb : (2 : WithTop ℤ) ≤ v (b - b₀ - p * b₁)) :
    (2 : WithTop ℤ) ≤ v ((b - a) / d - (b₀ - a₀) / d - p * ((b₁ - a₁) / d)) := by
  have he : (b - a) / d - (b₀ - a₀) / d - p * ((b₁ - a₁) / d) =
      ((b - b₀ - p * b₁) - (a - a₀ - p * a₁)) / d := by ring
  rw [he, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hd, neg_zero, add_zero]
  exact (le_min hb ha).trans (v.map_sub _ _)

/-- The ambient two-digit corollary at one residue, directly from the
value and derivative nativePrefixFun estimates. Period-unit hypotheses are local. -/
theorem armHigherNativeAmbient_digits_of_prefix {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (I : ArmHigherResidueCell)
    (z : K) (ω i j : ℕ) (hSupport : armHigherStructuredSupport D)
    (he : Q.probeDegree ≤ 1) (hp : (p : K) ≠ 0)
    (hd : i ≠ j → v ((j : K) - i) = 0)
    (hPrefix : ∀ r ∈ [i, j], ∀ derivative : Bool,
      (2 : WithTop ℤ) ≤ v
        ((p : K) ^ (armHigherOrder D + if derivative then 1 else 0) *
          (armHigherNativePrefix D M n derivative (r * p + ω) : K) -
          (armHigherPrefixDigit D M u x (armHigherCellMid I) r false derivative : K) -
          (p : K) * (armHigherPrefixDigit D M u x (armHigherCellMid I) r true derivative : K))) :
    (2 : WithTop ℤ) ≤ v
      (armHigherBorderedAmbient D M n p Q z (i * p + ω) (j * p + ω) -
        (armHigherPivotEntry D M u x Q I false i j).eval₂ (algebraMap ℚ K) z -
        (p : K) * (armHigherPivotEntry D M u x Q I true i j).eval₂ (algebraMap ℚ K) z) := by
  rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    have h := hPrefix i (by simp) true
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with he | he
    · convert h using 1 <;> simp [armHigherPivotEntry, he] <;> ring
    · convert h using 1 <;> simp [armHigherPivotEntry, he] <;> ring
  · have hn : i * p + ω ≠ j * p + ω := by
      intro h
      have hmul : i * p = j * p := Nat.add_right_cancel h
      have hp0 : p ≠ 0 := by intro h; simp [h] at hp
      exact hij (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp0) hmul)
    rw [if_neg hn]
    have hden := hd hij
    have hd0 : (j : K) - i ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hden
      exact WithTop.top_ne_coe hden
    have hbase := ambient_divided_digits v (p : K)
      ((p : K) ^ armHigherOrder D * (armHigherNativePrefix D M n false (i * p + ω) : K))
      ((p : K) ^ armHigherOrder D * (armHigherNativePrefix D M n false (j * p + ω) : K))
      (armHigherPrefixDigit D M u x (armHigherCellMid I) i false false : K)
      (armHigherPrefixDigit D M u x (armHigherCellMid I) j false false : K)
      (armHigherPrefixDigit D M u x (armHigherCellMid I) i true false : K)
      (armHigherPrefixDigit D M u x (armHigherCellMid I) j true false : K)
      ((j : K) - i) hden
      (by simpa using hPrefix i (by simp) false)
      (by simpa using hPrefix j (by simp) false)
    have hform : (p : K) ^ (armHigherOrder D + 1) *
        (((armHigherNativePrefix D M n false (j * p + ω) -
          armHigherNativePrefix D M n false (i * p + ω)) /
          ((↑(j * p + ω) : ℚ) - ↑(i * p + ω)) : ℚ) : K) =
        ((p : K) ^ armHigherOrder D * (armHigherNativePrefix D M n false (j * p + ω) : K) -
          (p : K) ^ armHigherOrder D * (armHigherNativePrefix D M n false (i * p + ω) : K)) /
          ((j : K) - i) := by
      push_cast
      have hd' : (j : K) * p + ω - ((i : K) * p + ω) = (p : K) * ((j : K) - i) := by ring
      rw [hd', pow_succ]
      field_simp
      <;> ring
    rw [hform]
    simpa [armHigherPivotEntry, hij, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast] using hbase

theorem armHigherNativeAmbient_digits (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSupport : armHigherStructuredSupport D) (B : ℕ)
    (hPrefix : ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p % armConductor D
      let x : ℚ := (p : ℚ) / n
      0 < n → L * n < (p : ℝ) ^ 2 → p ≤ n * armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ (deleted : List ℕ) (I : ArmHigherResidueCell) (ω j : ℕ),
        I ∈ armHigherResidueCells D M u x → ω < p →
        (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted →
        I.lo < (ω : ℚ) / n → (ω : ℚ) / n < I.hi →
        j * p + ω ≤ armModeMoveAt M n 1 + n + 2 * armModeSuffixAt M n + B * p →
        ∀ derivative : Bool,
          (2 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
            ((p : GaussField.GaussK p Unit) ^ (armHigherOrder D + if derivative then 1 else 0) *
                (armHigherNativePrefix D M n derivative (j * p + ω) : GaussField.GaussK p Unit) -
              (armHigherPrefixDigit D M u x (armHigherCellMid I) j false derivative : GaussField.GaussK p Unit) -
                (p : GaussField.GaussK p Unit) *
                  (armHigherPrefixDigit D M u x (armHigherCellMid I) j true derivative : GaussField.GaussK p Unit))) :
    ∃ L : ℝ, 0 < L ∧ ∀ (offset k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      let u := p % armConductor D
      let x : ℚ := (p : ℚ) / n
      0 < n → L * n < (p : ℝ) ^ 2 → p ≤ n * armModePrimeEnd D M →
      p ∉ armConductorPrimes D → p ∉ armHigherBad D M offset n →
      ∀ (deleted : List ℕ) (Q : ArmHigherPivotShape),
        Q.principalPeriods + Q.alternatingPeriods ≤ B → Q.probeDegree ≤ 1 →
        armHigherPivotAdmitted D M u x Q →
        ∀ (I : ArmHigherResidueCell) (ω i j : ℕ),
          I ∈ armHigherResidueCells D M u x → ω < p →
          (ω : ℤ) ∉ armHigherPivotBadResidues D M n p deleted →
          I.lo < (ω : ℚ) / n → (ω : ℚ) / n < I.hi → i < p → j < p →
          i * p + ω ≤ armModeMoveAt M n 1 + n + 2 * armModeSuffixAt M n + B * p →
          j * p + ω ≤ armModeMoveAt M n 1 + n + 2 * armModeSuffixAt M n + B * p →
          (2 : WithTop ℤ) ≤ GaussField.gaussVal p Unit
            (armHigherBorderedAmbient D M n p Q (betaGaussX p) (i * p + ω) (j * p + ω) -
              (armHigherPivotEntry D M u x Q I false i j).eval₂
                (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p) -
              (p : GaussField.GaussK p Unit) *
                (armHigherPivotEntry D M u x Q I true i j).eval₂
                  (algebraMap ℚ (GaussField.GaussK p Unit)) (betaGaussX p)) := by
  obtain ⟨L, hL, hPrefix⟩ := hPrefix
  refine ⟨L, hL, ?_⟩
  intro offset k p inst
  dsimp only
  intro hn hLarge hEnd hConductor hBad deleted Q hB he hAdmit I ω i j hI hω hGood hlo hhi hi hj hSpanI hSpanJ
  have hp : p.Prime := Fact.out
  apply armHigherNativeAmbient_digits_of_prefix (GaussField.gaussVal p Unit) D M
    (armScale D k) p (p % armConductor D) ((p : ℚ) / armScale D k) Q I
    (betaGaussX p) ω i j hSupport he (Nat.cast_ne_zero.mpr hp.ne_zero)
  · intro hij
    have hz : ¬ (p : ℤ) ∣ (j : ℤ) - i := by
      intro hd
      have habs : ((j : ℤ) - i).natAbs < p := by
        apply Int.ofNat_lt.mp
        rcases le_total (i : ℤ) j with hij | hji
        · rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hij)]
          omega
        · rw [Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr hji)]
          omega
      have heq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using habs)
      have hji : j = i := by exact_mod_cast sub_eq_zero.mp heq
      exact hij hji.symm
    simpa only [Int.cast_sub, Int.cast_natCast] using
      translatedLownerInt_unit (gaussVal_padicVal p Unit) hz
  · intro r hr derivative
    have hspan : r * p + ω ≤ armModeMoveAt M (armScale D k) 1 + armScale D k +
        2 * armModeSuffixAt M (armScale D k) + B * p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption
    exact hPrefix offset k p hn hLarge hEnd hConductor hBad deleted I ω r
      hI hω hGood hlo hhi hspan derivative

#print axioms armHigherNativeAmbient_digits


#print axioms armHigherBordered_unitMove
#print axioms armHigherBorderedAmbient_prefix
#print axioms armHigherNativeAmbient_digits_of_prefix

/-- Integral normalized native prefixes give an integral actual ambient
entry whenever the nonzero node divisor has valuation at most one. This
works at every residue, with no ideal first-digit assertion. -/
theorem armHigherAmbient_integral_of_native_prefix {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (Q : ArmHigherPivotShape) (z : K) (w t : ℕ)
    (hSupport : armHigherStructuredSupport D) (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (hz : 0 ≤ v z)
    (hSpan : ((t : ℤ)-(w : ℤ)).natAbs < p^2)
    (hPrefix : ∀ r ∈ [w,t], ∀ derivative : Bool,
      0 ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative r : K))) :
    0 ≤ v (armHigherBorderedAmbient D M n p Q z w t) := by
  by_cases hwt : w = t
  · rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport, if_pos hwt]
    have hd : 0 ≤ v ((p : K)^(armHigherOrder D+1) *
        (armHigherNativePrefix D M n true w : K)) := by
      simpa only [Bool.true_eq,ite_true] using hPrefix w (by simp) true
    have he : 0 ≤ v ((p : K)^Q.probeDegree*z) := by
      rw [AddValuation.map_mul,AddValuation.map_pow,hP]
      exact add_nonneg (nsmul_nonneg (by decide) _) hz
    exact (le_min hd he).trans (v.map_add _ _)
  · let U : K := (p : K)^armHigherOrder D * (armHigherNativePrefix D M n false t : K) -
      (p : K)^armHigherOrder D * (armHigherNativePrefix D M n false w : K)
    have hU : 0 ≤ v U := by
      have hw := hPrefix w (by simp) false
      have ht := hPrefix t (by simp) false
      simp only [Bool.false_eq_true,ite_false,add_zero] at hw ht
      exact (le_min ht hw).trans (v.map_sub _ _)
    have hform : armHigherBorderedAmbient D M n p Q z w t =
        (p : K)*U/((t : K)-(w : K)) := by
      rw [armHigherBorderedAmbient_prefix D M n p Q z hSupport,if_neg hwt]
      dsimp only [U]
      push_cast
      rw [pow_succ]
      ring
    have hneZ : (w : ℤ) ≠ (t : ℤ) := by exact_mod_cast hwt
    have hval := translatedLownerInt_sub_val hp hpv hneZ hSpan
    have hden : v ((t : K)-(w : K)) =
        if (w : ℤ) % p = (t : ℤ) % p then 1 else 0 := by
      simpa only [Int.cast_sub,Int.cast_natCast,apply_ite,Nat.cast_one,Nat.cast_zero] using hval
    rw [hform,div_eq_mul_inv,AddValuation.map_mul,AddValuation.map_mul,hP,
      AddValuation.map_inv,hden]
    split_ifs
    · cases hv : v U with
      | top => simp [hv]
      | coe a =>
        rw [hv] at hU
        change (0 : WithTop ℤ) ≤ 1 + (a : WithTop ℤ) + -(1 : WithTop ℤ)
        change ((0 : ℤ) : WithTop ℤ) ≤ ((1+a+ -1 : ℤ) : WithTop ℤ)
        have ha : 0 ≤ a := by exact_mod_cast hU
        exact_mod_cast (show (0 : ℤ) ≤ 1+a+ -1 by omega)
    · simp only [neg_zero,add_zero]
      exact add_nonneg (by decide) hU

/-- An all-residue normalized-integrality packet covers every ambient entry
in B complete periods. Its node bounds discharge the divisor estimate. -/
theorem armHigherAmbient_integral_in_periods {K : Type*} [Field K] [CharZero K]
    (v : AddValuation K (WithTop ℤ)) (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p B : ℕ) (Q : ArmHigherPivotShape) (z : K)
    (hSupport : armHigherStructuredSupport D) (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (hz : 0 ≤ v z) (hB : B ≤ p)
    (hPrefix : ∀ r < B, ∀ ω < p, ∀ derivative : Bool,
      0 ≤ v ((p : K)^(armHigherOrder D+if derivative then 1 else 0) *
        (armHigherNativePrefix D M n derivative (r*p+ω) : K)))
    (w t : ℕ) (hw : w < B*p) (ht : t < B*p) :
    0 ≤ v (armHigherBorderedAmbient D M n p Q z w t) := by
  have hBp : B*p ≤ p^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right p hB
  have hw2 : w < p^2 := hw.trans_le hBp
  have ht2 : t < p^2 := ht.trans_le hBp
  have hSpan : ((t : ℤ)-(w : ℤ)).natAbs < p^2 := by
    apply Int.ofNat_lt.mp
    rcases le_total (w : ℤ) t with hle | hle
    · rw [Int.natAbs_of_nonneg (sub_nonneg.mpr hle)]
      omega
    · rw [Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr hle)]
      omega
  apply armHigherAmbient_integral_of_native_prefix v D M n p Q z w t hSupport hp hpv hP hz hSpan
  intro r hr derivative
  have hrB : r < B*p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> assumption
  have hrdiv : r/p < B := (Nat.div_lt_iff_lt_mul hp.pos).mpr hrB
  have hrepr : r/p*p+r%p = r := by
    have hh := Nat.mod_add_div r p
    nlinarith only [hh]
  have h := hPrefix (r/p) hrdiv (r%p) (Nat.mod_lt _ hp.pos) derivative
  rwa [hrepr] at h

#print axioms armHigherAmbient_integral_of_native_prefix
#print axioms armHigherAmbient_integral_in_periods


end CatalanCore.Uniform.Content.Generic.UR
