module

public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSupport

@[expose] public section

/-! The all-prime entry debit from RowLownerLambdaMaster, for the chart-free native
frame and the same physical height used by ArmBulkBound. -/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset Matrix HOL GaussField
private def armC04Debit (n : ℕ) : WithTop ℤ :=
  ((-(n : ℤ) : ℤ) : WithTop ℤ)

private theorem armC04Debit_nonpos (n : ℕ) : armC04Debit n ≤ 0 :=
  WithTop.coe_le_coe.mpr (neg_nonpos.mpr (Int.natCast_nonneg _))

private theorem armC04Debit_add (m n : ℕ) : armC04Debit m + armC04Debit n = armC04Debit (m + n) := by
  unfold armC04Debit
  rw [← WithTop.coe_add, Nat.cast_add, neg_add]

private theorem arm_c04_list_sum_lower {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (L : List K) (b : WithTop ℤ) (hb : b ≤ 0) (hL : ∀ x ∈ L, b ≤ v x) :
    b ≤ v L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact (le_min (hL x (List.mem_cons_self ..))
      (ih (fun y hy => hL y (List.mem_cons_of_mem x hy)))).trans (v.map_add _ _)

private theorem arm_c04_row_label_bounds {r m : ℕ} {I : List ℕ} {x : ℤ}
    (hx : x ∈ rowSet r m I) : 0 ≤ x ∧ x ≤ (r + 2 * m : ℕ) := by
  simp only [rowSet, coreSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hx
  rcases hx with ⟨i, ⟨hi, _⟩, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega

private theorem arm_c04_col_label_bounds {r m : ℕ} {I : List ℕ} {x : ℤ}
    (hx : x ∈ colSet r m I) : 0 ≤ x ∧ x ≤ (r + 2 * m : ℕ) := by
  simp only [colSet, coreSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at hx
  rcases hx with ⟨i, ⟨hi, _⟩, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega

open GaussField in
private theorem arm_c04_gauss_rat_eq (p : ℕ) [Fact p.Prime] (a : ℚ) (ha : a ≠ 0) :
    gaussVal p Unit (a : GaussK p Unit) = (padicValRat p a : WithTop ℤ) := by
  simpa [betaGaussRat] using betaGaussRat_valuation p a ha

open GaussField in
private theorem arm_c04_gauss_rat_lower (p B : ℕ) [Fact p.Prime] (a : ℚ) (ha : a.den ≤ B) :
    armC04Debit (p.log B) ≤ gaussVal p Unit (a : GaussK p Unit) := by
  by_cases hz : a = 0
  · simp [hz]
  rw [arm_c04_gauss_rat_eq p a hz, armC04Debit, WithTop.coe_le_coe]
  have hD := (multiplicity_le_nat_log (p := p) a.den).trans (Nat.log_mono_right ha)
  change -(p.log B : ℤ) ≤ padicValInt p a.num - (multiplicity p a.den : ℤ)
  have hD' : (multiplicity p a.den : ℤ) ≤ p.log B := by exact_mod_cast hD
  have hnum : 0 ≤ (padicValInt p a.num : ℤ) := by positivity
  omega

open GaussField in
private theorem arm_c04_gauss_rat_shift_upper (p B : ℕ) [Fact p.Prime] (a : ℚ) (k : ℕ)
    (h : a.num.natAbs + a.den * k ≤ B) :
    ((k : GaussK p Unit) + (a : GaussK p Unit)) = 0 ∨
      gaussVal p Unit ((k : GaussK p Unit) + (a : GaussK p Unit)) ≤ (p.log B : ℕ) := by
  have hcast : (k : GaussK p Unit) + (a : GaussK p Unit) =
      (((k : ℚ) + a : ℚ) : GaussK p Unit) := by push_cast; rfl
  rw [hcast]
  by_cases hz : (k : ℚ) + a = 0
  · left
    simp [hz]
  right
  rw [arm_c04_gauss_rat_eq p _ hz]
  let z : ℤ := a.num + (a.den : ℤ) * k
  have hzrep : (a.den : ℚ) * ((k : ℚ) + a) = z := by
    have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have hq : ((a.num : ℤ) : ℚ) / (a.den : ℚ) = a := Rat.num_div_den a
    have hda := (div_eq_iff hd).mp hq
    push_cast [z]
    nlinarith only [hda]
  have hNum : z.natAbs ≤ B := by
    calc
      z.natAbs ≤ a.num.natAbs + ((a.den : ℤ) * k).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs + a.den * k := by rw [Int.natAbs_mul]; simp
      _ ≤ B := h
  have hpz := (multiplicity_le_nat_log (p := p) z.natAbs).trans (Nat.log_mono_right hNum)
  have hval := padicValRat.mul (p := p) (show (a.den : ℚ) ≠ 0 by exact_mod_cast a.den_ne_zero) hz
  rw [hzrep, padicValRat.of_nat, padicValRat.of_int, padicValInt] at hval
  rw [← WithTop.coe_natCast, WithTop.coe_le_coe]
  have hZ : (multiplicity p z.natAbs : ℤ) ≤ p.log B := by exact_mod_cast hpz
  have hDen : (0 : ℤ) ≤ multiplicity p a.den := Int.natCast_nonneg _
  omega

open GaussField in
private theorem arm_c04_gauss_int_upper (p B : ℕ) [Fact p.Prime] (z : ℤ) (hz : z ≠ 0)
    (hzB : z.natAbs ≤ B) :
    gaussVal p Unit (z : GaussK p Unit) ≤ (p.log B : ℕ) := by
  rw [← Rat.cast_intCast, arm_c04_gauss_rat_eq p _ (by exact_mod_cast hz),
    padicValRat.of_int, padicValInt]
  exact_mod_cast (multiplicity_le_nat_log (p := p) z.natAbs).trans (Nat.log_mono_right hzB)

open GaussField in
private theorem arm_c04_gauss_nat_nonneg (p n : ℕ) [Fact p.Prime] :
    0 ≤ gaussVal p Unit (n : GaussK p Unit) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← Rat.cast_natCast, arm_c04_gauss_rat_eq p _ (by exact_mod_cast hn), padicValRat.of_nat]
  exact_mod_cast Nat.zero_le (multiplicity p n)

open GaussField in
private theorem arm_c04_gauss_neg_inv_charge (p B : ℕ) [Fact p.Prime] (u : GaussK p Unit)
    (h : u = 0 ∨ gaussVal p Unit u ≤ (p.log B : ℕ)) (k : ℕ) :
    armC04Debit (k * p.log B) ≤ gaussVal p Unit ((u ^ k)⁻¹) :=
  HOL.v_inv_pow_ge h k

open GaussField in
private theorem arm_c04_det_entry_charge (p : ℕ) [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (GaussK p Unit)) (b : ℕ)
    (hb : ∀ i j, armC04Debit b ≤ gaussVal p Unit (M i j)) :
    armC04Debit (b * n) ≤ gaussVal p Unit M.det := by
  let v := gaussVal p Unit
  let u : GaussK p Unit := (p : GaussK p Unit) ^ b
  have hp : v (p : GaussK p Unit) = 1 := by
    change gaussVal p Unit (p : GaussK p Unit) = 1
    rw [← Rat.cast_natCast, arm_c04_gauss_rat_eq p _ (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero), padicValRat.of_nat]
    simp [Nat.Prime.multiplicity_self]
  have hu : v u = (b : ℕ) := by
    simp [v, u, AddValuation.map_pow, hp]
  have hI : ∀ i j, 0 ≤ v ((u • M) i j) := by
    intro i j
    change 0 ≤ v (u * M i j)
    rw [AddValuation.map_mul, hu]
    have hz : ((b : ℕ) : WithTop ℤ) + armC04Debit b = 0 := by
      change ((b : ℤ) : WithTop ℤ) + ((-(b : ℤ) : ℤ) : WithTop ℤ) = 0
      rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    exact hz.ge.trans (add_le_add le_rfl (hb i j))
  have ht := HOL.v_det_nonneg (v := v) (u • M) hI
  rw [Matrix.det_smul, AddValuation.map_mul, AddValuation.map_pow, hu, Fintype.card_fin] at ht
  have he : n • (b : WithTop ℤ) = ((b * n : ℕ) : WithTop ℤ) := by
    calc
      _ = n • (b • (1 : WithTop ℤ)) := by rw [nsmul_one]
      _ = _ := by rw [smul_smul, nsmul_one, mul_comm]
  rw [he] at ht
  exact HOL.neg_le_of_nonneg_add ht

private def armC04Depth (D : TranslatedArmDesign) : ℕ :=
  (D.collectedTerms.map fun t => t.2.1).foldr max 0

private theorem armC04Depth_le (D : TranslatedArmDesign) {t : ℚ × ℕ × ℚ}
    (ht : t ∈ D.collectedTerms) : t.2.1 ≤ armC04Depth D :=
  HOL.le_foldr_max (List.mem_map.mpr ⟨t, ht, rfl⟩)

private theorem armOffset_finset (D : TranslatedArmDesign) (M : TranslatedArmMode) (n : ℕ) :
    armModeOffsetAt D M n =
      (D.collectedTerms.map fun (s, h, c) =>
        (h : ℚ) * c * (∑ j ∈ range (armModeMoveAt M n s), ((s + (j : ℚ)) ^ (h+1))⁻¹)).sum := by
  unfold armModeOffsetAt
  congr 1
  apply List.map_congr_left
  rintro ⟨s, h, c⟩ _
  change (h : ℚ) * c * (((List.range (armModeMoveAt M n s)).flatMap
    (pure ∘ (fun j : ℕ => (j : ℚ)))).map (fun j => ((s + j) ^ (h + 1))⁻¹)).sum =
    (h : ℚ) * c * (∑ j ∈ range (armModeMoveAt M n s), ((s + (j : ℚ)) ^ (h + 1))⁻¹)
  rw [List.flatMap_pure_eq_map, List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

private theorem armC04Entries (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) [Fact p.Prime] (hn : 0 < n) (deleted : List ℕ) :
    let F := armNativeFrame D M n deleted (betaGaussX p)
    let B := armModePrimeEnd D M * n
    ∀ a b, armC04Debit ((armC04Depth D + 2) * p.log B) ≤
      gaussVal p Unit (F.lowner a b) := by
  dsimp only
  let last := n + 2 * armModeSuffixAt M n
  let B := armModePrimeEnd D M * n
  let L := p.log B
  let J := armC04Depth D
  let v := gaussVal p Unit
  let K := GaussK p Unit
  let data : RatData K := RatData.ofTerms (armModeTermsAt D M n)
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let e := armModeOffsetAt D M n
  let debit (q : ℕ) : WithTop ℤ := armC04Debit (q * L)
  have hnon (q : ℕ) : debit q ≤ 0 := armC04Debit_nonpos _
  have hadd (a b : ℕ) : debit a + debit b = debit (a + b) := by
    change armC04Debit (a * L) + armC04Debit (b * L) = armC04Debit ((a + b) * L)
    rw [armC04Debit_add, add_mul]
  have hmono {a b : ℕ} (h : a ≤ b) : debit b ≤ debit a := by
    dsimp [debit, armC04Debit]
    apply WithTop.coe_le_coe.mpr
    apply neg_le_neg
    exact_mod_cast Nat.mul_le_mul_right L h
  have hlast : last ≤ B := armModeLast_bound D M n
  have hterm (t : ℚ × ℕ × ℚ) (k d : ℕ) (ht : t ∈ D.collectedTerms)
      (hk : k ≤ armModeMoveAt M n t.1 + last) :
      debit (d + 1) ≤ v ((t.2.2 : K) * (((k : K) + (t.1 : K)) ^ d)⁻¹) := by
    obtain ⟨hc, hs⟩ := armModeHeight_bounds D M n hn t ht
    have hs' : t.1.num.natAbs + t.1.den * k ≤ B :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _).trans hs
    have hp := arm_c04_gauss_neg_inv_charge p B _ (arm_c04_gauss_rat_shift_upper p B t.1 k hs') d
    have hq := arm_c04_gauss_rat_lower p B t.2.2 hc
    rw [AddValuation.map_mul, add_comm d 1, ← hadd 1 d]
    exact add_le_add (by simpa [debit, L] using hq) hp
  have hr (k : ℕ) (hk : k ≤ last) : debit (J + 1) ≤ v (data.r (k : K)) := by
    dsimp [data, RatData.r, RatData.ofTerms, armModeTermsAt]
    simp only [List.map_map, Polynomial.eval_zero, add_zero]
    apply arm_c04_list_sum_lower v _ _ (hnon _)
    rintro _ hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    apply (hmono (Nat.add_le_add_right (armC04Depth_le D ht) 1)).trans
    simpa [Nat.cast_add, Rat.cast_add, Rat.cast_natCast, add_assoc, add_left_comm, add_comm]
      using hterm t (k + armModeMoveAt M n t.1) t.2.1 ht (by omega)
  have hdr (k : ℕ) (hk : k ≤ last) : debit (J + 2) ≤ v (data.dr (k : K)) := by
    dsimp [data, RatData.dr, RatData.ofTerms, armModeTermsAt]
    simp only [List.map_map, Polynomial.derivative_zero, Polynomial.eval_zero, add_zero]
    apply arm_c04_list_sum_lower v _ _ (hnon _)
    rintro _ hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    apply (hmono (Nat.add_le_add_right (armC04Depth_le D ht) 2)).trans
    have h' := hterm t (k + armModeMoveAt M n t.1) (t.2.1 + 1) ht (by omega)
    have hm := arm_c04_gauss_nat_nonneg p t.2.1
    have mulForm : ∀ (a b c : K), -(a * b) * c = -(a * (b * c)) := by
      intro a b c
      ring
    simp only [Function.comp_apply]
    rw [mulForm, AddValuation.map_neg, AddValuation.map_mul]
    have hh : debit (t.2.1 + 2) ≤
        v ((t.2.2 : K) * (((k : K) + ((t.1 + (armModeMoveAt M n t.1 : ℚ)) : K)) ^
          (t.2.1 + 1))⁻¹) := by
      simpa [Nat.cast_add, Rat.cast_add, Rat.cast_natCast, add_assoc, add_left_comm, add_comm]
        using h'
    simpa only [zero_add, Rat.cast_add, Rat.cast_natCast] using add_le_add hm hh
  have hE : debit (J + 2) ≤ v (e : K) := by
    change debit (J + 2) ≤ v (algebraMap ℚ K (armModeOffsetAt D M n))
    rw [armOffset_finset]
    simp only [map_list_sum, List.map_map]
    apply arm_c04_list_sum_lower v _ _ (hnon _)
    rintro _ hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rcases t with ⟨s, d, c⟩
    simp only [Function.comp_apply, map_mul, map_sum, map_inv₀, map_pow, map_add, map_natCast,
      map_ratCast]
    rw [mul_assoc, Finset.mul_sum, AddValuation.map_mul]
    have hN := arm_c04_gauss_nat_nonneg p d
    have hh : debit (J + 2) ≤
        v (∑ k ∈ range (armModeMoveAt M n s),
          (c : K) * (((s : K) + (k : K)) ^ (d + 1))⁻¹) := by
      apply AddValuation.map_le_sum
      intro k hk
      apply (hmono (Nat.add_le_add_right (armC04Depth_le D ht) 2)).trans
      simpa only [add_comm (k : K) (s : K)] using hterm (s, d, c) k (d + 1) ht (by
        change k ≤ armModeMoveAt M n s + last
        have hk' := Finset.mem_range.mp hk
        omega)
    have hRat (q : ℚ) : algebraMap ℚ K q = (q : K) := by
      simpa using (map_ratCast (algebraMap ℚ K) q)
    simpa only [zero_add, hRat] using add_le_add hN hh
  have hf (z : ℤ) (hz : z.toNat ≤ last) : debit (J + 1) ≤ v (F.f z) := by
    change debit (J + 1) ≤ v (∑ k ∈ range z.toNat, data.r (k : K))
    exact AddValuation.map_le_sum v (fun k hk => hr k ((Finset.mem_range.mp hk).le.trans hz))
  intro a b
  change debit (J + 2) ≤ v (F.lowner a b)
  have hrMem : F.xs a ∈ F.R := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have hcMem : F.ys b ∈ F.C := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  have hR : F.R = rowSet n (armModeSuffixAt M n) deleted := frameOfCell_R _ _ _ _ _
  have hC : F.C = colSet n (armModeSuffixAt M n) deleted := frameOfCell_C _ _ _ _ _
  rw [hR] at hrMem
  rw [hC] at hcMem
  obtain ⟨ha0, ha⟩ := arm_c04_row_label_bounds hrMem
  obtain ⟨hb0, hb⟩ := arm_c04_col_label_bounds hcMem
  have ha' : (F.xs a).toNat ≤ last := by omega
  have hb' : (F.ys b).toNat ≤ last := by omega
  by_cases heq : F.xs a = F.ys b
  · rw [F.lowner_apply_diag a b heq]
    have hd (z : ℤ) : F.d z = betaGaussX p - (e : K) +
        ∑ k ∈ range z.toNat, data.dr (k : K) := by
      simp only [F, armNativeFrame, frameOfCell,
        CauchyFrame.ofRat, RatData.diag, RatData.dsum, mul_one, sub_zero]
      rfl
    rw [hd]
    have hfree : debit (J + 2) ≤ v (betaGaussX p - (e : K)) :=
      v.map_le_sub ((hnon _).trans (betaGaussX_nonneg p)) hE
    have hsum : debit (J + 2) ≤ v (∑ k ∈ range (F.xs a).toNat, data.dr (k : K)) :=
      AddValuation.map_le_sum v (fun k hk => hdr k ((Finset.mem_range.mp hk).le.trans ha'))
    exact (le_min hfree hsum).trans (v.map_add _ _)
  · rw [F.lowner_apply_ne a b heq, AddValuation.map_mul]
    have hSpan : last ≤ B := hlast
    have haLast : F.xs a ≤ (last : ℤ) := ha
    have hbLast : F.ys b ≤ (last : ℤ) := hb
    have hd : (F.ys b - F.xs a).natAbs ≤ B := by omega
    have hk := arm_c04_gauss_neg_inv_charge p B ((F.ys b - F.xs a : ℤ) : K)
      (Or.inr (arm_c04_gauss_int_upper p B _ (sub_ne_zero.mpr (Ne.symm heq)) hd)) 1
    have hdiff : debit (J + 1) ≤ v (F.f (F.ys b) - F.f (F.xs a)) :=
      v.map_le_sub (hf _ hb') (hf _ ha')
    rw [show J + 2 = 1 + (J + 1) by omega, ← hadd]
    exact add_le_add (by simpa [debit, L] using hk) hdiff

theorem arm_native_entry_bound (D : TranslatedArmDesign) : ArmNativeEntryBound D := by
  intro M _ n p hp hn deleted _ _
  letI : Fact p.Prime := hp
  let F := armNativeFrame D M n deleted (betaGaussX p)
  let H := armModePrimeEnd D M
  let b := (armC04Depth D + 2) * p.log (H * n)
  have hSize : F.n ≤ H * n := by
    change (rowSet n (armModeSuffixAt M n) deleted).card ≤ _
    rw [rowSet_card]
    have hCore : (coreSet n deleted).card ≤ n := by
      unfold coreSet
      exact card_image_le.trans (card_filter_le _ _ |>.trans_eq (card_range _))
    exact (Nat.add_le_add_right hCore _).trans
      ((show n + armModeSuffixAt M n ≤ n + 2 * armModeSuffixAt M n by omega).trans
        (armModeLast_bound D M n))
  have hDet := arm_c04_det_entry_charge p F.lowner b
    (armC04Entries D M n p hn deleted)
  rw [armNativeValuation, dif_pos hp.out]
  apply le_trans _ hDet
  apply WithTop.coe_le_coe.mpr
  change -((armModeEntryOrder D * (H * n) * p.log (H * n) : ℕ) : ℤ) ≤
    -((b * F.n : ℕ) : ℤ)
  apply neg_le_neg
  norm_cast
  have hb : b * F.n ≤ b * (H * n) := Nat.mul_le_mul_left _ hSize
  calc
    b * F.n ≤ b * (H * n) := hb
    _ = armModeEntryOrder D * (H * n) * p.log (H * n) := by
      change (armC04Depth D + 2) * p.log (H * n) * (H * n) =
        (armC04Depth D + 2) * (H * n) * p.log (H * n)
      ring

#print axioms arm_native_entry_bound

/-- The signed public arm formula bounds the physical content along every declared
mode and paired-deletion schedule, conditional only on its bulk witness contract. -/
theorem arm_content (D : TranslatedArmDesign) (hD : D.Covers) (hBulk : ArmBulkBound D)
    {e : ClosedExpr} (he : armLambdaFormula D = some e)
    (mode : ℕ → TranslatedArmMode) (hMode : ∀ k, mode k ∈ D.modes)
    (deleted : ℕ → List ℕ)
    (hDel : ∀ k, (deleted (armScale D k)).length ≤ D.depth)
    (hNode : ∀ k t, t ∈ deleted (armScale D k) → t < armScale D k) :
    (e.eval : EReal) ≤ liminf (fun k : ℕ =>
      let n := armScale D k
      let M := mode k
      masterIntContent (armNativeValuation D M n (deleted n))
        (primeWindow (armModePrimeEnd D M : ℝ)⁻¹ n) 0 n) atTop :=
  arm_content_of_entry D hD (arm_native_entry_bound D) (arm_formula_support D hD) hBulk
    he mode hMode deleted hDel hNode

#print axioms arm_content

end CatalanCore.Uniform.Content.Generic.UR
