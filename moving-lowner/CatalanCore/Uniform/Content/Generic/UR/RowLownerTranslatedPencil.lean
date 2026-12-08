module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedData

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied

open CatalanCore.Uniform.Content.Generic.HOL Finset

/-- The rational unshifted-origin prefix for one physical node. -/
def translatedLownerPhysicalPrefix (S : CauchyScheme) (P : CauchyRankParams)
    (k : ℕ) (derivative : Bool) (t : ℕ) : ℚ :=
  let g := P.geometryAt k
  (S.terms.zipIdx.map fun (b, i) =>
    let j := b.2.1
    translatedLownerPrefix b.1 (if derivative then -(j : ℚ) * b.2.2 else b.2.2)
      (j + if derivative then 1 else 0) (t + P.move g.commonRank g.mode i : ℕ)).sum

private theorem prefix_nat (a c : ℚ) (j n : ℕ) :
    translatedLownerPrefix a c j n = ∑ m ∈ range n, c / ((m : ℚ) + a) ^ j := by
  unfold translatedLownerPrefix
  rw [if_pos (Int.natCast_nonneg n)]
  simp only [Int.toNat_natCast, bind_pure_comp]
  change (((List.range n).map fun m : ℕ => (m : ℚ)).map (fun m => c / (m + a) ^ j)).sum = _
  rw [List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

private theorem prefix_succ (a c : ℚ) (j n : ℕ) :
    translatedLownerPrefix a c j (n + 1 : ℕ) =
      translatedLownerPrefix a c j n + c / ((n : ℚ) + a) ^ j := by
  rw [prefix_nat, prefix_nat, sum_range_succ]

private theorem sum_mapped_add {α : Type*} (xs : List α) (f g : α → ℚ) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_mapped_neg {α : Type*} (xs : List α) (f : α → ℚ) :
    (xs.map fun a => -f a).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih, add_comm]

private theorem physicalPrefix_succ (S : CauchyScheme) (P : CauchyRankParams)
    (k t : ℕ) (derivative : Bool) :
    let g := P.geometryAt k
    let B : RatData ℚ := RatData.ofTerms (P.termsAt S g.commonRank g.mode)
    translatedLownerPhysicalPrefix S P k derivative (t + 1) =
      translatedLownerPhysicalPrefix S P k derivative t +
        if derivative then B.dr t else B.r t := by
  have hStep (a c : ℚ) (j m : ℕ) :
      translatedLownerPrefix a c j ((t : ℤ) + (1 : ℕ) + (m : ℤ)) =
        translatedLownerPrefix a c j ((t : ℤ) + (m : ℤ)) + c / ((t : ℚ) + (m : ℚ) + a) ^ j := by
    have h₁ : (t : ℤ) + (1 : ℕ) + (m : ℤ) = (((t + m + 1 : ℕ)) : ℤ) := by
      push_cast
      ring
    have h₂ : (t : ℤ) + (m : ℤ) = ((t + m : ℕ) : ℤ) := by push_cast; rfl
    rw [h₁, h₂, prefix_succ]
    simp only [Nat.cast_add]
  cases derivative <;> dsimp only
  all_goals
    simp only [translatedLownerPhysicalPrefix, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero, CauchyRankParams.termsAt, RatData.ofTerms, RatData.r, RatData.dr, List.map_map,
      Polynomial.derivative_zero, Polynomial.eval_zero, add_zero, Rat.cast_id, Function.comp_def,
      hStep, Nat.cast_add, div_eq_mul_inv]
    rw [← sum_mapped_add]
    congr 1
    apply List.map_congr_left
    rintro ⟨⟨a, j, c⟩, i⟩ _
    congr 2 <;> ring

private theorem physicalPrefix_derivative_zero (S : CauchyScheme) (P : CauchyRankParams) (k : ℕ) :
    translatedLownerPhysicalPrefix S P k true 0 =
      -P.e0At S (P.geometryAt k).commonRank (P.geometryAt k).mode := by
  unfold translatedLownerPhysicalPrefix CauchyRankParams.e0At
  simp only [ite_true, zero_add, prefix_nat, div_eq_mul_inv, mul_assoc, neg_mul, sum_neg_distrib]
  rw [← sum_mapped_neg]
  congr 1
  apply List.map_congr_left
  rintro ⟨⟨a, j, c⟩, i⟩ _
  simp only [mul_sum, neg_inj]
  exact sum_congr rfl fun m _ => by rw [add_comm (m : ℚ) a]

section

variable {K : Type*} [Field K] [CharZero K]

private theorem ratData_inc_cast (terms : List (ℚ × ℕ × ℚ)) (t : ℕ) (derivative : Bool) :
    (((if derivative then (RatData.ofTerms terms : RatData ℚ).dr t
       else (RatData.ofTerms terms : RatData ℚ).r t) : ℚ) : K) =
      if derivative then (RatData.ofTerms terms : RatData K).dr t
      else (RatData.ofTerms terms : RatData K).r t := by
  cases derivative <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, RatData.r, RatData.dr,
      RatData.ofTerms, Polynomial.derivative_zero, Polynomial.eval_zero, add_zero, List.map_map,
      Rat.cast_id, ← map_ratCast (algebraMap ℚ K), map_list_sum, List.map_map, Function.comp_def,
      map_mul, map_neg, map_add, map_inv₀, map_pow, map_natCast]

private theorem physicalPrefix_value (S : CauchyScheme) (P : CauchyRankParams)
    (k t : ℕ) (derivative : Bool) :
    let g := P.geometryAt k
    let B : RatData K := RatData.ofTerms (P.termsAt S g.commonRank g.mode)
    (translatedLownerPhysicalPrefix S P k derivative t : K) =
      (translatedLownerPhysicalPrefix S P k derivative 0 : K) +
        if derivative then B.dsum t else B.f t := by
  induction t with
  | zero => cases derivative <;> simp [RatData.dsum, RatData.f]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [physicalPrefix_succ, Rat.cast_add, ih, ratData_inc_cast]
    cases derivative <;> simp [RatData.dsum_succ, RatData.f_succ, add_assoc]

theorem translatedLownerPhysical_d (S : CauchyScheme) (P : CauchyRankParams)
    (k : ℕ) (x : K) (t : ℕ) :
    ((RankCauchyScheme.ofTranslated S P).frame k x).d (t : ℤ) =
      x + (translatedLownerPhysicalPrefix S P k true t : K) := by
  rw [translatedLownerFrame_d, physicalPrefix_value, physicalPrefix_derivative_zero, Rat.cast_neg]
  simp only [RankCauchyScheme.ofTranslated, RankCauchyScheme.memberScheme, ite_true]
  ring

theorem translatedLownerPhysical_f_sub (S : CauchyScheme) (P : CauchyRankParams)
    (k : ℕ) (x : K) (t u : ℕ) :
    ((RankCauchyScheme.ofTranslated S P).frame k x).f (u : ℤ) -
      ((RankCauchyScheme.ofTranslated S P).frame k x).f (t : ℤ) =
    ((translatedLownerPhysicalPrefix S P k false u -
      translatedLownerPhysicalPrefix S P k false t : ℚ) : K) := by
  rw [translatedLownerFrame_f, translatedLownerFrame_f, Rat.cast_sub,
    physicalPrefix_value S P k u false, physicalPrefix_value S P k t false]
  simp only [Bool.false_eq_true, ite_false, RankCauchyScheme.ofTranslated, RankCauchyScheme.memberScheme]
  ring

private theorem shifted_prefix (S : CauchyScheme) (P : CauchyRankParams)
    (k H t : ℕ) (derivative : Bool) :
    let g := P.geometryAt k
    let G := translatedLownerUnitMove S P k H
    (S.terms.zipIdx.map fun (b, i) =>
      let j := b.2.1
      translatedLownerPrefix b.1 (if derivative then -(j : ℚ) * b.2.2 else b.2.2)
        (j + if derivative then 1 else 0)
        (((t + G : ℕ) : ℤ) - (G : ℤ) + (P.move g.commonRank g.mode i : ℤ))).sum =
      translatedLownerPhysicalPrefix S P k derivative t := by
  simp [translatedLownerPhysicalPrefix, Int.natCast_add]

theorem translatedLownerPhysical_ambient (S : CauchyScheme) (P : CauchyRankParams)
    (k p H a : ℕ) (x y : K) (hy : (p : K) ^ (H + 1) * y = (p : K) ^ a * x)
    {h : ℕ} (i j : Fin h ↪ Fin ((RankCauchyScheme.ofTranslated S P).frame k x).n)
    (r c : Fin h) :
    let D := RankCauchyScheme.ofTranslated S P
    let F := lownerSubframe (D.frame k x) i j
    let G := translatedLownerUnitMove S P k H
    let F' := lownerSubframe (D.frame k y) i j
    translatedLownerAmbient S P k p H a x ((F.xs r).toNat + G) ((F.ys c).toNat + G) =
      F'.normA (p : K) H r c := by
  dsimp only
  let D := RankCauchyScheme.ofTranslated S P
  let t := (D.frame k x).xs (i r)
  let u := (D.frame k x).ys (j c)
  have ht : 0 ≤ t := translatedLownerFrame_rows_nonneg D k x (i r)
  have hu : 0 ≤ u := translatedLownerFrame_cols_nonneg D k x (j c)
  have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
  have hun : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu
  let G := translatedLownerUnitMove S P k H
  change translatedLownerAmbient S P k p H a x (t.toNat + G) (u.toNat + G) =
    (lownerSubframe (D.frame k y) i j).normA (p : K) H r c
  have ht' : (lownerSubframe (D.frame k y) i j).xs r = t := rfl
  have hu' : (lownerSubframe (D.frame k y) i j).ys c = u := rfl
  by_cases htu : t = u
  · have hn : t.toNat + G = u.toNat + G := by rw [htu]
    change _ = (p : K) ^ (H + 1) * (lownerSubframe (D.frame k y) i j).lowner r c
    rw [CauchyFrame.lowner_apply_diag _ _ _ (ht'.trans (htu.trans hu'.symm))]
    unfold translatedLownerAmbient
    dsimp only
    rw [if_pos hn, shifted_prefix, ht']
    change _ = _ * (D.frame k y).d t
    rw [← htn, translatedLownerPhysical_d]
    simp only [Int.toNat_natCast]
    rw [mul_add, hy]
    ring
  · have hn : t.toNat + G ≠ u.toNat + G := by omega
    change _ = (p : K) ^ (H + 1) * (lownerSubframe (D.frame k y) i j).lowner r c
    have hne : (lownerSubframe (D.frame k y) i j).xs r ≠
        (lownerSubframe (D.frame k y) i j).ys c := by rwa [ht', hu']
    rw [CauchyFrame.lowner_apply_ne _ _ _ hne]
    unfold translatedLownerAmbient
    dsimp only
    rw [if_neg hn, shifted_prefix, shifted_prefix, ht', hu']
    change _ = (p : K) ^ (H + 1) *
      ((((u - t : ℤ) : K))⁻¹ * ((D.frame k y).f u - (D.frame k y).f t))
    rw [← htn, ← hun, translatedLownerPhysical_f_sub]
    simp only [Int.toNat_natCast, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Nat.cast_add,
      Int.cast_sub, Int.cast_natCast]
    simp only [Rat.cast_add, Rat.cast_natCast, add_sub_add_right_eq_sub]
    ring

end

end CatalanCore.Uniform.Content.Generic.UR
