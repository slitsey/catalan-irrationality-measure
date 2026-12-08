module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerEarly
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerReduction
public import CatalanCore.Linalg.RankCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

section

variable {k : Type*} [Field k] {h : ℕ}

/-- Deleting rows and columns that already vanish preserves rank. -/
theorem lownerZeroBorder_rank (M : Matrix (Fin h) (Fin h) k)
    (rows cols : Finset (Fin h)) (hz : ∀ i j, i ∈ rows ∨ j ∈ cols → M i j = 0) :
    (M.submatrix (fun i : {i // i ∉ rows} => i.1) (fun j : {j // j ∉ cols} => j.1)).rank = M.rank := by
  classical
  let eR := (Equiv.sumComm {i // i ∉ rows} ↥rows).trans (Equiv.sumCompl (· ∈ rows))
  let eC := (Equiv.sumComm {i // i ∉ cols} ↥cols).trans (Equiv.sumCompl (· ∈ cols))
  let D := M.submatrix (fun i : {i // i ∉ rows} => i.1) (fun j : {j // j ∉ cols} => j.1)
  have he : M.submatrix eR eC = Matrix.fromBlocks D (0 : Matrix _ ↥cols k)
      (0 : Matrix ↥rows _ k) (0 : Matrix ↥rows ↥cols k) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simpa [eR, eC, Matrix.fromBlocks] using hz i.1 j.1 (Or.inr j.2)
    · simpa [eR, eC, Matrix.fromBlocks] using hz i.1 j.1 (Or.inl i.2)
    · simpa [eR, eC, Matrix.fromBlocks] using hz i.1 j.1 (Or.inl i.2)
  apply le_antisymm (Matrix.rank_submatrix_le _ _ _)
  rw [← Matrix.rank_submatrix M eR eC, he]
  exact CatalanCore.Linalg.rank_fromBlocks_corner_le D

end

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

private theorem lownerEarly_scale {p : ℕ} (hϖ : Irreducible ϖ) (S : CauchyScheme)
    (F : CauchyFrame K) (i j : Fin F.n) (a b : ℤ)
    (hi : lownerLevelWeight (lownerEarlyRows v S F p) i = a)
    (hj : lownerLevelWeight (lownerEarlyCols v S F p) j = b) :
    lownerEarlyExtract (ϖ := ϖ) (v := v) (p := p) S F i j =
      (algebraMap R K ϖ) ^ (-(a + b)) * F.normA (algebraMap R K ϖ) 1 i j := by
  let P := algebraMap R K ϖ
  have hs (s : Finset (Fin F.n)) (t : Fin F.n) :
      (if t ∈ s then P⁻¹ else 1) = P ^ (-lownerLevelWeight s t) := by
    by_cases ht : t ∈ s <;> simp [ht, lownerLevelWeight]
  simp only [lownerEarlyExtract, lownerLevelExtract, lownerLevelScale,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  change (if i ∈ lownerEarlyRows v S F p then P⁻¹ else 1) * F.normA P 1 i j *
    (if j ∈ lownerEarlyCols v S F p then P⁻¹ else 1) =
      P ^ (-(a + b)) * F.normA P 1 i j
  rw [hs, hs, hi, hj, show -(a + b) = -a + -b by omega,
    zpow_add₀ (algebraMap_ne_zero hϖ)]
  ac_rfl

variable {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
  (hP : v (algebraMap R K ϖ) = 1)
  (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
  (S : CauchyScheme) (F : CauchyFrame K) (hB : F.BulkRange p)
  (hκ : F.PolarDepth v (algebraMap R K ϖ) 1)

/-- The early digit on the remaining rows and columns is the original
normalized digit with zero rows and columns removed. -/
theorem lownerEarlyDigit_remaining (hϖ : Irreducible ϖ) (i j : Fin F.n)
    (hi : i ∉ lownerEarlyRows v S F p) (hj : j ∉ lownerEarlyCols v S F p) :
    lownerEarlyDigit hp hpv hP hR S F hB hκ i j =
      lownerFirstDigit hR F 1 (CauchyFrame.normA_integral hP hp hpv hB hκ) i j := by
  apply lownerResidue_congr hR
    (lownerEarlyExtract_integral hp hpv hP S F hB hκ i j)
    (CauchyFrame.normA_integral hP hp hpv hB hκ i j)
  rw [lownerEarly_scale hϖ S F i j 0 0
    (by simp [lownerLevelWeight, hi]) (by simp [lownerLevelWeight, hj])]
  simp

/-- On the early rectangle the normalized and extracted entry is the
original Löwner entry, including the free shared diagonal. -/
theorem lownerEarlyDigit_early (hϖ : Irreducible ϖ) (i j : Fin F.n)
    (hi : i ∈ lownerEarlyRows v S F p) (hj : j ∈ lownerEarlyCols v S F p) :
    ∃ hint : 0 ≤ v (F.lowner i j),
      lownerEarlyDigit hp hpv hP hR S F hB hκ i j = lownerResidue hR _ hint := by
  have he : lownerEarlyExtract (ϖ := ϖ) (v := v) (p := p) S F i j = F.lowner i j := by
    rw [lownerEarly_scale hϖ S F i j 1 1
      (by simp [lownerLevelWeight, hi]) (by simp [lownerLevelWeight, hj]),
      F.normA_apply, ← mul_assoc]
    have he' : (algebraMap R K ϖ) ^ (-(1 + 1 : ℤ)) *
        (algebraMap R K ϖ) ^ (1 + 1 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (algebraMap_ne_zero hϖ)]
      norm_num
    rw [he', one_mul]
  have hint := lownerEarlyExtract_integral hp hpv hP S F hB hκ i j
  rw [he] at hint
  refine ⟨hint, ?_⟩
  exact lownerResidue_congr hR (lownerEarlyExtract_integral hp hpv hP S F hB hκ i j) hint he

/-- If exactly one early index is selected, the extracted entry is
the second digit of the original normalized matrix. -/
theorem lownerEarlyDigit_mixed (hϖ : Irreducible ϖ) (i j : Fin F.n)
    (hij : lownerLevelWeight (lownerEarlyRows v S F p) i +
      lownerLevelWeight (lownerEarlyCols v S F p) j = 1) :
    ∃ hint : 0 ≤ v ((algebraMap R K ϖ)⁻¹ * F.normA (algebraMap R K ϖ) 1 i j),
      lownerEarlyDigit hp hpv hP hR S F hB hκ i j = lownerResidue hR _ hint := by
  have he : lownerEarlyExtract (ϖ := ϖ) (v := v) (p := p) S F i j =
      (algebraMap R K ϖ)⁻¹ * F.normA (algebraMap R K ϖ) 1 i j := by
    rw [lownerEarly_scale hϖ S F i j _ _ rfl rfl, hij, zpow_neg_one]
  have hint := lownerEarlyExtract_integral hp hpv hP S F hB hκ i j
  rw [he] at hint
  refine ⟨hint, ?_⟩
  exact lownerResidue_congr hR (lownerEarlyExtract_integral hp hpv hP S F hB hκ i j) hint he

/-- The ordinary digit vanishes on every early row or early column. -/
theorem lownerEarlyOriginal_zero
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a)) (i j : Fin F.n)
    (he : i ∈ lownerEarlyRows v S F p ∨ j ∈ lownerEarlyCols v S F p) :
    lownerFirstDigit hR F 1 (CauchyFrame.normA_integral hP hp hpv hB hκ) i j = 0 := by
  apply lownerFirstDigit_zero hvR
  refine le_trans ?_ (lownerEarly_divisibility v hp hpv hP S F hB hκ i j)
  by_cases hi : i ∈ lownerEarlyRows v S F p <;> by_cases hj : j ∈ lownerEarlyCols v S F p
  · norm_num [lownerLevelWeight, hi, hj]
  · norm_num [lownerLevelWeight, hi, hj]
  · norm_num [lownerLevelWeight, hi, hj]
  · exact (he.elim hi hj).elim

/-- The lower-right block preserves the original first rank after
deleting the zero early border. -/
theorem lownerEarlyRemaining_rank (hϖ : Irreducible ϖ)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a)) :
    ((lownerEarlyDigit hp hpv hP hR S F hB hκ).submatrix
      (fun i : {i // i ∉ lownerEarlyRows v S F p} => i.1)
      (fun j : {j // j ∉ lownerEarlyCols v S F p} => j.1)).rank =
    (lownerFirstDigit hR F 1 (CauchyFrame.normA_integral hP hp hpv hB hκ)).rank := by
  let A := lownerFirstDigit hR F 1 (CauchyFrame.normA_integral hP hp hpv hB hκ)
  have he : (lownerEarlyDigit hp hpv hP hR S F hB hκ).submatrix
      (fun i : {i // i ∉ lownerEarlyRows v S F p} => i.1)
      (fun j : {j // j ∉ lownerEarlyCols v S F p} => j.1) =
    A.submatrix (fun i : {i // i ∉ lownerEarlyRows v S F p} => i.1)
      (fun j : {j // j ∉ lownerEarlyCols v S F p} => j.1) := by
    ext i j
    exact lownerEarlyDigit_remaining hp hpv hP hR S F hB hκ hϖ i.1 j.1 i.2 j.2
  rw [he]
  exact lownerZeroBorder_rank A _ _ (lownerEarlyOriginal_zero hp hpv hP hR S F hB hκ hvR)

/-- The mixed blocks are the reduced divided differences of the
first prefix digits; the only same-class possibility gives zero. -/
theorem lownerEarlyDigit_mixed_read [CharZero K] (hϖ : Irreducible ϖ)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a)) (i j : Fin F.n)
    (he : i ∈ lownerEarlyRows v S F p ∨ j ∈ lownerEarlyCols v S F p)
    (hij : lownerLevelWeight (lownerEarlyRows v S F p) i +
      lownerLevelWeight (lownerEarlyCols v S F p) j = 1) :
    let V := fun t (ht : t ∈ F.nodes) =>
      lownerResidue hR ((algebraMap R K ϖ) ^ 1 * F.f t) (hκ.1 t ht)
    lownerEarlyDigit hp hpv hP hR S F hB hκ i j =
      if F.xs i % (p : ℤ) = F.ys j % (p : ℤ) then 0 else
        (V (F.ys j) (F.ys_mem_nodes j) - V (F.xs i) (F.xs_mem_nodes i)) /
          (((F.ys j - F.xs i) : ℤ) : IsLocalRing.ResidueField R) := by
  dsimp only
  obtain ⟨hint, hread⟩ := lownerEarlyDigit_mixed hp hpv hP hR S F hB hκ hϖ i j hij
  rw [hread]
  split_ifs with hσ
  · obtain ⟨ht, hd⟩ : F.xs i = F.ys j ∧ 0 ≤ v (F.d (F.xs i)) := by
      rcases he with hi | hj
      · obtain ⟨_, _, hd, hclass⟩ := (Finset.mem_filter.mp hi).2
        exact ⟨hclass j hσ, hd⟩
      · obtain ⟨_, _, hd, hclass⟩ := (Finset.mem_filter.mp hj).2
        have ht := hclass i hσ
        exact ⟨ht, by rwa [ht]⟩
    apply lownerResidue_zero hvR hR hint
    have hPn := algebraMap_ne_zero hϖ (K := K)
    have hall : (algebraMap R K ϖ)⁻¹ * F.normA (algebraMap R K ϖ) 1 i j =
        (algebraMap R K ϖ) * F.d (F.xs i) := by
      rw [F.normA_apply, F.lowner_apply_diag i j ht, ← mul_assoc]
      field_simp
    rw [hall, AddValuation.map_mul, hP]
    exact le_add_of_nonneg_right hd
  · let d := F.ys j - F.xs i
    have h0 := lownerAcross_val_difference hpv _ _ hσ
    have hd := lownerResidue_nonzero hR hϖ hP hvR h0
    rw [lownerResidue_intCast hR hpv d] at hd
    apply (eq_div_iff hd).2
    have h := lownerAcross_nextDigit hpv hϖ hP hR F 1 hκ i j hσ
    simpa only [mul_comm] using h

include hP in
/-- At a bounded prefix the polar digit of the prefix is zero. -/
theorem lownerEarlyPrefix_zero
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a)) (t : ℤ) (ht : t ∈ F.nodes)
    (hf : 0 ≤ v (F.f t)) :
    lownerResidue hR ((algebraMap R K ϖ) ^ 1 * F.f t) (hκ.1 t ht) = 0 := by
  apply lownerResidue_zero hvR
  rw [pow_one, AddValuation.map_mul, hP]
  exact le_add_of_nonneg_right hf

/-- The two class kernels multiplying the mixed blocks are reciprocal
distances. The formula gives zero on the same-class entries. -/
theorem lownerEarlyDigit_mix_row [CharZero K] (hϖ : Irreducible ϖ)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a)) (i j : Fin F.n)
    (hi : i ∈ lownerEarlyRows v S F p) (hj : j ∉ lownerEarlyCols v S F p) :
    lownerEarlyDigit hp hpv hP hR S F hB hκ i j =
      (((F.ys j - F.xs i : ℤ) : IsLocalRing.ResidueField R))⁻¹ *
      lownerResidue hR ((algebraMap R K ϖ) ^ 1 * F.f (F.ys j)) (hκ.1 _ (F.ys_mem_nodes j)) := by
  have hr := lownerEarlyDigit_mixed_read hp hpv hP hR S F hB hκ hϖ hvR i j (Or.inl hi)
    (by simp [lownerLevelWeight, hi, hj])
  dsimp only at hr
  rw [hr]
  obtain ⟨_, hf, _, hclass⟩ := (Finset.mem_filter.mp hi).2
  split_ifs with hσ
  · rw [sub_eq_zero.mpr (hclass j hσ).symm]
    simp
  · rw [lownerEarlyPrefix_zero hP hR F hκ hvR _ (F.xs_mem_nodes i) hf,
      sub_zero, div_eq_mul_inv, mul_comm]

theorem lownerEarlyDigit_mix_col [CharZero K] (hϖ : Irreducible ϖ)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a)) (i j : Fin F.n)
    (hi : i ∉ lownerEarlyRows v S F p) (hj : j ∈ lownerEarlyCols v S F p) :
    lownerEarlyDigit hp hpv hP hR S F hB hκ i j =
      lownerResidue hR ((algebraMap R K ϖ) ^ 1 * F.f (F.xs i)) (hκ.1 _ (F.xs_mem_nodes i)) *
      (((F.xs i - F.ys j : ℤ) : IsLocalRing.ResidueField R))⁻¹ := by
  have hr := lownerEarlyDigit_mixed_read hp hpv hP hR S F hB hκ hϖ hvR i j (Or.inr hj)
    (by simp [lownerLevelWeight, hi, hj])
  dsimp only at hr
  rw [hr]
  obtain ⟨_, hf, _, hclass⟩ := (Finset.mem_filter.mp hj).2
  split_ifs with hσ
  · rw [sub_eq_zero.mpr (hclass i hσ)]
    simp
  · rw [lownerEarlyPrefix_zero hP hR F hκ hvR _ (F.ys_mem_nodes j) hf, zero_sub,
      show F.xs i - F.ys j = -(F.ys j - F.xs i) by ring,
      Int.cast_neg, inv_neg, div_eq_mul_inv, neg_mul, mul_neg]

end
end CatalanCore.Uniform.Content.Generic.UR
