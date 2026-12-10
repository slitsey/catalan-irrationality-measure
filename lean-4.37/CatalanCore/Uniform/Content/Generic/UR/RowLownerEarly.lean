module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerFibre
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLevel

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

section

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- The potential early rows for L2. A row is isolated before the first
active pole if its class has no other column. -/
def lownerEarlyRows (S : CauchyScheme) (F : CauchyFrame K) (p : ℕ) : Finset (Fin F.n) :=
  Finset.univ.filter fun i =>
    lownerPolesBelow S p (F.xs i) = ∅ ∧ 0 ≤ v (F.f (F.xs i)) ∧ 0 ≤ v (F.d (F.xs i)) ∧
      ∀ j, F.xs i % (p : ℤ) = F.ys j % (p : ℤ) → F.xs i = F.ys j

/-- The potential early columns for L2. -/
def lownerEarlyCols (S : CauchyScheme) (F : CauchyFrame K) (p : ℕ) : Finset (Fin F.n) :=
  Finset.univ.filter fun j =>
    lownerPolesBelow S p (F.ys j) = ∅ ∧ 0 ≤ v (F.f (F.ys j)) ∧ 0 ≤ v (F.d (F.ys j)) ∧
      ∀ i, F.xs i % (p : ℤ) = F.ys j % (p : ℤ) → F.xs i = F.ys j

/-- The early rectangle admits a separate row and column extraction,
including the two powers of the uniformizer on their intersection. -/
theorem lownerEarly_divisibility {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p) {P : K}
    (hP : v P = 1) (S : CauchyScheme) (F : CauchyFrame K) (hB : F.BulkRange p)
    (hκ : F.PolarDepth v P 1) (i j : Fin F.n) :
    ((lownerLevelWeight (lownerEarlyRows v S F p) i +
      lownerLevelWeight (lownerEarlyCols v S F p) j : ℤ) : WithTop ℤ) ≤ v (F.normA P 1 i j) := by
  have htwo (hint : 0 ≤ v (F.lowner i j)) : 2 ≤ v (F.normA P 1 i j) := by
    rw [F.normA_apply, AddValuation.map_mul, AddValuation.map_pow, hP]
    simpa using le_add_of_nonneg_right (a := (2 : ℕ) • (1 : WithTop ℤ)) hint
  have hdiag (he : F.xs i = F.ys j) (hd : 0 ≤ v (F.d (F.xs i))) : 2 ≤ v (F.normA P 1 i j) :=
    htwo (by rwa [F.lowner_apply_diag i j he])
  have hrow (hi : i ∈ lownerEarlyRows v S F p) :
      lownerPolesBelow S p (F.xs i) = ∅ ∧ 0 ≤ v (F.f (F.xs i)) ∧ 0 ≤ v (F.d (F.xs i)) ∧
        ∀ j, F.xs i % (p : ℤ) = F.ys j % (p : ℤ) → F.xs i = F.ys j :=
    (Finset.mem_filter.mp hi).2
  have hcol (hj : j ∈ lownerEarlyCols v S F p) :
      lownerPolesBelow S p (F.ys j) = ∅ ∧ 0 ≤ v (F.f (F.ys j)) ∧ 0 ≤ v (F.d (F.ys j)) ∧
        ∀ i, F.xs i % (p : ℤ) = F.ys j % (p : ℤ) → F.xs i = F.ys j :=
    (Finset.mem_filter.mp hj).2
  by_cases hi : i ∈ lownerEarlyRows v S F p <;> by_cases hj : j ∈ lownerEarlyCols v S F p
  · simp only [lownerLevelWeight, hi, hj, if_true]
    change 2 ≤ v (F.normA P 1 i j)
    by_cases he : F.xs i = F.ys j
    · exact hdiag he (hrow hi).2.2.1
    · have hσ : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ) := fun h => he ((hrow hi).2.2.2 j h)
      apply htwo
      rw [F.lowner_apply_ne i j he, AddValuation.map_mul, AddValuation.map_inv,
        lownerAcross_val_difference hpv _ _ hσ]
      simpa using AddValuation.map_le_sub (v := v) (hcol hj).2.1 (hrow hi).2.1
  · simp only [lownerLevelWeight, hi, hj, if_true, if_false, add_zero]
    by_cases he : F.xs i = F.ys j
    · exact (by norm_num : (1 : WithTop ℤ) ≤ 2).trans (hdiag he (hrow hi).2.2.1)
    · have hσ : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ) := fun h => he ((hrow hi).2.2.2 j h)
      exact CauchyFrame.normA_across hP hκ i j he (lownerAcross_val_difference hpv _ _ hσ)
  · simp only [lownerLevelWeight, hi, hj, if_true, if_false, zero_add]
    by_cases he : F.xs i = F.ys j
    · have hd := (hcol hj).2.2.1
      rw [← he] at hd
      exact (by norm_num : (1 : WithTop ℤ) ≤ 2).trans (hdiag he hd)
    · have hσ : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ) := fun h => he ((hcol hj).2.2.2 i h)
      exact CauchyFrame.normA_across hP hκ i j he (lownerAcross_val_difference hpv _ _ hσ)
  · simpa [lownerLevelWeight, hi, hj] using CauchyFrame.normA_integral hP hp hpv hB hκ i j

end

section Extract

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- The normalized matrix after L2 removes its early row and column factors. -/
noncomputable def lownerEarlyExtract {p : ℕ} (S : CauchyScheme) (F : CauchyFrame K) :
    Matrix (Fin F.n) (Fin F.n) K :=
  lownerLevelExtract (algebraMap R K ϖ) (F.normA (algebraMap R K ϖ) 1)
    (lownerEarlyRows v S F p) (lownerEarlyCols v S F p)

theorem lownerEarlyExtract_integral {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1) (S : CauchyScheme) (F : CauchyFrame K)
    (hB : F.BulkRange p) (hκ : F.PolarDepth v (algebraMap R K ϖ) 1) :
    ∀ i j, 0 ≤ v (lownerEarlyExtract (ϖ := ϖ) (v := v) (p := p) S F i j) :=
  lownerLevelExtract_integral v hP _ _ _ (lownerEarly_divisibility v hp hpv hP S F hB hκ)

/-- Rank of the actual extracted matrix is the matrix quantity estimated
by the L2 residue count. -/
noncomputable def lownerEarlyDigit {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (F : CauchyFrame K) (hB : F.BulkRange p)
    (hκ : F.PolarDepth v (algebraMap R K ϖ) 1) :
    Matrix (Fin F.n) (Fin F.n) (IsLocalRing.ResidueField R) :=
  (lownerIntegralMatrix hR _ (lownerEarlyExtract_integral hp hpv hP S F hB hκ)).map
    (IsLocalRing.residue R)

/-- Early factors and the corank of the extracted first digit give a
determinant bound before the residue-count estimate is applied. -/
theorem lownerEarlyDigit_sound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (F : CauchyFrame K) (hB : F.BulkRange p)
    (hκ : F.PolarDepth v (algebraMap R K ϖ) 1) :
    (((((lownerEarlyRows v S F p).card + (lownerEarlyCols v S F p).card +
      (F.n - (lownerEarlyDigit hp hpv hP hR S F hB hκ).rank) : ℕ) : ℤ) -
        (2 * F.n : ℕ) : ℤ) : WithTop ℤ) ≤ v F.lowner.det := by
  apply lownerUnscaleBound hP F 1
  let A := F.normA (algebraMap R K ϖ) 1
  let rows := lownerEarlyRows v S F p
  let cols := lownerEarlyCols v S F p
  let T := lownerIntegralMatrix hR _ (lownerEarlyExtract_integral hp hpv hP S F hB hκ)
  have hv := lownerCorank_det hϖ hP hvR T
  rw [lownerIntegralMatrix_map] at hv
  have hc : v (1 : Matrix (Fin F.n) (Fin F.n) K).det = 0 := by simp
  exact lownerLevelRectangle_gain v hP A 1 1 hc hc rows cols _
    (by simpa [A, rows, cols, lownerEarlyExtract, lownerEarlyDigit, T] using hv)

/-- A rank bound for the extracted digit can be substituted directly into
the L2 valuation inequality. The subtraction of the charges is signed. -/
theorem lownerEarlyDigit_rankBound {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (F : CauchyFrame K) (hB : F.BulkRange p)
    (hκ : F.PolarDepth v (algebraMap R K ϖ) 1)
    (r : ℕ) (hr : (lownerEarlyDigit hp hpv hP hR S F hB hκ).rank ≤ r) :
    (((lownerEarlyRows v S F p).card : ℤ) + (lownerEarlyCols v S F p).card +
      (F.n : ℤ) - (r : ℤ) - ((2 * F.n : ℕ) : ℤ) : WithTop ℤ) ≤ v F.lowner.det := by
  refine le_trans ?_ (lownerEarlyDigit_sound hp hpv hϖ hP hvR hR S F hB hκ)
  let M := lownerEarlyDigit hp hpv hP hR S F hB hκ
  have hm : M.rank ≤ F.n := M.rank_le_width
  change M.rank ≤ r at hr
  push_cast
  apply WithTop.coe_le_coe.mpr
  rw [Int.ofNat_sub hm]
  let d : ℤ := ((lownerEarlyRows v S F p).card : ℤ) + (lownerEarlyCols v S F p).card
  change d + (F.n : ℤ) - r - (2 * (F.n : ℤ)) ≤
    d + ((F.n : ℤ) - (M.rank : ℤ)) - (2 * (F.n : ℤ))
  omega

end Extract
end CatalanCore.Uniform.Content.Generic.UR
