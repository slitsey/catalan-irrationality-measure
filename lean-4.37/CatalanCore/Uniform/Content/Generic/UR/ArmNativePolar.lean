module

public import CatalanCore.Uniform.Content.Generic.UR.ArmModeGeometry
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaGeometry
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerReduction
public import CatalanCore.Uniform.Content.Generic.HOL.FrameRat

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL Polynomial

section

variable {K : Type*} [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)}

/-- The local form of `CauchyFrame.polarDepth_ofRat_param`. A shift with
unit value at an increment consumes no normalization, even at higher order. -/
private theorem armFramePolarOfLocal {P : K} (hP : v P = 1)
    (hnat : ∀ j : ℕ, 0 ≤ v (j : K)) (D : RatData K) (X : K)
    (n m : ℕ) (deleted : List ℕ) (d : ℕ)
    (hX : 0 ≤ v (P ^ (d + 1) * X))
    (hc : ∀ a ∈ D.terms, 0 ≤ v a.coeff) (hq : ∀ j, 0 ≤ v (D.q.coeff j))
    (hLocal : ∀ a ∈ D.terms, ∀ k < n + 2 * m, ∃ W : ℕ,
      ((k : K) + a.shift = 0 ∨ v ((k : K) + a.shift) ≤ (W : ℕ)) ∧
      a.ord * W ≤ d ∧ (a.ord + 1) * W ≤ d + 1) :
    (frameOfCell D X n m deleted).PolarDepth v P d := by
  let F := frameOfCell D X n m deleted
  have hp (e : ℕ) : v (P ^ e) = (e : WithTop ℤ) := by
    rw [AddValuation.map_pow, hP]
    exact nsmul_one e
  have hr (k : ℕ) (hk : k < n + 2 * m) : 0 ≤ v (P ^ d * D.r (k : K)) := by
    unfold RatData.r
    rw [mul_add]
    refine (le_min ?_ ?_).trans (v.map_add _ _)
    · rw [← List.sum_map_mul_left]
      refine v_list_sum_nonneg _ fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      obtain ⟨W, hW, hOrder, _⟩ := hLocal a ha k hk
      rw [AddValuation.map_mul, AddValuation.map_mul, hp]
      simpa [add_assoc] using nonneg_of_parts (hc a ha) (HOL.v_inv_pow_ge hW a.ord) hOrder
    · rw [AddValuation.map_mul, hp]
      exact add_nonneg (by exact_mod_cast Nat.zero_le _) (v_eval_nat_nonneg hnat D.q hq k)
  have hdr (k : ℕ) (hk : k < n + 2 * m) : 0 ≤ v (P ^ (d + 1) * D.dr (k : K)) := by
    unfold RatData.dr
    rw [mul_add]
    refine (le_min ?_ ?_).trans (v.map_add _ _)
    · rw [← List.sum_map_mul_left]
      refine v_list_sum_nonneg _ fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      obtain ⟨W, hW, _, hOrder⟩ := hLocal a ha k hk
      rw [AddValuation.map_mul, AddValuation.map_mul, hp, AddValuation.map_neg, AddValuation.map_mul]
      have hs := add_nonneg (hnat a.ord) (hc a ha)
      simpa [add_assoc, mul_comm] using nonneg_of_parts hs (HOL.v_inv_pow_ge hW (a.ord + 1)) hOrder
    · rw [AddValuation.map_mul, hp]
      refine add_nonneg (by exact_mod_cast Nat.zero_le _) (v_eval_nat_nonneg hnat _ (fun j => ?_) k)
      rw [Polynomial.coeff_derivative, AddValuation.map_mul]
      have hj := hnat (j + 1)
      push_cast at hj
      exact add_nonneg (hq _) hj
  have hNode (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ t ∧ t.toNat ≤ n + 2 * m := by
    obtain ⟨h₁,h₂⟩ := lownerLambda_node_bounds D X n m deleted ht
    exact ⟨h₁, by omega⟩
  constructor
  · intro t ht
    have h := hNode t ht
    rw [← Int.toNat_of_nonneg h.1, frameOfCell_f, Finset.mul_sum]
    exact AddValuation.map_le_sum v fun j hj => hr j ((mem_range.mp hj).trans_le h.2)
  · intro t ht
    have h := hNode t (mem_union_left _ (mem_inter.mp ht).1)
    rw [← Int.toNat_of_nonneg h.1, frameOfCell_d, mul_one, sub_zero, mul_add]
    exact (le_min hX (by
      rw [Finset.mul_sum]
      exact AddValuation.map_le_sum v fun j hj => hdr j ((mem_range.mp hj).trans_le h.2))).trans
      (v.map_add _ _)

private theorem armShiftBound {p k : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (s : ℚ) (hden : ¬ p ∣ s.den)
    (hHeight : ((s.den : ℤ) * (k : ℤ) + s.num).natAbs < p ^ 2) :
    (k : K) + (s : K) = 0 ∨ v ((k : K) + (s : K)) ≤ (1 : ℕ) := by
  have hd : (s.den : K) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have he : (k : K) + (s : K) = ((((s.den : ℤ) * (k : ℤ) + s.num : ℤ)) : K) / (s.den : K) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  by_cases hz : (s.den : ℤ) * (k : ℤ) + s.num = 0
  · exact Or.inl (by rw [he, hz, Int.cast_zero, zero_div])
  right
  rw [he, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv,
    lownerNatUnitVal hpv hden, neg_zero, add_zero]
  simpa only [Nat.cast_one] using v_int_le_one hp hpv hz hHeight

/-- Normalize the physical square at a depth bounding just the poles
that occur in its increment range. The supplied centre is the actual recentering. -/
theorem armNative_polar (D : TranslatedArmDesign) (M : TranslatedArmMode)
    {p n d : ℕ} (hp : p.Prime) (hpv : PAdicVal v p) (hP : v (p : K) = 1)
    (X : K) (deleted : List ℕ)
    (hCentre : 0 ≤ v ((p : K) ^ (d + 1) * (X - (armModeOffsetAt D M n : K))))
    (hCoeff : ∀ t ∈ D.collectedTerms, ¬ p ∣ t.2.2.den)
    (hDen : ∀ t ∈ D.collectedTerms, ¬ p ∣ t.1.den)
    (hSpan : n + 2 * armModeSuffixAt M n < p ^ 2)
    (hHeight : ∀ t ∈ D.collectedTerms, ∀ k < n + 2 * armModeSuffixAt M n,
      ((t.1.den : ℤ) * ((k + armModeMoveAt M n t.1 : ℕ) : ℤ) + t.1.num).natAbs < p ^ 2)
    (hOrder : ∀ t ∈ D.collectedTerms, ∀ k < n + 2 * armModeSuffixAt M n,
      lownerPoleAt p (k + armModeMoveAt M n t.1) t.1 → t.2.1 ≤ d) :
    let F := armNativeFrame D M n deleted X
    F.BulkRange p ∧ F.PolarDepth v (p : K) d ∧
      ∀ i j, 0 ≤ v (F.normA (p : K) d i j) := by
  dsimp only
  let data : RatData K := RatData.ofTerms (armModeTermsAt D M n)
  let centre := X - (armModeOffsetAt D M n : K)
  let F := armNativeFrame D M n deleted X
  have hBulk : F.BulkRange p := by
    intro a ha b hb
    have ha' := lownerLambda_node_bounds data centre n (armModeSuffixAt M n) deleted ha
    have hb' := lownerLambda_node_bounds data centre n (armModeSuffixAt M n) deleted hb
    have hs : ((n + 2 * armModeSuffixAt M n : ℕ) : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hSpan
    have hZ : ((a - b).natAbs : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> omega
    exact_mod_cast hZ
  have hTerms (a : RatTerm K) (ha : a ∈ data.terms) :
      ∃ t ∈ D.collectedTerms, a.shift = (t.1 : K) + (armModeMoveAt M n t.1 : K) ∧
        a.ord = t.2.1 ∧ a.coeff = (t.2.2 : K) := by
    simp only [data, RatData.ofTerms, armModeTermsAt, List.map_map] at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact ⟨t, ht, by simp [Function.comp_apply, Rat.cast_add], rfl, rfl⟩
  have hPolar : F.PolarDepth v (p : K) d := by
    change (frameOfCell data centre n (armModeSuffixAt M n) deleted).PolarDepth v (p : K) d
    apply armFramePolarOfLocal hP hpv.nat_nonneg _ _ _ _ _ _ hCentre
    · intro a ha
      obtain ⟨t, ht, _, _, he⟩ := hTerms a ha
      rw [he]
      exact lownerRatIntegral hpv _ (hCoeff t ht)
    · intro j
      simp [data, RatData.ofTerms]
    · intro a ha k hk
      obtain ⟨t, ht, hs, ho, _⟩ := hTerms a ha
      have hShift : (k : K) + a.shift =
          ((k + armModeMoveAt M n t.1 : ℕ) : K) + (t.1 : K) := by
        rw [hs, Nat.cast_add]
        ac_rfl
      rw [hShift, ho]
      by_cases hPol : lownerPoleAt p (k + armModeMoveAt M n t.1) t.1
      · have hO := hOrder t ht k hk hPol
        refine ⟨1, armShiftBound hp hpv _ (hDen t ht) (hHeight t ht k hk), ?_, ?_⟩
        · simpa using hO
        · simpa using Nat.succ_le_succ hO
      · refine ⟨0, Or.inr ?_, by simp, by simp⟩
        simpa using (lownerShiftUnit hpv t.1 (hDen t ht) _ hPol).le
  exact ⟨hBulk, hPolar, CauchyFrame.normA_integral hP hp hpv hBulk hPolar⟩

end

#print axioms armNative_polar

end CatalanCore.Uniform.Content.Generic.UR
