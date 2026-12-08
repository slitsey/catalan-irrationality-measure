module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineGaussExtremes
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeBulk
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeBulk
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativePolar

public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

private theorem affine_normalized_centre {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    {v : AddValuation K (WithTop ℤ)} {p : ℕ} (hpv : PAdicVal v p)
    {P X z : K} (hP : v P = 1) (hX : 0 ≤ v X)
    (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (n : ℕ)
    (hWeight : ∀ t ∈ A.collectedTerms, 0 ≤ v ((t.2.2.1 : K) + z * (t.2.2.2 : K)))
    (hShift : ∀ t ∈ A.collectedTerms, ∀ j < armModeMoveAt M n t.1,
      ((t.1 : K) + (j : K)) = 0 ∨ v ((t.1 : K) + (j : K)) ≤ (1 : WithTop ℤ)) :
    0 ≤ v (P ^ 2 * (X - armAffineNativeOffset A M n z)) := by
  have hPow : v (P ^ 2) = (2 : WithTop ℤ) := by
    rw [AddValuation.map_pow, hP, nsmul_one]
    rfl
  rw [mul_sub]
  apply v.map_le_sub
  · rw [AddValuation.map_mul, hPow]
    exact add_nonneg (by decide) hX
  · rw [armAffineNativeOffset_eq_sum, ← List.sum_map_mul_left]
    apply v_list_sum_nonneg
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    simp only [← mul_assoc]
    rw [← List.sum_map_mul_left]
    apply v_list_sum_nonneg
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have hOrder : t.2.1 = 1 := (hA.2.2.2.1 t ht).2.2
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hPow]
    have hW := add_nonneg (hpv.nat_nonneg t.2.1) (hWeight t ht)
    have hLocal := hShift t ht j (List.mem_range.mp hj)
    have hInv := HOL.v_inv_pow_ge (W := 1) (by simpa only [Nat.cast_one] using hLocal) (t.2.1 + 1)
    simpa [hOrder, add_assoc] using
      (HOL.nonneg_of_parts hW hInv (by omega : (t.2.1 + 1) * 1 ≤ 2))

private theorem affine_gauss_prime (p : ℕ) [Fact p.Prime] :
    gaussVal p ArmAffineVariable (p : GaussK p ArmAffineVariable) = 1 := by
  have hp : p.Prime := Fact.out
  rw [(gaussVal_padicVal p ArmAffineVariable).nat p hp.pos, Nat.Prime.multiplicity_self]
  rfl

/-- The complete weighted affine pencil has the order-one normalization,
over the Gauss field of both formal variables. -/
theorem armAffineNative_bulk_normal (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hCoeff : p ∉ affineWeightBadPrimes A)
    (hLarge : (armModePrimeEnd (A.specialize T) M) ^ 2 * n < p ^ 2) (deleted : List ℕ) :
    let K := GaussK p ArmAffineVariable
    let v := gaussVal p ArmAffineVariable
    let F := armAffineNativeFrameAt A M n deleted
      (armAffineGaussVariable p .parameter) (armAffineGaussVariable p .unknown)
    F.BulkRange p ∧ F.PolarDepth v (p : K) 1 ∧
      ∀ i j, 0 ≤ v (F.normA (p : K) 1 i j) := by
  dsimp only
  let D := A.specialize T
  have hp : p.Prime := Fact.out
  let K := GaussK p ArmAffineVariable
  let v := gaussVal p ArmAffineVariable
  let z : K := armAffineGaussVariable p .parameter
  let X : K := armAffineGaussVariable p .unknown
  let P : K := p
  let m := armModeSuffixAt M n
  let data := armAffineNativeData A M n z
  let centre := X - armAffineNativeOffset A M n z
  let F := frameOfCell data centre n m deleted
  change F.BulkRange p ∧ F.PolarDepth v P 1 ∧ ∀ i j, 0 ≤ v (F.normA P 1 i j)
  have hpv : PAdicVal v p := gaussVal_padicVal p ArmAffineVariable
  have hP : v P = 1 := affine_gauss_prime p
  obtain ⟨hSpan, hHeight⟩ := armNative_prime_height D M hn hp hLarge
  let realize (t : ℚ × ℕ × (ℚ × ℚ)) : ℚ × ℕ × ℚ :=
    (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T)
  have hReal (t : ℚ × ℕ × (ℚ × ℚ)) (ht : t ∈ A.collectedTerms) : realize t ∈ D.collectedTerms := by
    change realize t ∈ (A.specialize T).collectedTerms
    rw [A.collectedTerms_specialize T hT]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  have hWeight (t : ℚ × ℕ × (ℚ × ℚ)) (ht : t ∈ A.collectedTerms) :
      0 ≤ v ((t.2.2.1 : K) + z * (t.2.2.2 : K)) := by
    obtain ⟨h₁, h₂⟩ := affineWeight_den_good hCoeff t ht
    apply (le_min (lownerRatIntegral hpv _ h₁) ?_).trans (v.map_add _ _)
    rw [AddValuation.map_mul]
    exact add_nonneg (armAffineGaussVariable_nonneg p .parameter) (lownerRatIntegral hpv _ h₂)
  have hCentre : 0 ≤ v (P ^ (1 + 1) * centre) := by
    apply affine_normalized_centre hpv hP (armAffineGaussVariable_nonneg p .unknown)
      A hA M n hWeight
    intro t ht j hj
    have hr : j ≤ armModeMoveAt M n (realize t).1 + (n + 2 * armModeSuffixAt M n) := by
      change j ≤ armModeMoveAt M n t.1 + (n + 2 * armModeSuffixAt M n)
      omega
    have h := armShiftBound hp hpv t.1 (hHeight (realize t) (hReal t ht)).2.1
      (armNative_bulk_prefix_height D M hn hLarge (realize t) (hReal t ht) j hr)
    simpa only [add_comm (j : K), Nat.cast_one] using h
  have hBulk : F.BulkRange p := by
    intro a ha b hb
    have ha' := lownerLambda_node_bounds data centre n m deleted ha
    have hb' := lownerLambda_node_bounds data centre n m deleted hb
    have hs : ((n + 2 * m : ℕ) : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hSpan
    have hZ : ((a - b).natAbs : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> omega
    exact_mod_cast hZ
  have hTerms (a : RatTerm K) (ha : a ∈ data.terms) :
      ∃ t ∈ A.collectedTerms, a.shift = (t.1 : K) + (armModeMoveAt M n t.1 : K) ∧
        a.ord = t.2.1 ∧ a.coeff = (t.2.2.1 : K) + z * (t.2.2.2 : K) := by
    simp only [data, armAffineNativeData] at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    exact ⟨t, ht, by push_cast; rfl, rfl, rfl⟩
  have hPolar : F.PolarDepth v P 1 := by
    apply armFramePolarOfLocal hP hpv.nat_nonneg _ _ _ _ _ _ hCentre
    · intro a ha
      obtain ⟨t, ht, _, _, he⟩ := hTerms a ha
      rw [he]
      exact hWeight t ht
    · intro j
      simp [data, armAffineNativeData]
    · intro a ha k hk
      obtain ⟨t, ht, hs, ho, _⟩ := hTerms a ha
      have hShift : (k : K) + a.shift =
          ((k + armModeMoveAt M n t.1 : ℕ) : K) + (t.1 : K) := by
        rw [hs, Nat.cast_add]
        ac_rfl
      have h := hHeight (realize t) (hReal t ht)
      have hOrder : t.2.1 = 1 := (hA.2.2.2.1 t ht).2.2
      rw [hShift, ho, hOrder]
      exact ⟨1, armShiftBound hp hpv _ h.2.1 (h.2.2.2 k hk.le), by decide, by decide⟩
  exact ⟨hBulk, hPolar, CauchyFrame.normA_integral hP hp hpv hBulk hPolar⟩

/-- The early determinant debit holds before any fibre gain. -/
theorem armAffineNative_bulk_trivial (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hCoeff : p ∉ affineWeightBadPrimes A)
    (hLarge : (armModePrimeEnd (A.specialize T) M) ^ 2 * n < p ^ 2) (deleted : List ℕ) :
    let F := armAffineNativeFrameAt A M n deleted
      (armAffineGaussVariable p .parameter) (armAffineGaussVariable p .unknown)
    ((-((2 * F.n : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ armAffineNativeValuation A M n deleted p := by
  dsimp only
  have hp : p.Prime := Fact.out
  obtain ⟨hRange, hDepth, _⟩ := armAffineNative_bulk_normal A hA T hT M hn hCoeff hLarge deleted
  rw [armAffineNativeValuation_eq_frame]
  have hpv := gaussVal_padicVal p ArmAffineVariable
  exact CauchyFrame.v_det_lowner_ge (affine_gauss_prime p) hp hpv hRange hDepth

#print axioms armAffineNative_bulk_normal
#print axioms armAffineNative_bulk_trivial

end CatalanCore.Uniform.Content.Generic.UR
