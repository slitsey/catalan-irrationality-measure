module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineNativeLeading
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL GaussField

/-- Upon entering the folded chamber, the exact affine recentering is
integral before normalizing. Both coefficients use the same early no-pole range. -/
theorem armAffineNative_centre_integral_of_above
    (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode) (hM : M ∈ A.modes)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hCoeff : p ∉ affineWeightBadPrimes A)
    (hLarge : (armModePrimeEnd (A.specialize T) M) ^ 2 * n < p ^ 2)
    (hAbove : (lownerArmClass (A.specialize T) M
      (p : ZMod (armConductor (A.specialize T))).val).lowerEnd < (p : ℚ) / n) :
    0 ≤ gaussVal p ArmAffineVariable (armAffineGaussVariable p .unknown -
      armAffineNativeOffset A M n (armAffineGaussVariable p .parameter)) := by
  let D := A.specialize T
  have hD : D.Covers := A.specialize_covers hA T hT
  have hMD : M ∈ D.modes := hM
  have hp : p.Prime := Fact.out
  let K := GaussK p ArmAffineVariable
  let v := gaussVal p ArmAffineVariable
  let z : K := armAffineGaussVariable p .parameter
  let X : K := armAffineGaussVariable p .unknown
  have hpv : PAdicVal v p := gaussVal_padicVal p ArmAffineVariable
  have hHeight := (armNative_prime_height D M hn hp hLarge).2
  change 0 ≤ v (X - armAffineNativeOffset A M n z)
  apply v.map_le_sub (armAffineGaussVariable_nonneg p .unknown)
  rw [armAffineNativeOffset_eq_sum]
  apply v_list_sum_nonneg
  intro y hy
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  let t' : ℚ × ℕ × ℚ := (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T)
  have ht' : t' ∈ D.collectedTerms := by
    change t' ∈ (A.specialize T).collectedTerms
    rw [A.collectedTerms_specialize T hT]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  have hPref : 0 ≤ v (((List.range (armModeMoveAt M n t.1)).map fun j : ℕ =>
      (((t.1 : K) + (j : K)) ^ (t.2.1 + 1))⁻¹).sum) := by
    apply v_list_sum_nonneg
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have hNo := armNative_early_no_pole D M hD hMD hn hp hLarge hAbove t' ht' j (List.mem_range.mp hj)
    have hVal := lownerShiftUnit hpv t.1 (hHeight t' ht').2.1 j hNo
    rw [add_comm (t.1 : K), AddValuation.map_inv, AddValuation.map_pow, hVal]
    simp
  have hW : 0 ≤ v ((t.2.2.1 : K) + z * (t.2.2.2 : K)) := by
    obtain ⟨h₁, h₂⟩ := affineWeight_den_good hCoeff t ht
    apply (le_min (lownerRatIntegral hpv _ h₁) ?_).trans (v.map_add _ _)
    rw [AddValuation.map_mul]
    exact add_nonneg (armAffineGaussVariable_nonneg p .parameter) (lownerRatIntegral hpv _ h₂)
  simp only [AddValuation.map_mul]
  exact add_nonneg (add_nonneg (hpv.nat_nonneg _) hW) hPref

#print axioms armAffineNative_centre_integral_of_above

end CatalanCore.Uniform.Content.Generic.UR
