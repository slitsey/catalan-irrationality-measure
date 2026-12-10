module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineGaussFrame
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes
import all CatalanCore.Uniform.Content.Generic.UR.ArmNativeExtremes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL GaussField Finset

/-- Fixed primes of the two rational coefficient lists, before reduction of
the formal parameter. -/
def affineWeightBadPrimes (A : TranslatedArmAffineDesign) : Finset ℕ :=
  A.collectedTerms.toFinset.biUnion fun t =>
    t.2.2.1.den.primeFactors ∪ t.2.2.2.den.primeFactors

theorem affineWeightBadPrimes_prime {A : TranslatedArmAffineDesign} {p : ℕ}
    (hp : p ∈ affineWeightBadPrimes A) : p.Prime := by
  obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp hp
  exact (Finset.mem_union.mp h).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors

theorem affineWeight_den_good {A : TranslatedArmAffineDesign} {p : ℕ} [Fact p.Prime]
    (hp : p ∉ affineWeightBadPrimes A) (t : ℚ × ℕ × (ℚ × ℚ)) (ht : t ∈ A.collectedTerms) :
    (¬ p ∣ t.2.2.1.den) ∧ (¬ p ∣ t.2.2.2.den) := by
  have h (hq : p ∈ t.2.2.1.den.primeFactors ∪ t.2.2.2.den.primeFactors) : False :=
    hp (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, hq⟩)
  refine ⟨fun hd => h (mem_union_left _ ?_), fun hd => h (mem_union_right _ ?_)⟩
  · exact (Fact.out : p.Prime).mem_primeFactors hd t.2.2.1.den_ne_zero
  · exact (Fact.out : p.Prime).mem_primeFactors hd t.2.2.2.den_ne_zero

theorem armAffineGaussVariable_nonneg (p : ℕ) [Fact p.Prime] (a : ArmAffineVariable) :
    0 ≤ gaussVal p ArmAffineVariable (armAffineGaussVariable p a) := by
  classical
  unfold armAffineGaussVariable
  rw [show gaussVal p ArmAffineVariable
      (algebraMap (MvPolynomial ArmAffineVariable ℚ_[p]) (GaussK p ArmAffineVariable) (MvPolynomial.X a)) =
      gv (MvPolynomial.X a : MvPolynomial ArmAffineVariable ℚ_[p]) from
    Valuation.extendToLocalization_apply_map_apply (gaussValA p ArmAffineVariable)
      (gaussValA_supp p ArmAffineVariable) (GaussK p ArmAffineVariable) (MvPolynomial.X a)]
  rw [le_gv_iff]
  intro m
  rw [MvPolynomial.coeff_X]
  split <;> simp

/-- All entries of the actual coefficientwise affine pencil are integral
above the last class endpoint, away from fixed coefficient denominator primes.
The no-pole argument uses the support geometry of any fixed legal realization. -/
theorem armAffineNative_upper_integral_at_class (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode) (hM : M ∈ A.modes)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hCoeff : p ∉ affineWeightBadPrimes A)
    (hLarge : (armModePrimeEnd (A.specialize T) M) ^ 2 * n < p ^ 2)
    (hAbove : (lownerArmClass (A.specialize T) M
      (p : ZMod (armConductor (A.specialize T))).val).upperEnd < (p : ℚ) / n)
    (deleted : List ℕ) : 0 ≤ armAffineNativeValuation A M n deleted p := by
  classical
  let D := A.specialize T
  have hD : D.Covers := A.specialize_covers hA T hT
  have hMD : M ∈ D.modes := hM
  have hp : p.Prime := Fact.out
  let K := GaussK p ArmAffineVariable
  let v := gaussVal p ArmAffineVariable
  let z : K := armAffineGaussVariable p .parameter
  let X : K := armAffineGaussVariable p .unknown
  let m := armModeSuffixAt M n
  let data : RatData K := armAffineNativeData A M n z
  let centre : K := X - armAffineNativeOffset A M n z
  let F := frameOfCell data centre n m deleted
  have hpv : PAdicVal v p := gaussVal_padicVal p ArmAffineVariable
  let u := (p : ZMod (armConductor D)).val
  have hh : (lownerArmClass D M u).upperEnd < (p : ℚ) / n := hAbove
  have hSpan := armNative_upper_span D M hD hMD hn hh
  have hHeight := (armNative_prime_height D M hn hp hLarge).2
  have hShift (t : ℚ × ℕ × (ℚ × ℚ)) (ht : t ∈ A.collectedTerms) (j : ℕ)
      (hj : j < armModeMoveAt M n t.1 + (n + 2 * m)) :
      v ((j : K) + (t.1 : K)) = 0 := by
    let t' : ℚ × ℕ × ℚ := (t.1, t.2.1, t.2.2.1 + t.2.2.2 * T)
    have ht' : t' ∈ D.collectedTerms := by
      change t' ∈ (A.specialize T).collectedTerms
      rw [A.collectedTerms_specialize T hT]
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
    exact lownerShiftUnit hpv t.1 (hHeight t' ht').2.1 j
      (armNative_upper_no_pole D M hD hMD hn hp hLarge hh t' ht' j hj)
  have hWeight (t : ℚ × ℕ × (ℚ × ℚ)) (ht : t ∈ A.collectedTerms) :
      0 ≤ v ((t.2.2.1 : K) + z * (t.2.2.2 : K)) := by
    obtain ⟨h₁, h₂⟩ := affineWeight_den_good hCoeff t ht
    have hz : 0 ≤ v z := armAffineGaussVariable_nonneg p .parameter
    apply (le_min (lownerRatIntegral hpv _ h₁) ?_).trans (v.map_add _ _)
    rw [AddValuation.map_mul]
    exact add_nonneg hz (lownerRatIntegral hpv _ h₂)
  have hCentre : 0 ≤ v centre := by
    change 0 ≤ v (X - armAffineNativeOffset A M n z)
    apply v.map_le_sub (armAffineGaussVariable_nonneg p .unknown)
    rw [armAffineNativeOffset_eq_sum]
    apply v_list_sum_nonneg
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have hPrefix : 0 ≤ v (((List.range (armModeMoveAt M n t.1)).map fun j : ℕ =>
        (((t.1 : K) + (j : K)) ^ (t.2.1 + 1))⁻¹).sum) := by
      apply v_list_sum_nonneg
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have hj' := List.mem_range.mp hj
      have hU := hShift t ht j (by omega)
      rw [add_comm (t.1 : K), AddValuation.map_inv, AddValuation.map_pow, hU]
      simp
    simp only [AddValuation.map_mul]
    exact add_nonneg (add_nonneg (hpv.nat_nonneg t.2.1) (hWeight t ht)) hPrefix
  have hTerm (a : RatTerm K) (ha : a ∈ data.terms) (j : ℕ) (hj : j < n + 2 * m) :
      0 ≤ v a.coeff ∧ v ((j : K) + a.shift) = 0 := by
    simp only [data, armAffineNativeData] at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    refine ⟨hWeight t ht, ?_⟩
    have he : (j : K) + ((t.1 + (armModeMoveAt M n t.1 : ℚ) : ℚ) : K) =
        ((j + armModeMoveAt M n t.1 : ℕ) : K) + (t.1 : K) := by
      push_cast
      ring
    change v ((j : K) + ((t.1 + (armModeMoveAt M n t.1 : ℚ) : ℚ) : K)) = 0
    rw [he]
    exact hShift t ht _ (by omega)
  have hR (j : ℕ) (hj : j < n + 2 * m) : 0 ≤ v (data.r (j : K)) := by
    rw [RatData.r]
    have hPoly : data.q = 0 := rfl
    rw [hPoly, Polynomial.eval_zero, add_zero]
    apply v_list_sum_nonneg
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc, hs⟩ := hTerm a ha j hj
    simpa [AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hs] using hc
  have hDr (j : ℕ) (hj : j < n + 2 * m) : 0 ≤ v (data.dr (j : K)) := by
    rw [RatData.dr]
    have hPoly : data.q = 0 := rfl
    rw [hPoly, Polynomial.derivative_zero, Polynomial.eval_zero, add_zero]
    apply v_list_sum_nonneg
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc, hs⟩ := hTerm a ha j hj
    simpa [AddValuation.map_mul, AddValuation.map_neg, AddValuation.map_inv, AddValuation.map_pow, hs]
      using add_nonneg (hpv.nat_nonneg a.ord) hc
  have hNode (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ t ∧ t < (n + 2 * m : ℕ) :=
    lownerLambda_node_bounds data centre n m deleted ht
  have hf (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ v (F.f t) := by
    obtain ⟨ht0, ht1⟩ := hNode t ht
    rw [← Int.toNat_of_nonneg ht0, frameOfCell_f]
    exact v.map_le_sum fun j hj => hR j ((Finset.mem_range.mp hj).trans (by omega))
  rw [armAffineNativeValuation_eq_frame]
  change 0 ≤ v F.lowner.det
  apply v_det_nonneg
  intro i j
  have hI := CauchyFrame.xs_mem_nodes F i
  have hJ := CauchyFrame.ys_mem_nodes F j
  by_cases he : F.xs i = F.ys j
  · rw [CauchyFrame.lowner_apply_diag _ _ _ he]
    obtain ⟨ht0, ht1⟩ := hNode _ hI
    rw [← Int.toNat_of_nonneg ht0, frameOfCell_d, mul_one, sub_zero]
    exact (le_min hCentre (v.map_le_sum fun k hk =>
      hDr k ((Finset.mem_range.mp hk).trans (by omega)))).trans (v.map_add _ _)
  · have hGap : |F.ys j - F.xs i| < (p : ℤ) := by
      have hspan : ((n + 2 * m : ℕ) : ℤ) < p := by exact_mod_cast hSpan
      have hi := hNode _ hI
      have hj := hNode _ hJ
      rw [abs_lt]
      constructor <;> omega
    have hUnit := lownerIntVal_zero hpv (F.ys j - F.xs i) fun hd =>
      he (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hGap)).symm
    rw [CauchyFrame.lowner_apply_ne _ _ _ he, AddValuation.map_mul, AddValuation.map_inv,
      hUnit, neg_zero, zero_add]
    exact v.map_le_sub (hf _ hJ) (hf _ hI)

/-- The mode-wide upper bound implies each class's no-pole upper bound. -/
theorem armAffineNative_upper_integral (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (T : ℚ) (hT : A.PreservesSupport T) (M : TranslatedArmMode) (hM : M ∈ A.modes)
    {n p : ℕ} [Fact p.Prime] (hn : 0 < n) (hCoeff : p ∉ affineWeightBadPrimes A)
    (hLarge : (armModePrimeEnd (A.specialize T) M) ^ 2 * n < p ^ 2)
    (hAbove : (armModePrimeEnd (A.specialize T) M : ℚ) < (p : ℚ) / n)
    (deleted : List ℕ) : 0 ≤ armAffineNativeValuation A M n deleted p := by
  let D := A.specialize T
  let u := (p : ZMod (armConductor D)).val
  have hD := A.specialize_covers hA T hT
  have hMD : M ∈ D.modes := hM
  have hh : (lownerArmClass D M u).upperEnd < (p : ℚ) / n :=
    (armModeClass_domain D M u (hD.2.2.2.2.2 M hMD)).2.2.trans_lt hAbove
  exact armAffineNative_upper_integral_at_class A hA T hT M hM hn hCoeff hLarge hh deleted

#print axioms armAffineNative_upper_integral_at_class
#print axioms affineWeightBadPrimes_prime
#print axioms armAffineGaussVariable_nonneg
#print axioms armAffineNative_upper_integral

end CatalanCore.Uniform.Content.Generic.UR
