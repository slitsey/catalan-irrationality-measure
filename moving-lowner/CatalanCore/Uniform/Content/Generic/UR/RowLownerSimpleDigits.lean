module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerReduction
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTerms
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerResidues

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

variable {p : ℕ} (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
  (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
  (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)

include hpv hϖ hP hvR hR

/-- The residue of a single simple arm away from a pole. -/
theorem lownerSimpleArm_digit (s c : ℚ) (i : ℕ)
    (hs : ¬ p ∣ s.den) (hc : ¬ p ∣ c.den)
    (hn : ¬ (p : ℤ) ∣ (s.den : ℤ) * (i : ℤ) + s.num) :
    ∃ hz : 0 ≤ v ((c : K) * ((i : K) + (s : K))⁻¹),
      lownerResidue hR _ hz = lownerQDigit (IsLocalRing.ResidueField R) c *
        ((i : IsLocalRing.ResidueField R) + lownerQDigit (IsLocalRing.ResidueField R) s)⁻¹ := by
  have hs0 := lownerRatIntegral hpv s hs
  have hc0 := lownerRatIntegral hpv c hc
  have hi := hpv.nat_nonneg i
  have hsi := lownerShiftUnit hpv s hs i hn
  have hsi0 : 0 ≤ v ((i : K) + (s : K)) := by rw [hsi]
  have hsi1 : ((i : K) + (s : K)) ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hsi
    exact WithTop.top_ne_coe hsi
  have hcsi : 0 ≤ v ((c : K) * ((i : K) + (s : K))⁻¹) := by
    rw [AddValuation.map_mul, AddValuation.map_inv, hsi, neg_zero, add_zero]
    exact hc0
  refine ⟨hcsi, ?_⟩
  have hq := lownerResidue_div hR hc0 hsi1 hsi0 (by simpa only [div_eq_mul_inv] using hcsi)
    (lownerResidue_nonzero hR hϖ hP hvR hsi)
  simp only [div_eq_mul_inv] at hq
  rw [hq, lownerResidue_add hR hi hs0 hsi0, lownerResidue_natCast hR hpv,
    lownerRatDigit hR hpv hϖ hP hvR c hc, lownerRatDigit hR hpv hϖ hP hvR s hs]
  rfl

/-- Before the first pole, reducing the compiled rational increment gives
the sum of its unit simple fractions. -/
theorem lownerSimpleIncrement_digit (S : CauchyScheme) (i : ℕ)
    (hs : ∀ t ∈ lownerActiveTerms S, t.2 = 1 ∧ ¬ p ∣ t.1.den ∧
      ¬ p ∣ (S.netCoeff t.1 t.2).den)
    (hn : ∀ t ∈ lownerActiveTerms S, ¬ (p : ℤ) ∣ (t.1.den : ℤ) * (i : ℤ) + t.1.num) :
    ∃ hz : 0 ≤ v ((RatData.ofTerms S.terms).r (i : K)),
      lownerResidue hR _ hz =
        ∑ t ∈ lownerActiveTerms S, lownerQDigit (IsLocalRing.ResidueField R) (S.netCoeff t.1 t.2) *
          ((i : IsLocalRing.ResidueField R) + lownerQDigit (IsLocalRing.ResidueField R) t.1)⁻¹ := by
  let f := fun t : ℚ × ℕ => (S.netCoeff t.1 t.2 : K) * ((i : K) + (t.1 : K))⁻¹
  let g := fun t : ℚ × ℕ => lownerQDigit (IsLocalRing.ResidueField R) (S.netCoeff t.1 t.2) *
    ((i : IsLocalRing.ResidueField R) + lownerQDigit (IsLocalRing.ResidueField R) t.1)⁻¹
  have he : (RatData.ofTerms S.terms).r (i : K) = ∑ t ∈ lownerActiveTerms S, f t := by
    rw [lownerGrouped_eval]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp [f, (hs t ht).1]
  have hstep (t : ℚ × ℕ) (ht : t ∈ lownerActiveTerms S) :
      ∃ hz : 0 ≤ v (f t), lownerResidue hR _ hz = g t :=
    lownerSimpleArm_digit hpv hϖ hP hvR hR t.1 _ i (hs t ht).2.1 (hs t ht).2.2 (hn t ht)
  have hf (t : ℚ × ℕ) (ht : t ∈ lownerActiveTerms S) := (hstep t ht).choose
  have hsum : 0 ≤ v (∑ t ∈ lownerActiveTerms S, f t) := AddValuation.map_le_sum v hf
  have hint : 0 ≤ v ((RatData.ofTerms S.terms).r (i : K)) := by rwa [he]
  refine ⟨hint, ?_⟩
  calc
    _ = lownerResidue hR _ hsum := lownerResidue_congr hR _ _ he
    _ = ∑ t ∈ (lownerActiveTerms S).attach, g t := by
      rw [lownerResidue_sum hR _ _ hf]
      exact Finset.sum_congr rfl fun t _ => (hstep t t.2).choose_spec
    _ = _ := Finset.sum_attach _ g

/-- The actual pre-pole prefix reduces to the sum of the regular
increments, on every prefix with no active pole. -/
theorem lownerSimplePrefix_digit (S : CauchyScheme) (n : ℕ)
    (hs : ∀ t ∈ lownerActiveTerms S, t.2 = 1 ∧ ¬ p ∣ t.1.den ∧
      ¬ p ∣ (S.netCoeff t.1 t.2).den)
    (hn : lownerPolesBelow S p (n : ℤ) = ∅) :
    ∃ hz : 0 ≤ v ((RatData.ofTerms S.terms).f n),
      lownerResidue hR _ hz =
        ∑ i ∈ Finset.range n, ∑ t ∈ lownerActiveTerms S,
          lownerQDigit (IsLocalRing.ResidueField R) (S.netCoeff t.1 t.2) *
            ((i : IsLocalRing.ResidueField R) + lownerQDigit (IsLocalRing.ResidueField R) t.1)⁻¹ := by
  have hunit (i : ℕ) (hi : i ∈ Finset.range n) (t : ℚ × ℕ) (ht : t ∈ lownerActiveTerms S) :
      ¬ (p : ℤ) ∣ (t.1.den : ℤ) * (i : ℤ) + t.1.num := by
    intro h
    have hmem : (i, t) ∈ lownerPolesBelow S p (n : ℤ) := by
      simp [lownerPolesBelow, hi, ht, h]
    rw [hn] at hmem
    exact Finset.notMem_empty _ hmem
  let f := fun i : ℕ => (RatData.ofTerms S.terms).r (i : K)
  let g := fun i : ℕ => ∑ t ∈ lownerActiveTerms S,
    lownerQDigit (IsLocalRing.ResidueField R) (S.netCoeff t.1 t.2) *
      ((i : IsLocalRing.ResidueField R) + lownerQDigit (IsLocalRing.ResidueField R) t.1)⁻¹
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) :
      ∃ hz : 0 ≤ v (f i), lownerResidue hR _ hz = g i :=
    lownerSimpleIncrement_digit hpv hϖ hP hvR hR S i hs (hunit i hi)
  have hf (i : ℕ) (hi : i ∈ Finset.range n) := (hstep i hi).choose
  have hsum : 0 ≤ v (∑ i ∈ Finset.range n, f i) := AddValuation.map_le_sum v hf
  refine ⟨hsum, ?_⟩
  change lownerResidue hR (∑ i ∈ Finset.range n, f i) hsum = ∑ i ∈ Finset.range n, g i
  rw [lownerResidue_sum hR _ _ hf, ← Finset.sum_attach (Finset.range n) g]
  exact Finset.sum_congr rfl fun i _ => (hstep i i.2).choose_spec

/-- The coefficient balance is preserved by reduction at an
ordinary prime. -/
theorem lownerBalancedCoeffs_digit (S : CauchyScheme)
    (hc : ∀ t ∈ lownerActiveTerms S, ¬ p ∣ (S.netCoeff t.1 t.2).den)
    (hb : ∑ t ∈ lownerActiveTerms S, S.netCoeff t.1 t.2 = 0) :
    (∑ t ∈ lownerActiveTerms S,
      lownerQDigit (IsLocalRing.ResidueField R) (S.netCoeff t.1 t.2)) = 0 := by
  let f := fun t : ℚ × ℕ => (S.netCoeff t.1 t.2 : K)
  let g := fun t : ℚ × ℕ => lownerQDigit (IsLocalRing.ResidueField R) (S.netCoeff t.1 t.2)
  have hf (t : ℚ × ℕ) (ht : t ∈ lownerActiveTerms S) : 0 ≤ v (f t) :=
    lownerRatIntegral hpv _ (hc t ht)
  have hf0 : ∑ t ∈ lownerActiveTerms S, f t = 0 := by
    have he := congrArg (fun q : ℚ => (q : K)) hb
    simpa [f, Rat.cast_sum] using he
  have hsum : 0 ≤ v (∑ t ∈ lownerActiveTerms S, f t) := AddValuation.map_le_sum v hf
  have h0 : lownerResidue hR (∑ t ∈ lownerActiveTerms S, f t) hsum = 0 := by
    have hz : 0 ≤ v (algebraMap R K (0 : R)) := hvR 0
    calc
      _ = lownerResidue hR (algebraMap R K (0 : R)) hz :=
        lownerResidue_congr hR _ _ (by rw [hf0, map_zero])
      _ = _ := by rw [lownerResidue_algebraMap, map_zero]
  rw [lownerResidue_sum hR _ _ hf] at h0
  change (∑ t ∈ lownerActiveTerms S, g t) = 0
  rw [← Finset.sum_attach (lownerActiveTerms S) g, ← h0]
  exact Finset.sum_congr rfl fun t _ =>
    (lownerRatDigit hR hpv hϖ hP hvR _ (hc t t.2)).symm

/-- On pre-pole prefixes the actual reduced value is the rational
harmonic tail plus the constant in L2.1. -/
theorem lownerSimplePrefix_regular_digit [Fact p.Prime] (S : CauchyScheme) (n : ℕ)
    (hs : ∀ t ∈ lownerActiveTerms S, t.2 = 1 ∧ ¬ p ∣ t.1.den ∧
      ¬ p ∣ (S.netCoeff t.1 t.2).den)
    (hb : ∑ t ∈ lownerActiveTerms S, S.netCoeff t.1 t.2 = 0)
    (hn : lownerPolesBelow S p (n : ℤ) = ∅) :
    ∃ hz : 0 ≤ v ((RatData.ofTerms S.terms).f n),
      lownerResidue hR _ hz =
        (∑ t ∈ lownerActiveTerms S,
          lownerQDigit (IsLocalRing.ResidueField R) (S.netCoeff t.1 t.2) *
            lownerReciprocalPrefix (IsLocalRing.ResidueField R)
              (n + 1) (lownerShiftRep p t.1 - 1)) -
        (∑ t ∈ lownerActiveTerms S,
          lownerQDigit (IsLocalRing.ResidueField R) (S.netCoeff t.1 t.2) *
            lownerReciprocalPrefix (IsLocalRing.ResidueField R) 1 (lownerShiftRep p t.1 - 1)) := by
  let k := IsLocalRing.ResidueField R
  have hp : p.Prime := Fact.out
  letI : CharP k p := lownerResidueChar hp (lownerPrime_irreducible hp hpv hϖ hP hvR)
  obtain ⟨hint, hprefix⟩ := lownerSimplePrefix_digit hpv hϖ hP hvR hR S n hs hn
  refine ⟨hint, ?_⟩
  rw [hprefix, Finset.sum_comm]
  let a := fun t : ℚ × ℕ => lownerShiftRep p t.1
  let c := fun t : ℚ × ℕ => lownerQDigit k (S.netCoeff t.1 t.2)
  calc
    _ = ∑ t ∈ lownerActiveTerms S, c t * lownerReciprocalPrefix k (a t) n := by
      simp only [a, c, lownerReciprocalPrefix, Finset.mul_sum, Nat.cast_add, lownerShiftRep_cast]
      rfl
    _ = _ := lownerBalancedPrefix (lownerActiveTerms S) a c
      (fun t _ => lownerShiftRep_pos p t.1)
      (lownerBalancedCoeffs_digit hpv hϖ hP hvR hR S (fun t ht => (hs t ht).2.2) hb) n

end
end CatalanCore.Uniform.Content.Generic.UR
