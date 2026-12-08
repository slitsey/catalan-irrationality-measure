module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaSpecialize
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)} {p : ℕ}
  (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
  (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
  (hR : ∀ x : K, 0 ≤ v x → ∃ y : R, algebraMap R K y = x)

local notation "k" => IsLocalRing.ResidueField R

include hpv hϖ hP hvR hR

theorem lownerLambda_specialize_sub (a b : ℚ)
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) (hab : ¬ p ∣ (a - b).den) :
    lownerQDigit k (a - b) = lownerQDigit k a - lownerQDigit k b := by
  have ha' := lownerRatIntegral hpv a ha
  have hb' := lownerRatIntegral hpv b hb
  have hab' := lownerRatIntegral hpv (a - b) hab
  have he : (↑(a - b) : K) = (a : K) - (b : K) := Rat.cast_sub _ _
  have hsub : 0 ≤ v ((a : K) - (b : K)) := he ▸ hab'
  calc
    _ = lownerResidue hR _ hab' := (lownerRatDigit hR hpv hϖ hP hvR _ hab).symm
    _ = lownerResidue hR _ hsub := lownerResidue_congr hR hab' hsub he
    _ = _ := by
      rw [lownerResidue_sub hR ha' hb' hsub, lownerRatDigit hR hpv hϖ hP hvR _ ha,
        lownerRatDigit hR hpv hϖ hP hvR _ hb]
      rfl

theorem lownerLambda_specialize_add (a b : ℚ)
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) (hab : ¬ p ∣ (a + b).den) :
    lownerQDigit k (a + b) = lownerQDigit k a + lownerQDigit k b := by
  have ha' := lownerRatIntegral hpv a ha
  have hb' := lownerRatIntegral hpv b hb
  have hab' := lownerRatIntegral hpv (a + b) hab
  have he : (↑(a + b) : K) = (a : K) + (b : K) := Rat.cast_add _ _
  have hadd : 0 ≤ v ((a : K) + (b : K)) := he ▸ hab'
  calc
    _ = lownerResidue hR _ hab' := (lownerRatDigit hR hpv hϖ hP hvR _ hab).symm
    _ = lownerResidue hR _ hadd := lownerResidue_congr hR hab' hadd he
    _ = _ := by
      rw [lownerResidue_add hR ha' hb' hadd, lownerRatDigit hR hpv hϖ hP hvR _ ha,
        lownerRatDigit hR hpv hϖ hP hvR _ hb]
      rfl

theorem lownerLambda_specialize_sum {ι : Type*} (hp : p.Prime) (I : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ I, ¬ p ∣ (f i).den) :
    lownerQDigit k (∑ i ∈ I, f i) = ∑ i ∈ I, lownerQDigit k (f i) := by
  classical
  have hden (J : Finset ι) (hJ : J ⊆ I) : ¬ p ∣ (∑ i ∈ J, f i).den := by
    intro he
    have hprod := he.trans (Rat.den_sum_dvd_prod_den J f)
    obtain ⟨i, hi, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
    exact hf i (hJ hi) hd
  have hsum (J : Finset ι) (hJ : J ⊆ I) :
      lownerQDigit k (∑ i ∈ J, f i) = ∑ i ∈ J, lownerQDigit k (f i) := by
    induction J using Finset.induction_on with
    | empty => simp [lownerQDigit]
    | @insert i J hi ih =>
      have hsub : J ⊆ I := (Finset.subset_insert i J).trans hJ
      have hadd := hden (insert i J) hJ
      rw [Finset.sum_insert hi] at hadd
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        lownerLambda_specialize_add hpv hϖ hP hvR hR _ _
          (hf i (hJ (Finset.mem_insert_self _ _))) (hden J hsub) hadd, ih hsub]
  exact hsum I Finset.Subset.rfl

/-- The unit denominator in a first-form divided difference is the
period-index difference itself. -/
theorem lownerLambda_specialize_period_div (q : ℚ) (j : ℤ)
    (hq : ¬ p ∣ q.den) (hj : ¬ (p : ℤ) ∣ j) (hdiv : ¬ p ∣ (q / (j : ℚ)).den) :
    lownerQDigit k (q / (j : ℚ)) = lownerQDigit k q / (j : k) := by
  have hvj := lownerIntVal_zero hpv j hj
  have hvq := lownerRatIntegral hpv q hq
  have hqj := lownerRatIntegral hpv (q / (j : ℚ)) hdiv
  have hj0 : (j : K) ≠ 0 := by
    intro he
    rw [he, AddValuation.map_zero] at hvj
    exact WithTop.top_ne_coe hvj
  have he : (↑(q / (j : ℚ)) : K) = (q : K) / (j : K) := by push_cast; rfl
  have hi : 0 ≤ v ((q : K) / (j : K)) := he ▸ hqj
  have hjres := lownerResidue_nonzero hR hϖ hP hvR hvj
  calc
    _ = lownerResidue hR _ hqj := (lownerRatDigit hR hpv hϖ hP hvR _ hdiv).symm
    _ = lownerResidue hR _ hi := lownerResidue_congr hR hqj hi he
    _ = _ := by
      rw [lownerResidue_div hR hvq hj0 hvj.ge hi hjres, lownerResidue_intCast hR hpv,
        lownerRatDigit hR hpv hϖ hP hvR _ hq]
      rfl

end

end CatalanCore.Uniform.Content.Generic.UR
