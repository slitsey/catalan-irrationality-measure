module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerPrime

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {v : AddValuation K (WithTop ℤ)}

variable (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)

theorem lownerResidue_algebraMap (a : R) (ha : 0 ≤ v (algebraMap R K a)) :
    lownerResidue hR (algebraMap R K a) ha = IsLocalRing.residue R a := by
  unfold lownerResidue
  exact congrArg (IsLocalRing.residue R)
    ((IsFractionRing.injective R K) (hR _ ha).choose_spec)

theorem lownerResidue_mul {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (hxy : 0 ≤ v (x * y)) :
    lownerResidue hR (x * y) hxy = lownerResidue hR x hx * lownerResidue hR y hy := by
  obtain ⟨a, ha⟩ := hR x hx
  obtain ⟨b, hb⟩ := hR y hy
  subst x y
  have hm : 0 ≤ v (algebraMap R K (a * b)) := by rwa [map_mul]
  calc
    _ = lownerResidue hR (algebraMap R K (a * b)) hm :=
      lownerResidue_congr hR _ _ (map_mul (algebraMap R K) a b).symm
    _ = _ := by
      rw [lownerResidue_algebraMap, lownerResidue_algebraMap, lownerResidue_algebraMap, map_mul]

theorem lownerResidue_add {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (hxy : 0 ≤ v (x + y)) :
    lownerResidue hR (x + y) hxy = lownerResidue hR x hx + lownerResidue hR y hy := by
  obtain ⟨a, ha⟩ := hR x hx
  obtain ⟨b, hb⟩ := hR y hy
  subst x y
  have hm : 0 ≤ v (algebraMap R K (a + b)) := by rwa [map_add]
  calc
    _ = lownerResidue hR (algebraMap R K (a + b)) hm :=
      lownerResidue_congr hR _ _ (map_add (algebraMap R K) a b).symm
    _ = _ := by
      rw [lownerResidue_algebraMap, lownerResidue_algebraMap, lownerResidue_algebraMap, map_add]

theorem lownerResidue_sub {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (hxy : 0 ≤ v (x - y)) :
    lownerResidue hR (x - y) hxy = lownerResidue hR x hx - lownerResidue hR y hy := by
  obtain ⟨a, ha⟩ := hR x hx
  obtain ⟨b, hb⟩ := hR y hy
  subst x y
  have hm : 0 ≤ v (algebraMap R K (a - b)) := by rwa [map_sub]
  calc
    _ = lownerResidue hR (algebraMap R K (a - b)) hm :=
      lownerResidue_congr hR _ _ (map_sub (algebraMap R K) a b).symm
    _ = _ := by
      rw [lownerResidue_algebraMap, lownerResidue_algebraMap, lownerResidue_algebraMap, map_sub]

theorem lownerResidue_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, 0 ≤ v (f i)) (hs : 0 ≤ v (∑ i ∈ s, f i)) :
    lownerResidue hR (∑ i ∈ s, f i) hs = ∑ i ∈ s.attach, lownerResidue hR (f i) (hf i i.2) := by
  classical
  let z (i : s) := (hR (f i) (hf i i.2)).choose
  have he : algebraMap R K (∑ i ∈ s.attach, z i) = ∑ i ∈ s, f i := by
    rw [map_sum, ← Finset.sum_attach s f]
    exact Finset.sum_congr rfl fun i _ => (hR (f i) (hf i i.2)).choose_spec
  unfold lownerResidue
  have hq : (hR _ hs).choose = ∑ i ∈ s.attach, z i :=
    (IsFractionRing.injective R K) ((hR _ hs).choose_spec.trans he.symm)
  rw [hq, map_sum]

theorem lownerResidue_fintype_sum {ι : Type*} [Fintype ι] (f : ι → K)
    (hf : ∀ i, 0 ≤ v (f i)) (hs : 0 ≤ v (∑ i, f i)) :
    lownerResidue hR (∑ i, f i) hs = ∑ i, lownerResidue hR (f i) (hf i) := by
  rw [lownerResidue_sum hR Finset.univ f (fun i _ => hf i)]
  exact Finset.sum_attach Finset.univ (fun i => lownerResidue hR (f i) (hf i))

theorem lownerResidue_natCast {p : ℕ} (hpv : PAdicVal v p) (a : ℕ) :
    lownerResidue hR (a : K) (hpv.nat_nonneg a) = (a : IsLocalRing.ResidueField R) := by
  have h := lownerResidue_algebraMap hR (a : R)
    (by simpa only [map_natCast] using hpv.nat_nonneg a)
  simpa only [map_natCast] using h

theorem lownerResidue_intCast {p : ℕ} (hpv : PAdicVal v p) (a : ℤ) :
    lownerResidue hR (a : K) (hpv.int_nonneg a) = (a : IsLocalRing.ResidueField R) := by
  have h := lownerResidue_algebraMap hR (a : R)
    (by simpa only [map_intCast] using hpv.int_nonneg a)
  simpa only [map_intCast] using h

theorem lownerResidue_one (h1 : 0 ≤ v (1 : K)) : lownerResidue hR (1 : K) h1 = 1 := by
  have h := lownerResidue_algebraMap hR (1 : R) (by simpa only [map_one] using h1)
  simpa only [map_one] using h

theorem lownerResidue_div {x y : K} (hx : 0 ≤ v x) (hyn : y ≠ 0)
    (hy : 0 ≤ v y) (hz : 0 ≤ v (x / y)) (hr : lownerResidue hR y hy ≠ 0) :
    lownerResidue hR (x / y) hz = lownerResidue hR x hx / lownerResidue hR y hy := by
  have hmul : (x / y) * y = x := div_mul_cancel₀ _ hyn
  apply (eq_div_iff hr).2
  rw [← lownerResidue_mul hR hz hy (by rw [hmul]; exact hx)]
  exact lownerResidue_congr hR _ hx hmul

theorem lownerResidue_nonzero
    {ϖ : R} (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    {x : K} (hx : v x = 0) :
    lownerResidue hR x (by rw [hx]) ≠ 0 := by
  intro hz
  have h := (residue_ker hϖ _).mp hz
  obtain ⟨b, hb⟩ := h
  have he := (hR x (by rw [hx])).choose_spec
  rw [hb, map_mul] at he
  rw [← he, AddValuation.map_mul, hP] at hx
  have hpos : (1 : WithTop ℤ) ≤ 1 + v (algebraMap R K b) := le_add_of_nonneg_right (hvR b)
  exact (not_le_of_gt (by norm_num : (0 : WithTop ℤ) < 1)) (hpos.trans_eq hx)

theorem lownerResidue_zero_val
    {ϖ : R} (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    {x : K} (hx : 0 ≤ v x) (h : lownerResidue hR x hx = 0) : 1 ≤ v x := by
  obtain ⟨b, hb⟩ := (residue_ker hϖ _).mp h
  have he := (hR x hx).choose_spec
  rw [hb, map_mul] at he
  rw [← he, AddValuation.map_mul, hP]
  exact le_add_of_nonneg_right (hvR b)

/-- Numbers agreeing modulo the maximal ideal have the same residue. -/
theorem lownerResidue_eq_of_sub
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    lownerResidue hR x hx = lownerResidue hR y hy := by
  have hxy : 0 ≤ v (x - y) := zero_le_one.trans h
  have hz := lownerResidue_zero hvR hR hxy h
  rw [lownerResidue_sub hR hx hy hxy] at hz
  exact sub_eq_zero.mp hz

/-- Read a specified digit after division by its uniformizer factor. -/
theorem lownerResidue_scaled_digit
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    {P z a b : K} (hP : v P = 1) (hPn : P ≠ 0) (d : ℕ)
    (ha : 0 ≤ v a) (hb : 0 ≤ v b) (hz : z = P ^ d * (a + P * b)) :
    ∃ hint : 0 ≤ v ((P ^ d)⁻¹ * z),
      lownerResidue hR _ hint = lownerResidue hR a ha := by
  have he : (P ^ d)⁻¹ * z = a + P * b := by
    rw [hz, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hPn), one_mul]
  have hPb : 1 ≤ v (P * b) := by
    rw [AddValuation.map_mul, hP]
    exact le_add_of_nonneg_right hb
  have hab : 0 ≤ v (a + P * b) := AddValuation.map_le_add (v := v) ha (zero_le_one.trans hPb)
  have hint : 0 ≤ v ((P ^ d)⁻¹ * z) := by rwa [he]
  refine ⟨hint, (lownerResidue_congr hR hint hab he).trans ?_⟩
  exact lownerResidue_eq_of_sub hR hvR hab ha (by simpa [add_comm a] using hPb)

theorem lownerNatUnitVal {p : ℕ} (hpv : PAdicVal v p) {a : ℕ} (ha : ¬ p ∣ a) :
    v (a : K) = 0 := by
  simpa only [Int.cast_natCast] using
    (lownerIntVal_zero hpv (a : ℤ) (fun h => ha (Int.natCast_dvd_natCast.mp h)))

/-- Reduce a rational with unit denominator without choosing a rational
representative for the residue. -/
theorem lownerRatIntegral {p : ℕ} (hpv : PAdicVal v p) (q : ℚ) (hd : ¬ p ∣ q.den) :
    0 ≤ v (q : K) := by
  rw [Rat.cast_def, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv,
    lownerNatUnitVal hpv hd, neg_zero, add_zero]
  exact hpv.int_nonneg q.num

theorem lownerRatDigit {p : ℕ} (hpv : PAdicVal v p)
    {ϖ : R} (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (q : ℚ) (hd : ¬ p ∣ q.den) :
    lownerResidue hR (q : K) (lownerRatIntegral hpv q hd) =
      (q.num : IsLocalRing.ResidueField R) / (q.den : IsLocalRing.ResidueField R) := by
  have hv := lownerNatUnitVal hpv hd
  have hn : (q.den : K) ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hv
    exact WithTop.top_ne_coe hv
  have hnr := lownerResidue_nonzero hR hϖ hP hvR hv
  have he : ((q.num : K) / (q.den : K)) = (q : K) := (Rat.cast_def _).symm
  have hh : 0 ≤ v ((q.num : K) / (q.den : K)) := by
    rw [he]
    exact lownerRatIntegral hpv q hd
  calc
    _ = lownerResidue hR ((q.num : K) / (q.den : K)) hh :=
      lownerResidue_congr hR _ _ he.symm
    _ = _ := by
      rw [lownerResidue_div hR (hpv.int_nonneg q.num) hn (hpv.nat_nonneg q.den) hh hnr,
        lownerResidue_intCast hR hpv, lownerResidue_natCast hR hpv]

/-- Before its first pole a rational arm is a unit at the integer increment. -/
theorem lownerShiftUnit {p : ℕ} (hpv : PAdicVal v p) (q : ℚ) (hd : ¬ p ∣ q.den) (i : ℕ)
    (hi : ¬ (p : ℤ) ∣ (q.den : ℤ) * (i : ℤ) + q.num) : v ((i : K) + (q : K)) = 0 := by
  have hq := lownerNatUnitVal hpv hd
  have hn : (q.den : K) ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hq
    exact WithTop.top_ne_coe hq
  have he : (i : K) + (q : K) = ((((q.den : ℤ) * (i : ℤ) + q.num : ℤ)) : K) / (q.den : K) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  rw [he, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hq,
    lownerIntVal_zero hpv _ hi, neg_zero, add_zero]

end
end CatalanCore.Uniform.Content.Generic.UR
