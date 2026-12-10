module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerSimpleDigits

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- Collect the regular harmonic tails at their common pole positions. -/
def lownerRegularWeight (k : Type*) [Field k] (S : CauchyScheme) (p : ℕ) [Fact p.Prime] (i : ℕ) : k :=
  ∑ a ∈ lownerActiveTerms S,
    if i + 1 < lownerShiftRep p a.1 then lownerQDigit k (S.netCoeff a.1 a.2) else 0

theorem lownerRegularHarmonic_sites (k : Type*) [Field k] (S : CauchyScheme) (p : ℕ) [Fact p.Prime]
    (t : ℕ) :
    (∑ a ∈ lownerActiveTerms S, lownerQDigit k (S.netCoeff a.1 a.2) *
        lownerReciprocalPrefix k (t + 1) (lownerShiftRep p a.1 - 1)) =
    ∑ i ∈ Finset.range (p - 1), lownerRegularWeight k S p i * ((i + (t + 1) : ℕ) : k)⁻¹ := by
  let D := Finset.range (p - 1)
  let c := fun a : ℚ × ℕ => lownerQDigit k (S.netCoeff a.1 a.2)
  let A := fun a : ℚ × ℕ => lownerShiftRep p a.1
  let f := fun i : ℕ => ((i + (t + 1) : ℕ) : k)⁻¹
  have hr (a : ℚ × ℕ) : D.filter (fun i => i + 1 < A a) = Finset.range (A a - 1) := by
    have ha : A a ≤ p := lownerShiftRep_le p a.1
    ext i
    simp only [D, Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ a ∈ lownerActiveTerms S, ∑ i ∈ D, (if i + 1 < A a then c a else 0) * f i := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change c a * (∑ i ∈ Finset.range (A a - 1), f i) = _
      rw [Finset.mul_sum, ← hr a, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [lownerRegularWeight, c, A, f, D, Finset.sum_mul]

/-- The coefficient of the collected pole is exactly the termwise
residue read, with equal arms normalized before reduction. -/
theorem lownerRegularWeight_eq_R (S : CauchyScheme) (p : ℕ) [hp : Fact p.Prime] (i : ℕ)
    (hi : i ∈ Finset.range (p - 1))
    (hs : ∀ a ∈ lownerActiveTerms S, a.2 = 1) :
    lownerRegularWeight (ZMod p) S p i = lownerR S p (-(i + 1 : ℤ)) := by
  have hip : (i : ℤ) + 1 < p := by
    have h := Finset.mem_range.mp hi
    omega
  have hz : ((-(-(i + 1 : ℤ))) % p).toNat = i + 1 := by
    rw [neg_neg, Int.emod_eq_of_lt (by omega) hip]
    omega
  unfold lownerRegularWeight lownerR
  simp only [hz]
  exact Finset.sum_congr rfl fun a ha => by simp [hs a ha]

/-- An active shift first hits its pole at p−ā. Every pole-free prefix
ends at or before that index. -/
theorem lownerPrePole_le (S : CauchyScheme) (p : ℕ) [Fact p.Prime] (t : ℕ)
    (ht : lownerPolesBelow S p (t : ℤ) = ∅)
    (a : ℚ × ℕ) (ha : a ∈ lownerActiveTerms S) (hd : ¬ p ∣ a.1.den) :
    t ≤ p - lownerShiftRep p a.1 := by
  let b := lownerShiftRep p a.1
  let m := p - b
  have hb : b ≤ p := lownerShiftRep_le p a.1
  have he : (m : ZMod p) + lownerQDigit (ZMod p) a.1 = 0 := by
    rw [← lownerShiftRep_cast p (ZMod p) a.1]
    change (m : ZMod p) + (b : ZMod p) = 0
    rw [← Nat.cast_add, show m + b = p from Nat.sub_add_cancel hb, ZMod.natCast_self]
  have hd' : (a.1.den : ZMod p) ≠ 0 := fun h =>
    hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hz := congrArg (· * (a.1.den : ZMod p)) he
  simp only [lownerQDigit, add_mul, div_mul_cancel₀ _ hd', zero_mul] at hz
  have hm : (p : ℤ) ∣ (a.1.den : ℤ) * (m : ℤ) + a.1.num := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_comm] using hz
  by_contra hn
  have hlt : m < t := Nat.lt_of_not_ge hn
  have hmem : (m, a) ∈ lownerPolesBelow S p (t : ℤ) := by
    simp [lownerPolesBelow, ha, hm, hlt]
  rw [ht] at hmem
  exact Finset.notMem_empty _ hmem

/-- A nonzero collected regular pole avoids every early node. -/
theorem lownerRegularWeight_avoids (k : Type*) [Field k] (S : CauchyScheme) (p : ℕ) [Fact p.Prime]
    (t i : ℕ) (hpole : lownerPolesBelow S p (t : ℤ) = ∅)
    (hs : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ a.1.den)
    (hn : lownerRegularWeight k S p i ≠ 0) :
    t + i + 1 < p := by
  by_contra h
  apply hn
  unfold lownerRegularWeight
  refine Finset.sum_eq_zero fun a ha => ?_
  have ha' := lownerPrePole_le S p t hpole a ha (hs a ha)
  have hb := lownerShiftRep_le p a.1
  have hia : ¬ i + 1 < lownerShiftRep p a.1 := by omega
  simp [hia]

/-- The regular rational part at an early node. -/
def lownerRegularEval {k : Type*} [Field k] (S : CauchyScheme) (p : ℕ) [Fact p.Prime] (t : k) : k :=
  ∑ i ∈ Finset.range (p - 1), lownerRegularWeight k S p i * (t + (i + 1 : ℕ))⁻¹

/-- The coefficient of the unit prefix at a class, indexed by the
prime field so it can be added to the absorbed coefficient. -/
def lownerRegularPrimeWeight (k : Type*) [Field k] (S : CauchyScheme) (p : ℕ) [Fact p.Prime]
    (σ : ZMod p) : k :=
  let i := (-σ).val
  if i = 0 then 0 else lownerRegularWeight k S p (i - 1)

theorem lownerRegularEval_prime (k : Type*) [Field k] (S : CauchyScheme) (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (t : k) :
    lownerRegularEval S p t =
      ∑ σ : ZMod p, lownerRegularPrimeWeight k S p σ * (t - (σ.val : k))⁻¹ := by
  let f (i : ℕ) : k := (if i = 0 then 0 else lownerRegularWeight k S p (i - 1)) * (t + (i : k))⁻¹
  have hval (i : Fin p) : (ZMod.finEquiv p i).val = (i : ℕ) := by
    cases p with
    | zero => exact Fin.elim0 i
    | succ p => rfl
  have hneg (σ : ZMod p) : ((-σ).val : k) = -(σ.val : k) := by
    simpa only [ZMod.castHom_apply, ZMod.natCast_val] using
      (map_neg (ZMod.castHom (dvd_refl p) k) σ)
  calc
    _ = ∑ i : Fin p, f i.val := by
      rw [Fin.sum_univ_eq_sum_range f p]
      rw [show Finset.range p = Finset.range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.out.one_le]]
      rw [Finset.sum_range_succ', show f 0 = 0 by simp [f], add_zero]
      unfold lownerRegularEval
      exact Finset.sum_congr rfl fun i _ => by simp [f]
    _ = _ := by
      let e := (ZMod.finEquiv p).toEquiv.trans (Equiv.neg (ZMod p))
      refine Fintype.sum_equiv e _ _ fun i => ?_
      change f i.val = lownerRegularPrimeWeight k S p (-ZMod.finEquiv p i) *
        (t - ((-ZMod.finEquiv p i).val : k))⁻¹
      unfold f lownerRegularPrimeWeight
      rw [neg_neg, hneg, hval, sub_neg_eq_add]

theorem lownerRegularPrimeWeight_avoids (k : Type*) [Field k] (S : CauchyScheme) (p : ℕ)
    [Fact p.Prime] [CharP k p] (t : ℕ) (σ : ZMod p)
    (ht : lownerPolesBelow S p (t : ℤ) = ∅)
    (hs : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ a.1.den)
    (hn : lownerRegularPrimeWeight k S p σ ≠ 0) :
    (t : k) ≠ (σ.val : k) := by
  let i := (-σ).val
  have hi : i ≠ 0 := by
    intro hi
    apply hn
    simp [lownerRegularPrimeWeight, ← show i = (-σ).val from rfl, hi]
  have hw : lownerRegularWeight k S p (i - 1) ≠ 0 := by
    simpa [lownerRegularPrimeWeight, ← show i = (-σ).val from rfl, hi] using hn
  have hlt := lownerRegularWeight_avoids k S p t (i - 1) ht hs hw
  have hp : t + i < p := by omega
  have hn' : ¬ p ∣ t + i := fun hd => (not_le_of_gt hp) (Nat.le_of_dvd (by omega) hd)
  have he : (i : k) = -(σ.val : k) := by
    simpa only [i, ZMod.castHom_apply, ZMod.natCast_val] using
      (map_neg (ZMod.castHom (dvd_refl p) k) σ)
  intro h
  have hz : ((t + i : ℕ) : k) = 0 := by simp [Nat.cast_add, h, he]
  exact hn' ((CharP.cast_eq_zero_iff k p _).mp hz)

/-- The complete regular harmonic read at a balanced ordinary prime. -/
theorem lownerRegularEval_harmonic (k : Type*) [Field k] (S : CauchyScheme) (p : ℕ) [Fact p.Prime]
    [CharP k p] (t : ℕ)
    (hb : ∑ a ∈ lownerActiveTerms S, lownerQDigit k (S.netCoeff a.1 a.2) = 0) :
    (∑ i ∈ Finset.range t, ∑ a ∈ lownerActiveTerms S,
      lownerQDigit k (S.netCoeff a.1 a.2) * ((i : k) + lownerQDigit k a.1)⁻¹) =
    lownerRegularEval S p (t : k) - lownerRegularEval S p (0 : k) := by
  let D := lownerActiveTerms S
  let a := fun u : ℚ × ℕ => lownerShiftRep p u.1
  let c := fun u : ℚ × ℕ => lownerQDigit k (S.netCoeff u.1 u.2)
  rw [Finset.sum_comm]
  have htail (n : ℕ) :
      (∑ u ∈ D, c u * lownerReciprocalPrefix k (n + 1) (a u - 1)) =
        lownerRegularEval S p (n : k) := by
    rw [lownerRegularHarmonic_sites]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring_nf
  have hzero := htail 0
  simp only [Nat.zero_add, Nat.cast_zero] at hzero
  calc
    _ = ∑ u ∈ D, c u * lownerReciprocalPrefix k (a u) t := by
      simp only [D, a, c, lownerReciprocalPrefix, Finset.mul_sum, Nat.cast_add, lownerShiftRep_cast]
    _ = _ := (lownerBalancedPrefix D a c (fun u _ => lownerShiftRep_pos p u.1) hb t).trans
      (congrArg₂ (· - ·) (htail t) hzero)

section Prefix

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [CharZero K] [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

open CatalanCore.Uniform.Content.Generic

theorem lownerPrePolePrefix_read {p : ℕ} [Fact p.Prime] (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (S : CauchyScheme) (t : ℕ)
    (hs : ∀ a ∈ lownerActiveTerms S, a.2 = 1 ∧ ¬ p ∣ a.1.den ∧
      ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hb : ∑ a ∈ lownerActiveTerms S, S.netCoeff a.1 a.2 = 0)
    (ht : lownerPolesBelow S p (t : ℤ) = ∅) :
    ∃ hz : 0 ≤ v ((RatData.ofTerms S.terms).f t),
      lownerResidue hR _ hz = lownerRegularEval S p (t : IsLocalRing.ResidueField R) -
        lownerRegularEval S p (0 : IsLocalRing.ResidueField R) := by
  let k := IsLocalRing.ResidueField R
  obtain ⟨hz, he⟩ := lownerSimplePrefix_regular_digit hpv hϖ hP hvR hR S t hs hb ht
  refine ⟨hz, ?_⟩
  have htail (n : ℕ) :
      (∑ a ∈ lownerActiveTerms S, lownerQDigit k (S.netCoeff a.1 a.2) *
        lownerReciprocalPrefix k (n + 1) (lownerShiftRep p a.1 - 1)) =
      lownerRegularEval S p (n : k) := by
    rw [lownerRegularHarmonic_sites]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring_nf
  have hzero := htail 0
  simp only [Nat.zero_add, Nat.cast_zero] at hzero
  exact he.trans (congrArg₂ (· - ·) (htail t) hzero)

end Prefix

end CatalanCore.Uniform.Content.Generic.UR
