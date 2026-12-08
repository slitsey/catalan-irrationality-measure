module

public import CatalanCore.Uniform.Content.Generic.HOL.Local
public import CatalanCore.Uniform.Content.Generic.HOL.HGFinite
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Content

@[expose] public section

/-!
# Bad primes with causes over `ℚ` (Lemma S4; ledger entry C07)

`wild` covers the exponents at every singular point: `0`, `∞` and the finite points.
See `BadPrimes` for `sPoly` and `Local` for the finite-point exponents.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

/-! ### Bad primes over `ℚ` -/

/-- The lcm of the denominators of the coefficients of `s`. -/
def denLcm (s : ℚ[X]) : ℕ := s.support.lcm fun i => (s.coeff i).den

/-- `s` scaled to integer coefficients: `Σ_i (denLcm s · s_i) x^i`. -/
def intScaled (s : ℚ[X]) : ℤ[X] :=
  ∑ i ∈ s.support, Polynomial.C ((s.coeff i * (denLcm s : ℚ)).num) * Polynomial.X ^ i

/-- The primitive integral form `s̃` of `s` (Lemma S4). -/
def primForm (s : ℚ[X]) : ℤ[X] := (intScaled s).primPart

/-- Prime `p` is bad for the cause `c` (Lemma S4), for a recurrence over `ℚ` and a list of evaluation
points.  The exponents at the finite singular points are not included (see the module doc). -/
def Recurrence.BadAt (R : Recurrence ℚ) (evalPts : List ℚ) (p : ℕ) : BadCause → Prop
  | .wild => (∃ ρ ∈ R.exps0 + R.expsInf, p ∣ ρ.den) ∨ R.BadWildFinite p
  | .toInf => (p : ℤ) ∣ (primForm R.sPoly).leadingCoeff
  | .toZero => (p : ℤ) ∣ (primForm R.sPoly).coeff 0
  | .collision => (p : ℤ) ∣ Polynomial.discr (primForm R.sPoly)
  | .evalPoint => ∃ e ∈ evalPts,
      p ∣ (((primForm R.sPoly).map (Int.castRingHom ℚ)).eval e).num.natAbs ∨
        p ∣ e.num.natAbs ∨ p ∣ e.den

/-- `p` is a bad prime of `R` (some cause applies). -/
def Recurrence.BadPrime (R : Recurrence ℚ) (evalPts : List ℚ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ c, R.BadAt evalPts p c

/-! ### Base change of the local exponents -/

theorem natTrailingDegree_map_inj {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (hf : Function.Injective f) (p : R[X]) : (p.map f).natTrailingDegree = p.natTrailingDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · have hp' : p.map f ≠ 0 := by
      intro h; apply hp; exact (Polynomial.map_injective f hf) (by simpa using h)
    apply le_antisymm
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [Polynomial.coeff_map]
      intro h
      exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp ((map_eq_zero_iff f hf).mp h)
    · apply Polynomial.le_natTrailingDegree hp'
      intro k hk
      rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk, map_zero]

section BaseChange

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

theorem ThetaOperator.localTaylor_map (Op : ThetaOperator K) (x0 : K) (i : ℕ) :
    Op.localTaylor (algebraMap K L x0) i = (Polynomial.taylor x0 (Op.dForm i)).map (algebraMap K L) := by
  unfold ThetaOperator.localTaylor
  rw [Polynomial.map_taylor]

theorem ThetaOperator.localShift_map (Op : ThetaOperator K) (x0 : K) :
    Op.localShift (algebraMap K L x0) = Op.localShift x0 := by
  unfold ThetaOperator.localShift
  have : ∀ i, (Op.localTaylor (algebraMap K L x0) i).natTrailingDegree =
      (Op.localTaylor x0 i).natTrailingDegree := by
    intro i
    rw [ThetaOperator.localTaylor_map, natTrailingDegree_map_inj _ (algebraMap K L).injective,
      ThetaOperator.localTaylor_id]
  simp only [this]

theorem ThetaOperator.localIndicial_map (Op : ThetaOperator K) (x0 : K) :
    Op.localIndicial (algebraMap K L x0) = (Op.localIndicial x0).map (algebraMap K L) := by
  unfold ThetaOperator.localIndicial
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map, ThetaOperator.localShift_map,
    ThetaOperator.localTaylor_map]
  congr 1
  split_ifs
  · rw [Polynomial.coeff_map, ThetaOperator.localTaylor_id]
  · simp

/-- A rational exponent at the image of a base point is an exponent at the base point. -/
theorem ThetaOperator.mem_localExps_of_map (Op : ThetaOperator K) (x0 : K) {ρ : K}
    (h : algebraMap K L ρ ∈ Op.localExps (algebraMap K L x0)) : ρ ∈ Op.localExps x0 := by
  unfold ThetaOperator.localExps at *
  rw [Polynomial.mem_roots'] at h ⊢
  rw [Op.localIndicial_map x0] at h
  obtain ⟨hne, hroot⟩ := h
  refine ⟨fun h0 => hne (by rw [h0]; simp), ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply] at hroot
  exact (map_eq_zero_iff _ (algebraMap K L).injective).mp (by simpa using hroot)

end BaseChange

/-- A prime dividing the denominator of a sum divides a summand's denominator. -/
theorem exists_den_of_sum_den (p : ℕ) (hp : p.Prime) (s : Multiset ℚ) (h : p ∣ s.sum.den) :
    ∃ q ∈ s, p ∣ q.den := by
  induction s using Multiset.induction_on with
  | empty => simp at h; exact (hp.one_lt.ne' h).elim
  | cons a s ih =>
    rw [Multiset.sum_cons] at h
    have := (hp.dvd_mul).mp (dvd_trans h (Rat.add_den_dvd a s.sum))
    rcases this with h1 | h1
    · exact ⟨a, Multiset.mem_cons_self a s, h1⟩
    · obtain ⟨q, hq, hq'⟩ := ih h1
      exact ⟨q, Multiset.mem_cons_of_mem hq, hq'⟩

/-- **Folded `wild` for an order-1 term**: the exponents at `0`, `∞` and at the finite singular point
`1/Z` add no new prime to "`p` divides a denominator of `α` or `β`" (the Fuchs exponent
`Σβ - Σα - 1` has its denominator primes among theirs). -/
theorem HGData.badAt_wild (D : HGData ℚ) (hZ : D.Z ≠ 0) (hpos : 0 < Multiset.card D.alpha)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) (E : List ℚ) (p : ℕ) (hp : p.Prime) :
    D.recur.BadAt E p .wild ↔ (∃ a ∈ D.alpha, p ∣ a.den) ∨ ∃ b ∈ D.beta, p ∣ b.den := by
  have h0 : D.recur.exps0 = D.beta.map fun b => 1 - b := D.exps0
  have hi : D.recur.expsInf = D.alpha := D.expsInf hZ
  have h1 : ∀ b : ℚ, (1 - b).den = b.den := fun b => by simpa using Rat.intCast_sub_den 1 b
  have hmain : (∃ ρ ∈ D.recur.exps0 + D.recur.expsInf, p ∣ ρ.den) ↔
      (∃ a ∈ D.alpha, p ∣ a.den) ∨ ∃ b ∈ D.beta, p ∣ b.den := by
    rw [h0, hi]
    simp only [Multiset.mem_add, Multiset.mem_map]
    constructor
    · rintro ⟨ρ, (⟨b, hb, rfl⟩ | ha), hp⟩
      · right; exact ⟨b, hb, by simpa [h1] using hp⟩
      · left; exact ⟨ρ, ha, hp⟩
    · rintro (⟨a, ha, hp⟩ | ⟨b, hb, hp⟩)
      · exact ⟨a, Or.inr ha, hp⟩
      · exact ⟨1 - b, Or.inl ⟨b, hb, rfl⟩, by simpa [h1] using hp⟩
  have hfin : D.recur.BadWildFinite p → (∃ a ∈ D.alpha, p ∣ a.den) ∨ ∃ b ∈ D.beta, p ∣ b.den := by
    -- the finite-point exponents
    obtain ⟨m, hm⟩ : ∃ m, Multiset.card D.alpha = m + 1 := ⟨Multiset.card D.alpha - 1, by omega⟩
    have hβ : Multiset.card D.beta = m + 1 := by rw [← hc, hm]
    rintro ⟨x0, hx0, ρ, hρ, hden⟩
    have hs := D.sPoly_eq hZ hc
    rw [hs] at hx0
    have hx0' : x0 = algebraMap ℚ (AlgebraicClosure ℚ) D.Z⁻¹ := by
      simp only [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hx0
      have hm1 : algebraMap ℚ (AlgebraicClosure ℚ) D.Z * x0 = 1 := by linear_combination -hx0
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right hm1
    have hρ' : algebraMap ℚ (AlgebraicClosure ℚ) ρ ∈ D.recur.dual.localExps
        (algebraMap ℚ (AlgebraicClosure ℚ) D.Z⁻¹) := by
      rw [← hx0']; exact hρ
    have hρ'' := D.recur.dual.mem_localExps_of_map _ hρ'
    have hfe := D.finiteExps_eq hZ hm hβ
    have hρ3 : ρ ∈ D.recur.finiteExps D.Z⁻¹ := hρ''
    rw [hfe, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hρ3
    rcases hρ3 with ⟨j, _, rfl⟩ | rfl
    · simp at hden
      exact (hp.one_lt.ne' hden).elim
    · have hsum : (D.beta + D.alpha.map (fun a => -a) + {(-1 : ℚ)}).sum =
          D.beta.sum - D.alpha.sum - 1 := by
        simp only [Multiset.sum_add, Multiset.sum_singleton]
        have : (D.alpha.map fun a => -a).sum = -D.alpha.sum := by
          induction D.alpha using Multiset.induction_on with
          | empty => simp
          | cons a s ih => simp [Multiset.sum_cons, ih, add_comm]
        rw [this]; ring
      rw [← hsum] at hden
      obtain ⟨q, hq, hq'⟩ := exists_den_of_sum_den p hp _ hden
      simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hq
      rcases hq with (hq | ⟨a, ha, rfl⟩) | rfl
      · exact Or.inr ⟨q, hq, hq'⟩
      · exact Or.inl ⟨a, ha, by simpa using hq'⟩
      · simp at hq'; exact (hp.one_lt.ne' hq').elim
  show ((∃ ρ ∈ D.recur.exps0 + D.recur.expsInf, p ∣ ρ.den) ∨ D.recur.BadWildFinite p) ↔ _
  rw [hmain]
  exact ⟨fun h => h.elim id hfin, Or.inl⟩

/-! ### The order-1 design primes (Lemma S4, HG) -/

/-- The primitive integral form of `1 - Z x` is `den Z - num Z · x`. -/
theorem primForm_lin (Z : ℚ) (hZ : Z ≠ 0) :
    primForm (1 - Polynomial.C Z * Polynomial.X) =
      Polynomial.C (-Z.num) * Polynomial.X + Polynomial.C (Z.den : ℤ) := by
  set s : ℚ[X] := 1 - Polynomial.C Z * Polynomial.X with hs
  have hc0 : s.coeff 0 = 1 := by simp [hs]
  have hc1 : s.coeff 1 = -Z := by simp [hs, Polynomial.coeff_one, Polynomial.coeff_C_mul]
  have hsupp : s.support = {0, 1} := by
    ext i
    rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i
      · simp [hc0]
      · simp [hc1, hZ]
    · have : s.coeff i = 0 := by
        rw [hs, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, if_neg (by omega), if_neg (by omega)]
        ring
      rw [this]
      constructor
      · intro h; exact absurd rfl h
      · rintro (rfl | rfl) <;> omega
  have hd : denLcm s = Z.den := by
    unfold denLcm
    rw [hsupp, Finset.lcm_insert, Finset.lcm_singleton, hc0, hc1]
    simp
  have hI : intScaled s = Polynomial.C (-Z.num) * Polynomial.X + Polynomial.C (Z.den : ℤ) := by
    unfold intScaled
    rw [hsupp, hd, Finset.sum_pair (by norm_num), hc0, hc1]
    have e1 : ((1 : ℚ) * (Z.den : ℚ)).num = (Z.den : ℤ) := by simp
    have e2 : ((-Z) * (Z.den : ℚ)).num = -Z.num := by
      have : (-Z) * (Z.den : ℚ) = ((-Z.num : ℤ) : ℚ) := by
        rw [neg_mul, Rat.mul_den_eq_num]; simp
      rw [this, Rat.num_intCast]
    rw [e1, e2]; simp; ring
  have hcop : IsCoprime Z.num (Z.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact Z.reduced
  have hprim : (Polynomial.C (-Z.num) * Polynomial.X + Polynomial.C (Z.den : ℤ)).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h0 := hr 0
    have h1 := hr 1
    simp at h0 h1
    exact hcop.isUnit_of_dvd' (by simpa using h1) h0
  unfold primForm
  rw [hI]
  exact hprim.primPart_eq

theorem HGData.primForm_sPoly (D : HGData ℚ) (hZ : D.Z ≠ 0)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) :
    primForm D.recur.sPoly =
      Polynomial.C (-D.Z.num) * Polynomial.X + Polynomial.C (D.Z.den : ℤ) := by
  rw [D.sPoly_eq hZ hc]; exact primForm_lin D.Z hZ

/-- **Design primes of an order-1 term** (Lemma S4, HG): for a balanced term with `Z ≠ 0`, the bad
primes of the recurrence (evaluation point `1`) are exactly the design primes `p ∣ num Z`, `den Z`,
`num (1 - Z)`, or a denominator of `α`, `β`; by cause: `toInf ↔ p ∣ num Z`, `toZero ↔ p ∣ den Z`,
`evalPoint ↔ p ∣ num (1 - Z)`, `collision` never, `wild ↔` the exponent denominators. -/
theorem HGData.badAt_toInf (D : HGData ℚ) (hZ : D.Z ≠ 0)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) (E : List ℚ) (p : ℕ) :
    D.recur.BadAt E p .toInf ↔ p ∣ D.Z.num.natAbs := by
  show (p : ℤ) ∣ (primForm D.recur.sPoly).leadingCoeff ↔ _
  rw [D.primForm_sPoly hZ hc, Polynomial.leadingCoeff_linear (by simpa using hZ), Int.natCast_dvd,
    Int.natAbs_neg]

theorem HGData.badAt_toZero (D : HGData ℚ) (hZ : D.Z ≠ 0)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) (E : List ℚ) (p : ℕ) :
    D.recur.BadAt E p .toZero ↔ p ∣ D.Z.den := by
  show (p : ℤ) ∣ (primForm D.recur.sPoly).coeff 0 ↔ _
  rw [D.primForm_sPoly hZ hc]
  simp [Int.natCast_dvd_natCast]

theorem HGData.badAt_collision (D : HGData ℚ) (hZ : D.Z ≠ 0)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) (E : List ℚ) (p : ℕ) (hp : p.Prime) :
    ¬ D.recur.BadAt E p .collision := by
  show ¬ (p : ℤ) ∣ Polynomial.discr (primForm D.recur.sPoly)
  rw [D.primForm_sPoly hZ hc, Polynomial.discr_of_degree_eq_one]
  · intro h
    have := Int.natCast_dvd_natCast.mp (by exact_mod_cast h : (p : ℤ) ∣ ((1 : ℕ) : ℤ))
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · rw [Polynomial.degree_linear (by simpa using hZ)]

theorem HGData.badAt_evalOne (D : HGData ℚ) (hZ : D.Z ≠ 0)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) (p : ℕ) :
    D.recur.BadAt [1] p .evalPoint ↔ p ∣ (1 - D.Z).num.natAbs := by
  have hcop : IsCoprime D.Z.num (D.Z.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact D.Z.reduced
  have hnum : (1 - D.Z).num = (D.Z.den : ℤ) - D.Z.num := by
    have h1 : (1 - D.Z) = (((D.Z.den : ℤ) - D.Z.num : ℤ) : ℚ) / ((D.Z.den : ℤ) : ℚ) := by
      have hd : (D.Z.den : ℚ) ≠ 0 := by exact_mod_cast D.Z.den_nz
      push_cast
      rw [sub_div, div_self hd, Rat.num_div_den]
    rw [h1]
    apply Rat.num_div_eq_of_coprime (by exact_mod_cast D.Z.den_pos)
    obtain ⟨u, v, huv⟩ := hcop
    have : IsCoprime ((D.Z.den : ℤ) - D.Z.num) (D.Z.den : ℤ) :=
      ⟨-u, v + u, by linear_combination huv⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp this
  show (∃ e ∈ [(1 : ℚ)], p ∣ (((primForm D.recur.sPoly).map (Int.castRingHom ℚ)).eval e).num.natAbs ∨
      p ∣ e.num.natAbs ∨ p ∣ e.den) ↔ _
  rw [D.primForm_sPoly hZ hc, hnum]
  have hev : ((Polynomial.C (-D.Z.num) * Polynomial.X + Polynomial.C (D.Z.den : ℤ)).map
      (Int.castRingHom ℚ)).eval 1 = (((D.Z.den : ℤ) - D.Z.num : ℤ) : ℚ) := by
    simp; ring
  simp only [List.mem_singleton, exists_eq_left, hev, Rat.num_intCast, Rat.num_one, Rat.den_one,
    Int.natAbs_one]
  constructor
  · rintro (h | h | h)
    · exact h
    · rw [Nat.dvd_one.mp h]; exact one_dvd _
    · rw [Nat.dvd_one.mp h]; exact one_dvd _
  · intro h; exact Or.inl h

/-- **The bad primes of a balanced order-1 term are its design primes** (Lemma S4, HG; row HG's
`design_primes` without the reporting pair): `p ∣ num Z`, `den Z`, `num (1 - Z)`, or a denominator of
an exponent. -/
theorem HGData.badPrime_iff (D : HGData ℚ) (hZ : D.Z ≠ 0) (hpos : 0 < Multiset.card D.alpha)
    (hc : Multiset.card D.alpha = Multiset.card D.beta) (p : ℕ) :
    D.BadPrime p ↔ D.recur.BadPrime [1] p := by
  unfold HGData.BadPrime Recurrence.BadPrime
  refine and_congr_right fun hp => ?_
  constructor
  · rintro (h | h | h | h | h)
    · exact ⟨.toInf, (D.badAt_toInf hZ hc [1] p).mpr h⟩
    · exact ⟨.toZero, (D.badAt_toZero hZ hc [1] p).mpr h⟩
    · exact ⟨.evalPoint, (D.badAt_evalOne hZ hc p).mpr h⟩
    · exact ⟨.wild, (D.badAt_wild hZ hpos hc [1] p hp).mpr (Or.inl h)⟩
    · exact ⟨.wild, (D.badAt_wild hZ hpos hc [1] p hp).mpr (Or.inr h)⟩
  · rintro ⟨c, hc'⟩
    cases c
    · rcases (D.badAt_wild hZ hpos hc [1] p hp).mp hc' with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl ((D.badAt_toZero hZ hc [1] p).mp hc'))
    · exact Or.inl ((D.badAt_toInf hZ hc [1] p).mp hc')
    · exact absurd hc' (D.badAt_collision hZ hc [1] p hp)
    · exact Or.inr (Or.inr (Or.inl ((D.badAt_evalOne hZ hc p).mp hc')))

end

end CatalanCore.Uniform.Content.Generic.HOL
