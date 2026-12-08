module

public import CatalanCore.Uniform.Content.Generic.HOL.BadPrimes
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# Local exponents at the finite singular points (Lemma S2; ledger entry C07)

Formal counterpart of `hol_alg.py` (`d_form`, `local_theta_form`, `indicial_over_K`): the ∂-form of a
θ-operator (`θ^m = Σ_i S(m,i) x^i ∂^i`), its Taylor expansion at a point `x₀` of an extension field
`L`, the shift `s = min_i (ord a_i - i)`, regular singularity (the minimum is attained at the top
index), and the local indicial polynomial `Σ_i [u^{s+i}] a_i(x₀+u) · ρ(ρ-1)…(ρ-i+1)` whose roots are
the exponents.  `Recurrence.finiteExps` works over the orbit field `AdjoinRoot m`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

/-! ### Stirling numbers and the ∂-form -/

/-- Stirling numbers of the second kind: `θ^m = Σ_i S(m,i) θ(θ-1)…(θ-i+1)`. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, i + 1 => stirling2 m i + (i + 1) * stirling2 m (i + 1)

theorem stirling2_eq_zero_of_lt : ∀ {m i : ℕ}, m < i → stirling2 m i = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | m + 1, i + 1, h => by
    simp only [stirling2]
    rw [stirling2_eq_zero_of_lt (by omega : m < i), stirling2_eq_zero_of_lt (by omega : m < i + 1)]
    rfl

section Field

variable {K : Type*} [Field K]

/-- The falling factorial `n(n-1)…(n-i+1)` in `K`. -/
def fallK (n : K) (i : ℕ) : K := ∏ j ∈ Finset.range i, (n - j)

theorem stirling_identity (n : K) (l : ℕ) :
    ∀ N, l < N → n ^ l = ∑ i ∈ Finset.range N, (stirling2 l i : K) * fallK n i := by
  induction l with
  | zero =>
    intro N hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Finset.sum_range_succ']
    simp [stirling2, fallK]
  | succ l ih =>
    intro N hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hM : l < M := by omega
    have h1 : n ^ (l + 1) = ∑ i ∈ Finset.range M, (stirling2 l i : K) * (fallK n (i + 1) + i * fallK n i) := by
      rw [pow_succ', ih M hM, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : fallK n (i + 1) = fallK n i * (n - i) := by simp [fallK, Finset.prod_range_succ]
      rw [this]; ring
    have e1 : ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : K) * (stirling2 l (i + 1) : K) * fallK n (i + 1)
        = ∑ i ∈ Finset.range M, (i : K) * (stirling2 l i : K) * fallK n i := by
      have h := Finset.sum_range_succ' (fun i : ℕ => (i : K) * (stirling2 l i : K) * fallK n i) M
      have h2 := Finset.sum_range_succ (fun i : ℕ => (i : K) * (stirling2 l i : K) * fallK n i) M
      have h0 : (M : K) * (stirling2 l M : K) * fallK n M = 0 := by
        rw [stirling2_eq_zero_of_lt hM]; simp
      simp only [h0, add_zero, Nat.cast_zero, zero_mul] at h h2
      exact h.symm.trans h2
    have e3 : ∑ i ∈ Finset.range M, (stirling2 (l + 1) (i + 1) : K) * fallK n (i + 1) =
        ∑ i ∈ Finset.range M, (stirling2 l i : K) * fallK n (i + 1) +
          ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : K) * (stirling2 l (i + 1) : K) * fallK n (i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [stirling2]; push_cast; ring
    rw [h1, Finset.sum_range_succ' _ M, e3, e1]
    have e4 : ((stirling2 (l + 1) 0 : ℕ) : K) * fallK n 0 = 0 := by simp [stirling2]
    rw [e4, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The ∂-form coefficient of a θ-operator: `Σ_l a_l(x) θ^l = Σ_i (x^i Σ_l a_l S(l,i)) ∂^i`. -/
def ThetaOperator.dForm (Op : ThetaOperator K) (i : ℕ) : K[X] :=
  Polynomial.X ^ i * ∑ l : Fin (Op.r + 1), Op.a l * Polynomial.C (stirling2 l i : K)

theorem coeff_theta_pow (l : ℕ) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (((theta : Module.End K (PowerSeries K)) ^ l) f) = (n : K) ^ l * PowerSeries.coeff n f := by
  induction l generalizing f with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, Module.End.mul_apply, ih, coeff_theta]; ring

/-- `θ^l = Σ_i S(l,i) θ^{\underline i}` on power series. -/
theorem theta_pow_eq (l N : ℕ) (hN : l < N) (f : PowerSeries K) :
    ((theta : Module.End K (PowerSeries K)) ^ l) f = ∑ i ∈ Finset.range N, (stirling2 l i : K) • thetaFall i f := by
  ext n
  rw [coeff_theta_pow, map_sum]
  simp only [map_smul, coeff_thetaFall, smul_eq_mul]
  rw [stirling_identity (n : K) l N hN, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fallK]; ring

/-- **The ∂-form is the operator** (the formal counterpart of `d_form`). -/
theorem ThetaOperator.apply_dForm (Op : ThetaOperator K) (f : PowerSeries K) :
    Op.apply f = ∑ i ∈ Finset.range (Op.r + 1),
      ((Op.dForm i : K[X]) : PowerSeries K) * ((Dd : Module.End K (PowerSeries K)) ^ i) f := by
  have hc : ∀ (s : Finset (Fin (Op.r + 1))) (g : Fin (Op.r + 1) → K[X]),
      ((∑ i ∈ s, g i : K[X]) : PowerSeries K) = ∑ i ∈ s, (g i : PowerSeries K) :=
    fun s g => map_sum (Polynomial.coeToPowerSeries.ringHom (R := K)) _ _
  unfold ThetaOperator.apply
  have h1 : ∀ l : Fin (Op.r + 1), ((Op.a l : K[X]) : PowerSeries K) *
      ((theta : Module.End K (PowerSeries K)) ^ (l : ℕ)) f =
      ∑ i ∈ Finset.range (Op.r + 1), ((Op.a l : K[X]) : PowerSeries K) * ((stirling2 l i : K) • thetaFall i f) := by
    intro l
    rw [theta_pow_eq l (Op.r + 1) l.2 f, Finset.mul_sum]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ThetaOperator.dForm
  rw [← X_pow_mul_Dd_pow]
  simp only [Polynomial.coe_mul, hc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [PowerSeries.smul_eq_C_mul]
  simp only [Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  ring

end Field

/-! ### Local data at a finite point -/

section Local

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

open Classical in
/-- The Taylor expansion at `x₀` of the ∂-form coefficient `a_i`, over the extension `L`. -/
def ThetaOperator.localTaylor (Op : ThetaOperator K) (x0 : L) (i : ℕ) : L[X] :=
  Polynomial.taylor x0 ((Op.dForm i).map (algebraMap K L))

open Classical in
/-- The top ∂-order `max {i : a_i ≠ 0}`. -/
def ThetaOperator.dTop (Op : ThetaOperator K) : ℕ :=
  ((Finset.range (Op.r + 1)).filter fun i => Op.dForm i ≠ 0).sup id

open Classical in
/-- The shift `s = min_i (ord_{x₀} a_i - i)`. -/
def ThetaOperator.localShift (Op : ThetaOperator K) (x0 : L) : ℤ :=
  (((Finset.range (Op.r + 1)).filter fun i => Op.dForm i ≠ 0).image
    fun i => ((Op.localTaylor x0 i).natTrailingDegree : ℤ) - i).min.untopD 0

/-- `x₀` is a regular singular point (or ordinary): the minimum is attained at the top index. -/
def ThetaOperator.IsRegularAt (Op : ThetaOperator K) (x0 : L) : Prop :=
  Op.dForm Op.dTop ≠ 0 ∧
    ((Op.localTaylor x0 Op.dTop).natTrailingDegree : ℤ) - Op.dTop = Op.localShift x0

/-- The local indicial polynomial `Σ_i [u^{s+i}] a_i(x₀+u) · ρ(ρ-1)…(ρ-i+1)` (Lemma S2). -/
def ThetaOperator.localIndicial (Op : ThetaOperator K) (x0 : L) : L[X] :=
  ∑ i ∈ Finset.range (Op.r + 1),
    Polynomial.C (if 0 ≤ Op.localShift x0 + i then
      (Op.localTaylor x0 i).coeff (Op.localShift x0 + i).toNat else 0) * descPochhammer L i

/-- The exponents at `x₀` (roots of the local indicial polynomial). -/
def ThetaOperator.localExps (Op : ThetaOperator K) (x0 : L) : Multiset L :=
  (Op.localIndicial x0).roots

/-- The exponents of the dual operator of a recurrence at the finite singular point `x₀ ∈ L`. -/
def Recurrence.finiteExps (R : Recurrence K) (x0 : L) : Multiset L := R.dual.localExps x0

end Local

/-- The finite-point `wild` cause: `p` divides the denominator of a rational exponent at some finite
singular point (a root of `s` in an algebraic closure; conjugate points have the same exponents). -/
def Recurrence.BadWildFinite (R : Recurrence ℚ) (p : ℕ) : Prop :=
  ∃ x0 : AlgebraicClosure ℚ, Polynomial.aeval x0 R.sPoly = 0 ∧
    ∃ ρ : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) ρ ∈ R.finiteExps x0 ∧ p ∣ ρ.den

end

end CatalanCore.Uniform.Content.Generic.HOL
