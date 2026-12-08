module

public import CatalanCore.Uniform.Content.Generic.HOL.Data

@[expose] public section

/-!
# Lemma M (Mellin duality), the dual operator and its indicial data (ledger entry C07)

Formal counterpart of `hol_alg.py`/`hol_scheme.py` (`dual_operator`, indicial polynomials) and of
Lemmas M and S1 of `N9-CONTENT-UNIVERSAL-HOLONOMIC-2026-11-24`:
for `Σ_{i ≤ d} P_i(k) a_{k+i} = 0` (`k ≥ ks`) the series `f = Σ a_k x^k` satisfies
`L_dual f = polynomial of degree < ks + d`, `L_dual = Σ_i x^{d-i} P_i(θ - i)`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The θ-operator `Σ_i x^{m_i} q_i(θ)` from a finite list of shifted θ-polynomials. -/
def thetaTerms {n : ℕ} (m : Fin n → ℕ) (q : Fin n → K[X]) : ThetaOperator K where
  r := Finset.univ.sup fun i => (q i).natDegree
  a l := ∑ i, Polynomial.X ^ (m i) * Polynomial.C ((q i).coeff l)

theorem thetaTerms_apply {n : ℕ} (m : Fin n → ℕ) (q : Fin n → K[X]) (f : PowerSeries K) :
    (thetaTerms m q).apply f =
      ∑ i, (PowerSeries.X : PowerSeries K) ^ (m i) *
        Polynomial.aeval (theta : Module.End K (PowerSeries K)) (q i) f := by
  have key : ∀ i : Fin n,
      ∑ l : Fin ((thetaTerms m q).r + 1), (((q i).coeff l : K) •
        (theta ^ (l : ℕ) : Module.End K (PowerSeries K)) f)
        = Polynomial.aeval (theta : Module.End K (PowerSeries K)) (q i) f := by
    intro i
    rw [Polynomial.aeval_eq_sum_range' (n := (thetaTerms m q).r + 1)]
    · simp [LinearMap.sum_apply, Finset.sum_range]
    · have h : (q i).natDegree ≤ (thetaTerms m q).r :=
        Finset.le_sup (f := fun i => (q i).natDegree) (Finset.mem_univ i)
      omega
  have hc : ∀ (s : Finset (Fin n)) (g : Fin n → K[X]),
      ((∑ i ∈ s, g i : K[X]) : PowerSeries K) = ∑ i ∈ s, (g i : PowerSeries K) :=
    fun s g => map_sum (Polynomial.coeToPowerSeries.ringHom (R := K)) _ _
  unfold ThetaOperator.apply thetaTerms
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← key i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  rw [mul_assoc, PowerSeries.smul_eq_C_mul]

/-- `q(θ)` acts on the coefficient of `x^m` by evaluation at `m`. -/
theorem coeff_aeval_theta (q : K[X]) (f : PowerSeries K) (m : ℕ) :
    PowerSeries.coeff m (Polynomial.aeval (theta : Module.End K (PowerSeries K)) q f) =
      q.eval (m : K) * PowerSeries.coeff m f := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [hp, hq, add_mul]
  | monomial k c =>
    have hk : ∀ g : PowerSeries K, PowerSeries.coeff m ((theta ^ k : Module.End K (PowerSeries K)) g)
        = (m : K) ^ k * PowerSeries.coeff m g := by
      intro g
      induction k generalizing g with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Module.End.mul_apply, ih, coeff_theta]
        ring
    simp [Polynomial.aeval_monomial, hk]
    ring

/-! ### The dual operator -/

/-- `q_i = P_i(θ - i)`. -/
def Recurrence.q (R : Recurrence K) (i : Fin (R.d + 1)) : K[X] :=
  (R.P i).comp (Polynomial.X - Polynomial.C ((i : ℕ) : K))

/-- **The Mellin-dual operator** `L_dual = Σ_i x^{d-i} P_i(θ - i)`. -/
def Recurrence.dual (R : Recurrence K) : ThetaOperator K :=
  thetaTerms (fun i : Fin (R.d + 1) => R.d - (i : ℕ)) R.q

/-- **Lemma M (Mellin duality).**  If `a` solves the recurrence from `ks`, the dual operator applied
to `f = Σ a_k x^k` has no coefficient of degree `≥ ks + d` (it is a polynomial of degree `< ks + d`). -/
theorem lemmaM (R : Recurrence K) {a : ℕ → K} (ha : R.Solves a) {n : ℕ} (hn : R.ks + R.d ≤ n) :
    PowerSeries.coeff n (R.dual.apply (PowerSeries.mk a)) = 0 := by
  unfold Recurrence.dual
  rw [thetaTerms_apply, map_sum]
  have hd : R.d ≤ n := le_trans (Nat.le_add_left _ _) hn
  have hterm : ∀ i : Fin (R.d + 1),
      PowerSeries.coeff n ((PowerSeries.X : PowerSeries K) ^ (R.d - (i : ℕ)) *
        Polynomial.aeval (theta : Module.End K (PowerSeries K)) (R.q i) (PowerSeries.mk a)) =
      (R.P i).eval ((n - R.d : ℕ) : K) * a (n - R.d + i) := by
    intro i
    have hi : (i : ℕ) ≤ R.d := Nat.lt_succ_iff.mp i.2
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), coeff_aeval_theta, PowerSeries.coeff_mk]
    have e : n - (R.d - (i : ℕ)) = (n - R.d) + i := by omega
    rw [e]
    unfold Recurrence.q
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    congr 2
    push_cast; ring
  simp only [hterm]
  exact ha (n - R.d) (by omega)

/-! ### Indicial data (Lemma S1) -/

/-- The coefficient `Q_j(θ)` of `x^j` in `L_dual = Σ_j x^j Q_j(θ)`. -/
def Recurrence.Q (R : Recurrence K) (j : ℕ) : K[X] :=
  ∑ i : Fin (R.d + 1), if R.d - (i : ℕ) = j then R.q i else 0

open Classical in
/-- The lowest index `j` with `Q_j ≠ 0` (0 if the operator is zero). -/
def Recurrence.jmin (R : Recurrence K) : ℕ :=
  if h : ((Finset.range (R.d + 1)).filter fun j => R.Q j ≠ 0).Nonempty then
    ((Finset.range (R.d + 1)).filter fun j => R.Q j ≠ 0).min' h else 0

open Classical in
/-- The highest index `j` with `Q_j ≠ 0` (0 if the operator is zero). -/
def Recurrence.jmax (R : Recurrence K) : ℕ :=
  if h : ((Finset.range (R.d + 1)).filter fun j => R.Q j ≠ 0).Nonempty then
    ((Finset.range (R.d + 1)).filter fun j => R.Q j ≠ 0).max' h else 0

/-- Indicial polynomial at `x = 0`: `Q_{jmin}(ρ)`. -/
def Recurrence.indicial0 (R : Recurrence K) : K[X] := R.Q R.jmin

/-- Indicial polynomial at `x = ∞` (`u = 1/x`, `θ_x = -θ_u`): `Q_{jmax}(-ρ)`. -/
def Recurrence.indicialInf (R : Recurrence K) : K[X] :=
  (R.Q R.jmax).comp (Polynomial.C (-1 : K) * Polynomial.X)

/-- The exponents at `0` (roots of the indicial polynomial, with multiplicity). -/
def Recurrence.exps0 (R : Recurrence K) : Multiset K := R.indicial0.roots

/-- The exponents at `∞`. -/
def Recurrence.expsInf (R : Recurrence K) : Multiset K := R.indicialInf.roots

/-- `L_dual (x^ρ) = Σ_j Q_j(ρ) x^{ρ+j}` for integer `ρ`: the lowest term carries the indicial polynomial. -/
theorem dual_apply_X_pow (R : Recurrence K) (ρ : ℕ) :
    R.dual.apply ((PowerSeries.X : PowerSeries K) ^ ρ) =
      ∑ i : Fin (R.d + 1), PowerSeries.C ((R.q i).eval (ρ : K)) *
        (PowerSeries.X : PowerSeries K) ^ (ρ + (R.d - (i : ℕ))) := by
  unfold Recurrence.dual
  rw [thetaTerms_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Polynomial.aeval (theta : Module.End K (PowerSeries K)) (R.q i)
      ((PowerSeries.X : PowerSeries K) ^ ρ) =
      PowerSeries.C ((R.q i).eval (ρ : K)) * (PowerSeries.X : PowerSeries K) ^ ρ := by
    ext m
    rw [coeff_aeval_theta, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hm : m = ρ
    · subst hm; simp
    · simp [hm]
  rw [h, pow_add]; ring

end

end CatalanCore.Uniform.Content.Generic.HOL
