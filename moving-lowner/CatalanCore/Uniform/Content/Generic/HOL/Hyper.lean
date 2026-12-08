module

public import CatalanCore.Uniform.Content.Generic.HOL.Scheme

@[expose] public section

/-!
# The Riemann scheme, the order-1 hypergeometric data and its certificate (ledger entry C07)

Lemma D(1) and Lemma HC of `N9-CONTENT-UNIVERSAL-HOLONOMIC-2026-11-24`: an order-1 weight
`a_{k+1}/a_k = Z · A(k)/B(k)`, `A = ∏(k + α)`, `B = ∏(k + β)`, has the dual operator
`B(θ - 1) - Z x A(θ)`, with exponents `1 - β` at `0` and `α` at `∞`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ### Index lemmas for the indicial data -/

open Classical in
theorem Recurrence.jmin_eq_zero (R : Recurrence K) (h : R.Q 0 ≠ 0) : R.jmin = 0 := by
  unfold Recurrence.jmin
  have hm : (0 : ℕ) ∈ (Finset.range (R.d + 1)).filter fun j => R.Q j ≠ 0 := by simp [h]
  rw [dif_pos ⟨0, hm⟩]
  exact Nat.le_zero.mp (Finset.min'_le _ _ hm)

open Classical in
theorem Recurrence.jmax_eq_d (R : Recurrence K) (h : R.Q R.d ≠ 0) : R.jmax = R.d := by
  unfold Recurrence.jmax
  have hm : R.d ∈ (Finset.range (R.d + 1)).filter fun j => R.Q j ≠ 0 := by simp [h]
  rw [dif_pos ⟨R.d, hm⟩]
  refine le_antisymm ?_ (Finset.le_max' _ _ hm)
  apply Finset.max'_le
  intro y hy
  have := (Finset.mem_filter.mp hy).1
  simp at this; omega

/-! ### Order-1 hypergeometric data -/

/-- `a_{k+1}/a_k = Z · ∏(k + α)/∏(k + β)`. -/
structure HGData (K : Type*) [Field K] where
  alpha : Multiset K
  beta : Multiset K
  Z : K

/-- `A = ∏ (X + α)`. -/
def HGData.A (D : HGData K) : K[X] := (D.alpha.map fun a => Polynomial.X + Polynomial.C a).prod

/-- `B = ∏ (X + β)`. -/
def HGData.B (D : HGData K) : K[X] := (D.beta.map fun b => Polynomial.X + Polynomial.C b).prod

/-- The recurrence `B(k) a_{k+1} - Z A(k) a_k = 0`. -/
def HGData.recur (D : HGData K) : Recurrence K where
  d := 1
  P := ![-(Polynomial.C D.Z * D.A), D.B]
  ks := 0

theorem HGData.solves {D : HGData K} {a : ℕ → K}
    (h : ∀ k : ℕ, D.B.eval (k : K) * a (k + 1) = D.Z * D.A.eval (k : K) * a k) :
    D.recur.Solves a := by
  intro k _
  change ∑ i : Fin 2, ((![-(Polynomial.C D.Z * D.A), D.B] i).eval (k : K)) * a (k + (i : ℕ)) = 0
  rw [Fin.sum_univ_two]
  simp
  rw [neg_add_eq_zero]
  exact (h k).symm

theorem HGData.A_monic (D : HGData K) : D.A.Monic := by
  unfold HGData.A
  apply Polynomial.monic_multiset_prod_of_monic
  intro a _; exact Polynomial.monic_X_add_C a

theorem HGData.B_monic (D : HGData K) : D.B.Monic := by
  unfold HGData.B
  apply Polynomial.monic_multiset_prod_of_monic
  intro a _; exact Polynomial.monic_X_add_C a

/-- `B(θ - 1) = ∏ (θ - (1 - β))`. -/
theorem HGData.B_comp (D : HGData K) :
    D.B.comp (Polynomial.X - Polynomial.C 1) =
      (D.beta.map fun b => Polynomial.X - Polynomial.C (1 - b)).prod := by
  unfold HGData.B
  rw [Polynomial.multiset_prod_comp, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  simp [Polynomial.C_sub]
  ring

/-- `A(-θ) = (-1)^r ∏ (θ - α)`. -/
theorem HGData.A_comp (D : HGData K) :
    D.A.comp (Polynomial.C (-1 : K) * Polynomial.X) =
      Polynomial.C ((-1 : K) ^ Multiset.card D.alpha) *
        (D.alpha.map fun a => Polynomial.X - Polynomial.C a).prod := by
  unfold HGData.A
  rw [Polynomial.multiset_prod_comp, Multiset.map_map]
  have : ∀ a : K, ((Polynomial.X + Polynomial.C a).comp (Polynomial.C (-1 : K) * Polynomial.X)) =
      Polynomial.C (-1 : K) * (Polynomial.X - Polynomial.C a) := by
    intro a; simp [Polynomial.C_neg]; ring
  have h2 : (D.alpha.map ((fun p => p.comp (Polynomial.C (-1 : K) * Polynomial.X)) ∘
      fun a => Polynomial.X + Polynomial.C a)) =
      D.alpha.map (fun a => Polynomial.C (-1 : K) * (Polynomial.X - Polynomial.C a)) :=
    Multiset.map_congr rfl fun a _ => this a
  rw [h2, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← Polynomial.C_pow]

theorem HGData.Q0 (D : HGData K) : D.recur.Q 0 = D.B.comp (Polynomial.X - Polynomial.C 1) := by
  change (∑ i : Fin 2, if 1 - (i : ℕ) = 0 then
    (![-(Polynomial.C D.Z * D.A), D.B] i).comp (Polynomial.X - Polynomial.C ((i : ℕ) : K)) else 0) = _
  rw [Fin.sum_univ_two]
  simp

theorem HGData.Q1 (D : HGData K) : D.recur.Q 1 = -(Polynomial.C D.Z * D.A) := by
  change (∑ i : Fin 2, if 1 - (i : ℕ) = 1 then
    (![-(Polynomial.C D.Z * D.A), D.B] i).comp (Polynomial.X - Polynomial.C ((i : ℕ) : K)) else 0) = _
  rw [Fin.sum_univ_two]
  simp

theorem HGData.indicial0 (D : HGData K) :
    D.recur.indicial0 = (D.beta.map fun b => Polynomial.X - Polynomial.C (1 - b)).prod := by
  have hne : D.recur.Q 0 ≠ 0 := by
    rw [HGData.Q0, HGData.B_comp]
    apply Polynomial.Monic.ne_zero
    apply Polynomial.monic_multiset_prod_of_monic
    intro a _; exact Polynomial.monic_X_sub_C _
  unfold Recurrence.indicial0
  rw [Recurrence.jmin_eq_zero _ hne, HGData.Q0, HGData.B_comp]

/-- **D(1), exponents at 0**: the exponents of the dual operator at `0` are `1 - β`. -/
theorem HGData.exps0 (D : HGData K) : D.recur.exps0 = D.beta.map fun b => 1 - b := by
  unfold Recurrence.exps0
  rw [HGData.indicial0]
  have : (D.beta.map fun b => Polynomial.X - Polynomial.C (1 - b)) =
      (D.beta.map fun b => 1 - b).map fun a => Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  
/-- **D(1), exponents at ∞**: the exponents of the dual operator at `∞` are `α` (for `Z ≠ 0`). -/
theorem HGData.expsInf (D : HGData K) (hZ : D.Z ≠ 0) : D.recur.expsInf = D.alpha := by
  have hne : D.recur.Q D.recur.d ≠ 0 := by
    show D.recur.Q 1 ≠ 0
    rw [HGData.Q1]
    simpa [Polynomial.C_eq_zero, hZ] using D.A_monic.ne_zero
  unfold Recurrence.expsInf Recurrence.indicialInf
  rw [Recurrence.jmax_eq_d _ hne]
  show ((D.recur.Q 1).comp _).roots = _
  rw [HGData.Q1, Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.C_comp, HGData.A_comp,
    ← mul_assoc, ← Polynomial.C_mul, Polynomial.roots_neg,
    Polynomial.roots_C_mul _ (by simp [hZ]), Polynomial.roots_multiset_prod_X_sub_C]

/-! ### The hypergeometric certificate (Lemma HC) -/

/-- The certificate identity: `Σ_i P_i Z^i ∏_{j<i} A(k+j) ∏_{i ≤ j < d} B(k+j) = 0` as polynomials.
It says that `S - Z A/B` divides the recurrence operator on the right (Lemma HC(2)). -/
def HypCert (R : Recurrence K) (A B : K[X]) (Z : K) : Prop :=
  ∑ i : Fin (R.d + 1), R.P i * Polynomial.C Z ^ (i : ℕ) *
    (∏ j ∈ Finset.range i, A.comp (Polynomial.X + Polynomial.C (j : K))) *
    (∏ j ∈ Finset.Ico (i : ℕ) R.d, B.comp (Polynomial.X + Polynomial.C (j : K))) = 0

/-- A term with `B(k) t_{k+1} = Z A(k) t_k` satisfies `t_{k+i} ∏_{j<i} B(k+j) = Z^i ∏_{j<i} A(k+j) t_k`. -/
theorem hyper_shift {A B : K[X]} {Z : K} {t : ℕ → K} {k0 : ℕ}
    (ht : ∀ k : ℕ, k0 ≤ k → B.eval (k : K) * t (k + 1) = Z * A.eval (k : K) * t k) (k : ℕ)
    (hk : k0 ≤ k) (i : ℕ) :
    t (k + i) * ∏ j ∈ Finset.range i, B.eval ((k + j : ℕ) : K) =
      Z ^ i * (∏ j ∈ Finset.range i, A.eval ((k + j : ℕ) : K)) * t k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
    have h := ht (k + i) (by omega)
    calc t (k + (i + 1)) * ((∏ j ∈ Finset.range i, B.eval ((k + j : ℕ) : K)) * B.eval ((k + i : ℕ) : K))
        = (B.eval ((k + i : ℕ) : K) * t (k + i + 1)) * ∏ j ∈ Finset.range i, B.eval ((k + j : ℕ) : K) := by
          rw [← add_assoc]; ring
      _ = (Z * A.eval ((k + i : ℕ) : K) * t (k + i)) * ∏ j ∈ Finset.range i, B.eval ((k + j : ℕ) : K) := by
          rw [h]
      _ = Z * A.eval ((k + i : ℕ) : K) * (t (k + i) * ∏ j ∈ Finset.range i, B.eval ((k + j : ℕ) : K)) := by ring
      _ = _ := by rw [ih]; ring

/-- **Soundness of the certificate.**  If the identity holds and `t` is a hypergeometric term of ratio
`Z A/B`, then `t` satisfies the recurrence at every `k` where `∏_{j<d} B(k+j) ≠ 0`. -/
theorem HypCert.sum_eq_zero {R : Recurrence K} {A B : K[X]} {Z : K} (hc : HypCert R A B Z) {t : ℕ → K}
    {k0 : ℕ} (ht : ∀ k : ℕ, k0 ≤ k → B.eval (k : K) * t (k + 1) = Z * A.eval (k : K) * t k) (k : ℕ)
    (hk : k0 ≤ k) (hB : ∏ j ∈ Finset.range R.d, B.eval ((k + j : ℕ) : K) ≠ 0) :
    ∑ i : Fin (R.d + 1), (R.P i).eval (k : K) * t (k + i) = 0 := by
  have hev := congrArg (Polynomial.eval (k : K)) hc
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_zero] at hev
  have hev' : ∑ i : Fin (R.d + 1), (R.P i).eval (k : K) * Z ^ (i : ℕ) *
      (∏ j ∈ Finset.range i, A.eval ((k + j : ℕ) : K)) *
      (∏ j ∈ Finset.Ico (i : ℕ) R.d, B.eval ((k + j : ℕ) : K)) = 0 := by
    rw [← hev]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.cast_add]
  apply (mul_right_inj' hB).mp
  rw [mul_zero, Finset.mul_sum]
  calc ∑ i : Fin (R.d + 1), (∏ j ∈ Finset.range R.d, B.eval ((k + j : ℕ) : K)) *
          ((R.P i).eval (k : K) * t (k + i))
      = ∑ i : Fin (R.d + 1), (R.P i).eval (k : K) * Z ^ (i : ℕ) *
          (∏ j ∈ Finset.range i, A.eval ((k + j : ℕ) : K)) *
          (∏ j ∈ Finset.Ico (i : ℕ) R.d, B.eval ((k + j : ℕ) : K)) * t k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (i : ℕ) ≤ R.d := Nat.lt_succ_iff.mp i.2
        rw [← Finset.prod_range_mul_prod_Ico _ hi]
        have := hyper_shift ht k hk i
        calc _ = (R.P i).eval (k : K) * (t (k + i) * ∏ j ∈ Finset.range i, B.eval ((k + j : ℕ) : K)) *
              ∏ j ∈ Finset.Ico (i : ℕ) R.d, B.eval ((k + j : ℕ) : K) := by ring
          _ = _ := by rw [this]; ring
    _ = 0 := by rw [← Finset.sum_mul, hev', zero_mul]

/-- **Uniqueness of the order-`d` recurrence**: a solution vanishing at `ks, …, ks + d - 1` vanishes
for `k ≥ ks`, when the leading coefficient `P_d` has no zero at `k ≥ ks`. -/
theorem Recurrence.eq_zero_of_init (R : Recurrence K) {u : ℕ → K} (hu : R.Solves u)
    (hP : ∀ k, R.ks ≤ k → (R.P (Fin.last R.d)).eval (k : K) ≠ 0)
    (hinit : ∀ m, m < R.d → u (R.ks + m) = 0) : ∀ k, R.ks ≤ k → u k = 0 := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < R.d
    · exact hinit n hn
    · push_neg at hn
      have hk' : R.ks ≤ R.ks + (n - R.d) := Nat.le_add_right _ _
      have hrec := hu _ hk'
      rw [Fin.sum_univ_castSucc] at hrec
      have hlow : ∑ i : Fin R.d, (R.P (Fin.castSucc i)).eval ((R.ks + (n - R.d) : ℕ) : K) *
          u (R.ks + (n - R.d) + (Fin.castSucc i : ℕ)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hi : (i : ℕ) < R.d := i.2
        have := ih (n - R.d + i) (by omega) (by omega)
        have e : R.ks + (n - R.d) + ((Fin.castSucc i : Fin (R.d + 1)) : ℕ) = R.ks + (n - R.d + i) := by
          simp; omega
        rw [e, this, mul_zero]
      rw [hlow, zero_add] at hrec
      have hne := hP _ hk'
      have e : R.ks + (n - R.d) + ((Fin.last R.d : Fin (R.d + 1)) : ℕ) = R.ks + n := by
        simp; omega
      rw [e] at hrec
      exact (mul_eq_zero.mp hrec).resolve_left (by simpa using hne)

/-- **Lemma HC(2), uniqueness direction** (with audit repair R1): if the certificate identity holds,
`B` has no zero at `k ≥ ks`, `P_d` has no zero at `k ≥ ks`, `a` solves the recurrence, and
`a_{k+1} = Z A(k)/B(k) · a_k` for `ks ≤ k ≤ ks + d - 2`, then the relation holds for every `k ≥ ks`. -/
theorem HypCert.rel_of_solves {R : Recurrence K} {A B : K[X]} {Z : K} (hc : HypCert R A B Z)
    {a : ℕ → K} (ha : R.Solves a)
    (hB : ∀ k, R.ks ≤ k → B.eval (k : K) ≠ 0)
    (hP : ∀ k, R.ks ≤ k → (R.P (Fin.last R.d)).eval (k : K) ≠ 0)
    (hinit : ∀ m, m + 1 < R.d →
      B.eval ((R.ks + m : ℕ) : K) * a (R.ks + m + 1) = Z * A.eval ((R.ks + m : ℕ) : K) * a (R.ks + m)) :
    ∀ k, R.ks ≤ k → B.eval (k : K) * a (k + 1) = Z * A.eval (k : K) * a k := by
  classical
  set t : ℕ → K := fun k => a R.ks * ∏ j ∈ Finset.range (k - R.ks),
    (Z * A.eval ((R.ks + j : ℕ) : K) / B.eval ((R.ks + j : ℕ) : K)) with ht_def
  have ht : ∀ k : ℕ, R.ks ≤ k → B.eval (k : K) * t (k + 1) = Z * A.eval (k : K) * t k := by
    intro k hk
    have e : k + 1 - R.ks = (k - R.ks) + 1 := by omega
    have e2 : R.ks + (k - R.ks) = k := by omega
    simp only [ht_def, e, Finset.prod_range_succ, e2]
    have hb := hB k hk
    field_simp
  have hts : R.Solves t := by
    intro k hk
    apply HypCert.sum_eq_zero hc ht k hk
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hB _ (by omega)
  have hu : R.Solves (fun k => a k - t k) := by
    intro k hk
    have h1 := ha k hk
    have h2 := hts k hk
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]
  have hinit' : ∀ m, m < R.d → a (R.ks + m) - t (R.ks + m) = 0 := by
    intro m
    induction m with
    | zero => intro _; simp [ht_def]
    | succ m ih =>
      intro hm
      have h0 := ih (by omega)
      have h1 := hinit m (by omega)
      have h2 := ht (R.ks + m) (by omega)
      have hb := hB (R.ks + m) (by omega)
      have : a (R.ks + m) = t (R.ks + m) := sub_eq_zero.mp h0
      rw [this] at h1
      have h3 : B.eval ((R.ks + m : ℕ) : K) * (a (R.ks + m + 1) - t (R.ks + m + 1)) = 0 := by
        rw [mul_sub, h1, h2]; ring
      have := (mul_eq_zero.mp h3).resolve_left hb
      rw [← add_assoc]; exact this
  have hall := R.eq_zero_of_init hu hP hinit'
  intro k hk
  have e1 : a k = t k := sub_eq_zero.mp (hall k hk)
  have e2 : a (k + 1) = t (k + 1) := sub_eq_zero.mp (hall (k + 1) (by omega))
  rw [e1, e2]; exact ht k hk

/-! ### The Riemann scheme -/

/-- Why a prime is bad (Lemma S4). -/
inductive BadCause
  | wild | toZero | toInf | collision | evalPoint

/-- The Riemann scheme of the Mellin-dual operator: exponents at `0` and `∞`, the finite singular
points (a Galois orbit given by its minimal polynomial, with its exponents), the number of free
constants (Lemma S5), and the bad primes with causes. -/
structure RiemannScheme (K : Type*) [Field K] where
  exps0 : Multiset K
  expsInf : Multiset K
  finite : List (K[X] × Multiset K)
  freeConsts : ℕ
  bad : List (ℕ × BadCause)

/-- The scheme of an order-1 term (Lemma D(1)): exponents `1 - β` at `0`, `α` at `∞`, and at `1/Z` the
exponents `0, …, r-2` and `Σβ - Σα - 1`; `r` free constants. -/
def HGData.scheme (D : HGData K) : RiemannScheme K where
  exps0 := D.beta.map fun b => 1 - b
  expsInf := D.alpha
  finite := [(Polynomial.C D.Z * Polynomial.X - 1,
    ((Multiset.range (Multiset.card D.beta - 1)).map (fun m : ℕ => (m : K))) +
      {D.beta.sum - D.alpha.sum - 1})]
  freeConsts := Multiset.card D.beta
  bad := []

/-- The scheme's exponents at `0` and `∞` are those computed from the dual operator (Lemma D(1) with S1). -/
theorem HGData.scheme_exps (D : HGData K) (hZ : D.Z ≠ 0) :
    D.scheme.exps0 = D.recur.exps0 ∧ D.scheme.expsInf = D.recur.expsInf :=
  ⟨(D.exps0).symm, (D.expsInf hZ).symm⟩

/-- Bad primes of an order-1 term over `ℚ` (Lemma S4 for HG): `p` divides `num Z`, `den Z`,
`num (1 - Z)` or a denominator of an exponent. -/
def HGData.BadPrime (D : HGData ℚ) (p : ℕ) : Prop :=
  p.Prime ∧ (p ∣ D.Z.num.natAbs ∨ p ∣ D.Z.den ∨ p ∣ (1 - D.Z).num.natAbs ∨
    (∃ a ∈ D.alpha, p ∣ a.den) ∨ ∃ b ∈ D.beta, p ∣ b.den)

end

end CatalanCore.Uniform.Content.Generic.HOL
