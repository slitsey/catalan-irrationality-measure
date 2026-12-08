module

public import CatalanCore.Uniform.Content.Generic.HOL.Local

@[expose] public section

/-!
# The exponents of an order-1 term at its finite singular point (Lemma D(1); ledger entry C07)

For `D = (α, β, Z)` balanced of order `r = m + 1`, `Z ≠ 0`: at `x₀ = 1/Z` the local exponents of the
dual operator `B(θ - 1) - Z x A(θ)` are `{0, …, m - 1}` and `Σβ - Σα - 1` (Fuchs relation).
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

theorem stirling2_self : ∀ l, stirling2 l l = 1
  | 0 => rfl
  | l + 1 => by
    simp only [stirling2]
    rw [stirling2_self l, stirling2_eq_zero_of_lt (by omega : l < l + 1)]
    simp

theorem descPochhammer_eq_prod (n : ℕ) :
    descPochhammer K n = ((Multiset.range n).map fun j : ℕ => Polynomial.X - Polynomial.C (j : K)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, ih, Multiset.range_succ, Multiset.map_cons, Multiset.prod_cons,
      mul_comm]
    simp

theorem roots_descPochhammer (n : ℕ) :
    (descPochhammer K n).roots = (Multiset.range n).map fun j : ℕ => (j : K) := by
  rw [descPochhammer_eq_prod]
  have : ((Multiset.range n).map fun j : ℕ => Polynomial.X - Polynomial.C (j : K)) =
      ((Multiset.range n).map fun j : ℕ => (j : K)).map fun a => Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

/-- Sum of `1 - b`. -/
theorem sum_one_sub (s : Multiset K) : (s.map fun b => 1 - b).sum = Multiset.card s - s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.sum_cons, ih]; ring

theorem sum_neg_map (s : Multiset K) : (s.map fun b => -b).sum = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.sum_cons, ih, add_comm]

/-- The coefficients of the dual operator of an order-1 term, as a function of the index. -/
def HGData.aa (D : HGData K) (n : ℕ) : K[X] :=
  Polynomial.C ((D.B.comp (Polynomial.X - Polynomial.C 1)).coeff n) +
    Polynomial.X * Polynomial.C ((-(Polynomial.C D.Z * D.A)).coeff n)

theorem HGData.dual_a (D : HGData K) (l : Fin (D.recur.dual.r + 1)) :
    D.recur.dual.a l = D.aa l := by
  change (∑ i : Fin 2, Polynomial.X ^ (1 - (i : ℕ)) * Polynomial.C ((D.recur.q i).coeff l)) = _
  rw [Fin.sum_univ_two]
  simp [Recurrence.q, HGData.recur, HGData.aa]
  ring

/-- `B(θ-1)` is the monic product `∏(X - (1 - β))`. -/
theorem HGData.Bc_monic (D : HGData K) : (D.B.comp (Polynomial.X - Polynomial.C 1)).Monic := by
  rw [HGData.B_comp]
  apply Polynomial.monic_multiset_prod_of_monic
  intro a _; exact Polynomial.monic_X_sub_C _

theorem HGData.coeff_Bc_top (D : HGData K) {m : ℕ} (hβ : Multiset.card D.beta = m + 1) :
    (D.B.comp (Polynomial.X - Polynomial.C 1)).coeff (m + 1) = 1 := by
  have := D.Bc_monic.coeff_natDegree
  rwa [D.natDegree_Bc, hβ] at this

theorem HGData.coeff_Bc_next (D : HGData K) {m : ℕ} (hβ : Multiset.card D.beta = m + 1) :
    (D.B.comp (Polynomial.X - Polynomial.C 1)).coeff m = D.beta.sum - (m + 1) := by
  have h1 : D.B.comp (Polynomial.X - Polynomial.C 1) =
      ((D.beta.map fun b => 1 - b).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [HGData.B_comp, Multiset.map_map]; rfl
  have h2 := Polynomial.multiset_prod_X_sub_C_nextCoeff (D.beta.map fun b => 1 - b)
  rw [← h1, Polynomial.nextCoeff_of_natDegree_pos (by rw [D.natDegree_Bc, hβ]; omega),
    D.natDegree_Bc, hβ, sum_one_sub, hβ] at h2
  simp only [Nat.add_sub_cancel] at h2
  push_cast at h2
  linear_combination h2

theorem HGData.coeff_A_top (D : HGData K) {m : ℕ} (hα : Multiset.card D.alpha = m + 1) :
    D.A.coeff (m + 1) = 1 := by
  have := D.A_monic.coeff_natDegree
  rwa [D.natDegree_A, hα] at this

theorem HGData.coeff_A_next (D : HGData K) {m : ℕ} (hα : Multiset.card D.alpha = m + 1) :
    D.A.coeff m = D.alpha.sum := by
  have h1 : D.A = ((D.alpha.map fun a => -a).map fun a => Polynomial.X - Polynomial.C a).prod := by
    unfold HGData.A
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp [sub_eq_add_neg]
  have h2 := Polynomial.multiset_prod_X_sub_C_nextCoeff (D.alpha.map fun a => -a)
  rw [← h1, Polynomial.nextCoeff_of_natDegree_pos (by rw [D.natDegree_A, hα]; omega),
    D.natDegree_A, hα, sum_neg_map] at h2
  simp only [Nat.add_sub_cancel] at h2
  linear_combination h2

section Finite

variable (D : HGData K) {m : ℕ}

theorem HGData.aa_top (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1) :
    D.aa (m + 1) = 1 - Polynomial.C D.Z * Polynomial.X := by
  unfold HGData.aa
  rw [D.coeff_Bc_top hβ, Polynomial.coeff_neg, Polynomial.coeff_C_mul, D.coeff_A_top hα]
  simp only [map_one, mul_one, map_neg]
  ring

theorem HGData.aa_next (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1) :
    D.aa m = Polynomial.C (D.beta.sum - (m + 1)) - Polynomial.X * Polynomial.C (D.Z * D.alpha.sum) := by
  unfold HGData.aa
  rw [D.coeff_Bc_next hβ, Polynomial.coeff_neg, Polynomial.coeff_C_mul, D.coeff_A_next hα]
  simp only [map_neg]
  ring

theorem HGData.dForm_eq (hr : D.recur.dual.r = m + 1) (i : ℕ) :
    D.recur.dual.dForm i =
      Polynomial.X ^ i * ∑ n ∈ Finset.range (m + 2), D.aa n * Polynomial.C (stirling2 n i : K) := by
  unfold ThetaOperator.dForm
  congr 1
  have h1 : ∀ l : Fin (D.recur.dual.r + 1),
      D.recur.dual.a l * Polynomial.C (stirling2 l i : K) = D.aa l * Polynomial.C (stirling2 l i : K) := by
    intro l; rw [D.dual_a]
  rw [Finset.sum_congr rfl fun l _ => h1 l,
    Fin.sum_univ_eq_sum_range (fun n => D.aa n * Polynomial.C (stirling2 n i : K)) (D.recur.dual.r + 1), hr]

theorem HGData.sum_top :
    ∑ n ∈ Finset.range (m + 2), D.aa n * Polynomial.C (stirling2 n (m + 1) : K) = D.aa (m + 1) := by
  rw [Finset.sum_range_succ, stirling2_self]
  have : ∑ n ∈ Finset.range (m + 1), D.aa n * Polynomial.C (stirling2 n (m + 1) : K) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [stirling2_eq_zero_of_lt (by simpa using hn)]
    simp
  rw [this]; simp

theorem HGData.sum_next :
    ∑ n ∈ Finset.range (m + 2), D.aa n * Polynomial.C (stirling2 n m : K) =
      D.aa m + D.aa (m + 1) * Polynomial.C (stirling2 (m + 1) m : K) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, stirling2_self]
  have : ∑ n ∈ Finset.range m, D.aa n * Polynomial.C (stirling2 n m : K) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [stirling2_eq_zero_of_lt (by simpa using hn)]
    simp
  rw [this]; simp

end Finite

section Loc

variable (D : HGData K) {m : ℕ}

theorem ThetaOperator.localTaylor_id (Op : ThetaOperator K) (x0 : K) (i : ℕ) :
    Op.localTaylor x0 i = Polynomial.taylor x0 (Op.dForm i) := by
  simp [ThetaOperator.localTaylor, Algebra.algebraMap_self]

theorem HGData.dForm_top (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) :
    D.recur.dual.dForm (m + 1) = Polynomial.X ^ (m + 1) * (1 - Polynomial.C D.Z * Polynomial.X) := by
  rw [D.dForm_eq hr, D.sum_top, D.aa_top hα hβ]

theorem HGData.taylor_top (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) (x0 : K) (hx : D.Z * x0 = 1) :
    Polynomial.taylor x0 (D.recur.dual.dForm (m + 1)) =
      (Polynomial.C (-D.Z) * (Polynomial.X + Polynomial.C x0) ^ (m + 1)) * Polynomial.X ^ 1 := by
  have hC : Polynomial.C D.Z * Polynomial.C x0 = (1 : K[X]) := by rw [← map_mul, hx, map_one]
  have h1 : Polynomial.taylor x0 (1 - Polynomial.C D.Z * Polynomial.X) =
      -(Polynomial.C D.Z * Polynomial.X) := by
    rw [map_sub, ← Polynomial.C_1, Polynomial.taylor_C, Polynomial.taylor_mul, Polynomial.taylor_C,
      Polynomial.taylor_X]
    linear_combination (-1 : K[X]) * hC + (Polynomial.C_1 : Polynomial.C (1 : K) = 1)
  rw [D.dForm_top hα hβ hr, Polynomial.taylor_mul, Polynomial.taylor_X_pow, h1]
  simp only [map_neg, pow_one]
  ring

theorem HGData.trailing_top (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) (x0 : K) (hx : D.Z * x0 = 1) :
    (Polynomial.taylor x0 (D.recur.dual.dForm (m + 1))).natTrailingDegree = 1 ∧
      (Polynomial.taylor x0 (D.recur.dual.dForm (m + 1))).coeff 1 = -(D.Z * x0 ^ (m + 1)) := by
  have hZ : D.Z ≠ 0 := by intro h; rw [h] at hx; simp at hx
  have hx0 : x0 ≠ 0 := by intro h; rw [h] at hx; simp at hx
  rw [D.taylor_top hα hβ hr x0 hx]
  have hg0 : ((Polynomial.C (-D.Z) * (Polynomial.X + Polynomial.C x0) ^ (m + 1)).coeff 0) =
      -(D.Z * x0 ^ (m + 1)) := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero]; simp
  have hg0' : (-(D.Z * x0 ^ (m + 1))) ≠ 0 := by simp [hZ, hx0]
  have hne : (Polynomial.C (-D.Z) * (Polynomial.X + Polynomial.C x0) ^ (m + 1)) ≠ 0 := by
    intro h
    apply hg0'
    rw [← hg0, h]; simp
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natTrailingDegree_mul_X_pow hne,
      (Polynomial.natTrailingDegree_eq_zero).mpr (Or.inr (by rw [hg0]; simp [hZ, hx0]))]
  · have := Polynomial.coeff_mul_X_pow (Polynomial.C (-D.Z) * (Polynomial.X + Polynomial.C x0) ^ (m + 1)) 1 0
    rw [zero_add] at this
    rw [this, hg0]

theorem HGData.coeff0_next (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) (x0 : K) (hx : D.Z * x0 = 1) :
    (Polynomial.taylor x0 (D.recur.dual.dForm m)).coeff 0 =
      x0 ^ m * (D.beta.sum - (m + 1) - D.alpha.sum) := by
  rw [Polynomial.taylor_coeff_zero, D.dForm_eq hr, D.sum_next, D.aa_next hα hβ, D.aa_top hα hβ]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_one]
  linear_combination x0 ^ m * (-(D.alpha.sum) - (stirling2 (m + 1) m : K)) * hx

theorem HGData.localShift_eq (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) (x0 : K) (hx : D.Z * x0 = 1) :
    D.recur.dual.localShift x0 = -(m : ℤ) := by
  classical
  have htop := D.trailing_top hα hβ hr x0 hx
  have hZ : D.Z ≠ 0 := by intro h; rw [h] at hx; simp at hx
  have hne : D.recur.dual.dForm (m + 1) ≠ 0 := by
    have hx0 : x0 ≠ 0 := by intro h; rw [h] at hx; simp at hx
    intro h
    have h2 := htop.2
    rw [h] at h2
    simp [hZ, hx0] at h2
  unfold ThetaOperator.localShift
  rw [hr]
  simp only [ThetaOperator.localTaylor_id]
  have hmem : ((((taylor x0 (D.recur.dual.dForm (m + 1))).natTrailingDegree : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) ∈
      ((Finset.range (m + 1 + 1)).filter fun i => D.recur.dual.dForm i ≠ 0).image
        fun i => (((taylor x0 (D.recur.dual.dForm i)).natTrailingDegree : ℕ) : ℤ) - (i : ℤ) :=
    Finset.mem_image.mpr ⟨m + 1, by simp [hne], rfl⟩
  have hval : ((((taylor x0 (D.recur.dual.dForm (m + 1))).natTrailingDegree : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))
      = -(m : ℤ) := by rw [htop.1]; push_cast; ring
  rw [hval] at hmem
  have hmin : (((Finset.range (m + 1 + 1)).filter fun i => D.recur.dual.dForm i ≠ 0).image
        fun i => (((taylor x0 (D.recur.dual.dForm i)).natTrailingDegree : ℕ) : ℤ) - (i : ℤ)).min
      = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    apply le_antisymm (Finset.min_le hmem)
    apply Finset.le_min
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    have hi' : i ≤ m + 1 := by
      have := (Finset.mem_filter.mp hi).1
      simp at this; omega
    by_cases him : i = m + 1
    · subst him
      exact WithTop.coe_le_coe.mpr (le_of_eq hval.symm)
    · have : (i : ℤ) ≤ m := by omega
      have h0 : (0 : ℤ) ≤ ((taylor x0 (D.recur.dual.dForm i)).natTrailingDegree : ℤ) := Int.natCast_nonneg _
      exact WithTop.coe_le_coe.mpr (by omega)
  rw [hmin]
  rfl

theorem HGData.dForm_top_ne (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) (x0 : K) (hx : D.Z * x0 = 1) :
    D.recur.dual.dForm (m + 1) ≠ 0 := by
  have htop := D.trailing_top hα hβ hr x0 hx
  have hZ : D.Z ≠ 0 := by intro h; rw [h] at hx; simp at hx
  have hx0 : x0 ≠ 0 := by intro h; rw [h] at hx; simp at hx
  intro h
  have h2 := htop.2
  rw [h] at h2
  simp [hZ, hx0] at h2

theorem HGData.dTop_eq (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) (x0 : K) (hx : D.Z * x0 = 1) :
    D.recur.dual.dTop = m + 1 := by
  classical
  unfold ThetaOperator.dTop
  rw [hr]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have := (Finset.mem_filter.mp hi).1
    simp at this
    show i ≤ m + 1
    omega
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨by simp, D.dForm_top_ne hα hβ hr x0 hx⟩)

/-- `x₀ = 1/Z` is a regular (Fuchsian) point of the dual operator. -/
theorem HGData.isRegularAt (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) (x0 : K) (hx : D.Z * x0 = 1) :
    D.recur.dual.IsRegularAt x0 := by
  unfold ThetaOperator.IsRegularAt
  rw [D.dTop_eq hα hβ hr x0 hx, D.localShift_eq hα hβ hr x0 hx, ThetaOperator.localTaylor_id,
    (D.trailing_top hα hβ hr x0 hx).1]
  refine ⟨D.dForm_top_ne hα hβ hr x0 hx, ?_⟩
  push_cast; ring

theorem HGData.localIndicial_eq (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1)
    (hr : D.recur.dual.r = m + 1) (x0 : K) (hx : D.Z * x0 = 1) :
    D.recur.dual.localIndicial x0 =
      Polynomial.C (x0 ^ m * (D.beta.sum - (m + 1) - D.alpha.sum)) * descPochhammer K m +
        Polynomial.C (-(D.Z * x0 ^ (m + 1))) * descPochhammer K (m + 1) := by
  unfold ThetaOperator.localIndicial
  rw [hr, D.localShift_eq hα hβ hr x0 hx, Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : ∑ i ∈ Finset.range m, Polynomial.C (if 0 ≤ -(m : ℤ) + i then
      (D.recur.dual.localTaylor x0 i).coeff (-(m : ℤ) + i).toNat else 0) * descPochhammer K i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have : ¬ (0 ≤ -(m : ℤ) + i) := by have := Finset.mem_range.mp hi; omega
    simp [this]
  rw [h0, zero_add]
  have e1 : (-(m : ℤ) + (m : ℤ)).toNat = 0 := by simp
  have e2 : (-(m : ℤ) + ((m + 1 : ℕ) : ℤ)).toNat = 1 := by push_cast; simp
  rw [if_pos (by omega), if_pos (by omega), e1, e2, ThetaOperator.localTaylor_id,
    ThetaOperator.localTaylor_id, D.coeff0_next hα hβ hr x0 hx, (D.trailing_top hα hβ hr x0 hx).2]

end Loc

/-- The local indicial polynomial of an order-1 term at `1/Z`:
`-(Z⁻¹)^m · ρ(ρ-1)…(ρ-m+1) · (ρ - (Σβ - Σα - 1))`. -/
theorem HGData.localIndicial_factor (D : HGData K) {m : ℕ} (hZ : D.Z ≠ 0)
    (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1) :
    D.recur.dual.localIndicial (D.Z⁻¹ : K) =
      Polynomial.C (-(D.Z⁻¹ ^ m)) *
        (descPochhammer K m * (Polynomial.X - Polynomial.C (D.beta.sum - D.alpha.sum - 1))) := by
  have hr : D.recur.dual.r = m + 1 := by rw [D.dual_r hZ, hα, hβ]; simp
  have hx : D.Z * D.Z⁻¹ = 1 := mul_inv_cancel₀ hZ
  rw [D.localIndicial_eq hα hβ hr _ hx]
  set d : K := D.beta.sum - (m + 1) - D.alpha.sum with hd
  have hc2 : -(D.Z * D.Z⁻¹ ^ (m + 1)) = -(D.Z⁻¹ ^ m) := by
    rw [pow_succ, ← mul_assoc, mul_comm D.Z, mul_assoc, hx]; ring
  rw [hc2, descPochhammer_succ_right]
  have : D.beta.sum - D.alpha.sum - 1 = d + m := by rw [hd]; ring
  rw [this]
  simp only [map_mul, map_neg, map_add, map_natCast]
  ring

/-- **D(1), the exponents at the finite singular point.**  For a balanced order-`m + 1` term with
`Z ≠ 0` the exponents of the dual operator at `x₀ = 1/Z` are `{0, …, m - 1}` and `Σβ - Σα - 1`
(the Fuchs relation). -/
theorem HGData.finiteExps_eq (D : HGData K) {m : ℕ} (hZ : D.Z ≠ 0)
    (hα : Multiset.card D.alpha = m + 1) (hβ : Multiset.card D.beta = m + 1) :
    D.recur.finiteExps (D.Z⁻¹ : K) =
      (Multiset.range m).map (fun j : ℕ => (j : K)) + {D.beta.sum - D.alpha.sum - 1} := by
  have hx0 : D.Z⁻¹ ≠ 0 := inv_ne_zero hZ
  unfold Recurrence.finiteExps ThetaOperator.localExps
  rw [D.localIndicial_factor hZ hα hβ, Polynomial.roots_C_mul _ (neg_ne_zero.mpr (pow_ne_zero _ hx0)),
    Polynomial.roots_mul (mul_ne_zero (monic_descPochhammer K m).ne_zero (Polynomial.X_sub_C_ne_zero _)),
    roots_descPochhammer, Polynomial.roots_X_sub_C]

end

end CatalanCore.Uniform.Content.Generic.HOL
