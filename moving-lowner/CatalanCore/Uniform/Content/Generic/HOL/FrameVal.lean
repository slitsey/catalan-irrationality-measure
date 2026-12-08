module

public import CatalanCore.Uniform.Content.Generic.HOL.Frame
public import Mathlib.RingTheory.Valuation.Basic
public import CatalanCore.Uniform.Content.Generic.UR.LocalForm

@[expose] public section

/-!
# The Cauchy/Löwner frame: the normalisation `A = p^{κ+1} Φ` and its valuation facts (ledger entry C07)

[F2] Definition 1.1 (hypotheses (C1), (C2)), Proposition 3.1 (integrality of `A`), (1.1) the content
`v_p(det Φ) = v(det A) − (κ+1) n`; [BCF] §0.  Everything is over a field `K` with an additive valuation `v`
(the Gauss valuation of `ℚ_p(x)`, say) and an element `p` with `v p = 1`.

* `Sep v F` is (C1): `v(t' − t) ≤ 1` for distinct nodes.
* `PolarDepth v p κ F` is (C2): `p^κ f_t` integral on the nodes and `p^{κ+1} d_t` integral on the double nodes.
  The paper's `κ` is the *least* such integer; every statement below holds for every such `κ`.
* `normA p κ F = p^{κ+1} • Φ`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

section Aux

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- `v(a w⁻¹) ≥ 0` when `v a = 1 ≥ v w`. -/
theorem v_mul_inv_nonneg {a w : K} (ha : v a = 1) (hw : v w ≤ 1) : 0 ≤ v (a * w⁻¹) := by
  have hm : ∃ m : ℤ, v w = (m : WithTop ℤ) := by
    cases h : v w with
    | top => rw [h] at hw; simp at hw
    | coe m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := hm
  rw [AddValuation.map_mul, AddValuation.map_inv, ha, hm]
  rw [hm] at hw
  have : m ≤ 1 := by exact_mod_cast hw
  have h2 : (1 : WithTop ℤ) + -(m : WithTop ℤ) = ((1 - m : ℤ) : WithTop ℤ) := by
    norm_cast
  rw [h2]
  exact_mod_cast (by omega : (0:ℤ) ≤ 1 - m)

/-- `v(a w⁻¹) ≥ 1` when `v a = 1` and `v w = 0`. -/
theorem v_mul_inv_ge_one {a w : K} (ha : v a = 1) (hw : v w = 0) : 1 ≤ v (a * w⁻¹) := by
  rw [AddValuation.map_mul, AddValuation.map_inv, ha, hw]
  simp

/-- An integral matrix has integral determinant. -/
theorem v_det_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : ∀ i j, 0 ≤ v (A i j)) :
    0 ≤ v A.det := by
  rw [Matrix.det_apply]
  apply AddValuation.map_le_sum
  intro σ _
  have hp : 0 ≤ v (∏ i, A (σ i) i) := by
    refine Finset.prod_induction _ (fun x => 0 ≤ v x) ?_ (by simp) ?_
    · intro a b ha hb
      rw [AddValuation.map_mul]; exact add_nonneg ha hb
    · intro i _; exact h _ _
  simp only [Units.smul_def, zsmul_eq_mul]
  have : v ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [AddValuation.map_mul, this, zero_add]
  exact hp

/-- An integer `z ≠ 0` with `|z| < q²` has `v(z) ≤ 1` (`q` prime, `v` the `q`-adic valuation on `ℤ`). -/
theorem v_int_le_one {q : ℕ} (hq : q.Prime) (hpv : PAdicVal v q) {z : ℤ} (hz : z ≠ 0)
    (hlt : z.natAbs < q ^ 2) : v (z : K) ≤ 1 := by
  have hn0 : z.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hz
  have hv : v (z : K) = v ((z.natAbs : ℕ) : K) := by
    rcases Int.natAbs_eq z with h | h
    · have : (z : K) = ((z.natAbs : ℕ) : K) := by
        conv_lhs => rw [h]
        simp
      rw [this]
    · have : (z : K) = -((z.natAbs : ℕ) : K) := by
        conv_lhs => rw [h]
        simp
      rw [this, AddValuation.map_neg]
  rw [hv, hpv.nat _ (Nat.pos_of_ne_zero hn0)]
  have h2 : multiplicity q z.natAbs < 2 := by
    by_contra hcon
    have h3 := (Nat.pow_dvd_iff_le_multiplicity (k := 2) hq.ne_one hn0).2 (by omega)
    have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h3
    omega
  exact_mod_cast (by omega : multiplicity q z.natAbs ≤ 1)

/-- `0 ≤ N + x` with `N : ℕ` gives `−N ≤ x`. -/
theorem neg_le_of_nonneg_add {N : ℕ} {x : WithTop ℤ} (h : 0 ≤ ((N : ℕ) : WithTop ℤ) + x) :
    (((-(N : ℤ)) : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => simp
  | coe m =>
    have : (0 : ℤ) ≤ (N : ℤ) + m := by exact_mod_cast h
    exact_mod_cast (by omega : -(N : ℤ) ≤ m)

end Aux

namespace CauchyFrame

variable {K : Type*} [Field K]

/-- **(C1) node separation** ([F2] Def 1.1): `v_p(t' − t) ≤ 1` for distinct nodes. -/
def Sep (v : AddValuation K (WithTop ℤ)) (F : CauchyFrame K) : Prop :=
  ∀ t ∈ F.nodes, ∀ t' ∈ F.nodes, t ≠ t' → v (((t' - t : ℤ) : K)) ≤ 1

/-- **The bulk range of the node set**: the nodes differ by less than `q²` (`q² >` the node span; the same
form as `UR.ConfRange`, [F1] §1 / [F2] (C1) `t₊ < p²`). -/
def BulkRange (F : CauchyFrame K) (q : ℕ) : Prop :=
  ∀ a ∈ F.nodes, ∀ b ∈ F.nodes, (a - b).natAbs < q ^ 2

/-- **(C1) is the bulk range**: `v(t' − t) ≤ 1` for distinct nodes follows from `|t' − t| < q²`. -/
theorem Sep_of_bulkRange {v : AddValuation K (WithTop ℤ)} {q : ℕ} (hq : q.Prime) (hpv : PAdicVal v q)
    {F : CauchyFrame K} (hr : F.BulkRange q) : F.Sep v := by
  intro t ht t' ht' hne
  have h0 : t' - t ≠ 0 := fun h => hne (by omega)
  have hlt : (t' - t).natAbs < q ^ 2 := hr t' ht' t ht
  exact v_int_le_one hq hpv h0 hlt

/-- **(C2) polar depth `κ`** ([F2] Def 1.1): `p^κ f_t` is integral at every node and `p^{κ+1} d_t` at every
double node.  The paper's `κ` is the least such `κ`. -/
def PolarDepth (v : AddValuation K (WithTop ℤ)) (p : K) (κ : ℕ) (F : CauchyFrame K) : Prop :=
  (∀ t ∈ F.nodes, 0 ≤ v (p ^ κ * F.f t)) ∧ (∀ t ∈ F.R ∩ F.C, 0 ≤ v (p ^ (κ + 1) * F.d t))

/-- **The normalisation** `A = p^{κ+1} Φ` ([F2] (1.1)). -/
def normA (p : K) (κ : ℕ) (F : CauchyFrame K) : Matrix (Fin F.n) (Fin F.n) K :=
  (p ^ (κ + 1)) • F.lowner

theorem normA_apply (p : K) (κ : ℕ) (F : CauchyFrame K) (r s : Fin F.n) :
    F.normA p κ r s = p ^ (κ + 1) * F.lowner r s := by
  simp [normA]

/-- The off-diagonal entry of `A` as `p · (t' − t)⁻¹ · (p^κ f_{t'} − p^κ f_t)`. -/
theorem normA_apply_ne (p : K) (κ : ℕ) (F : CauchyFrame K) (r s : Fin F.n) (h : F.xs r ≠ F.ys s) :
    F.normA p κ r s =
      (p * (((F.ys s - F.xs r : ℤ) : K))⁻¹) * (p ^ κ * F.f (F.ys s) - p ^ κ * F.f (F.xs r)) := by
  rw [normA_apply, lowner_apply_ne F r s h]
  ring

/-- **Integrality of `A`** ([F2] Proposition 3.1, first line): under (C1), (C2), `A = p^{κ+1} Φ` is
integral (`v p = 1`). -/
theorem normA_integral_of_sep {v : AddValuation K (WithTop ℤ)} {p : K} {κ : ℕ} (hp : v p = 1)
    {F : CauchyFrame K} (hS : F.Sep v) (hκ : F.PolarDepth v p κ) (r s : Fin F.n) :
    0 ≤ v (F.normA p κ r s) := by
  by_cases h : F.xs r = F.ys s
  · rw [normA_apply, lowner_apply_diag F r s h]
    apply hκ.2
    simp only [Finset.mem_inter, R, C, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨r, rfl⟩, ⟨s, h.symm⟩⟩
  · rw [normA_apply_ne p κ F r s h, AddValuation.map_mul]
    have h1 := v_mul_inv_nonneg (a := p) (w := ((F.ys s - F.xs r : ℤ) : K)) hp
      (hS _ (xs_mem_nodes F r) _ (ys_mem_nodes F s) h)
    have h2 : 0 ≤ v (p ^ κ * F.f (F.ys s) - p ^ κ * F.f (F.xs r)) :=
      le_trans (le_min (hκ.1 _ (ys_mem_nodes F s)) (hκ.1 _ (xs_mem_nodes F r))) (v.map_sub _ _)
    exact add_nonneg h1 h2

/-- **Across fibres** ([F2] Proposition 3.1(2)): if `v(t' − t) = 0` then `v(A[t,t']) ≥ 1`. -/
theorem normA_across {v : AddValuation K (WithTop ℤ)} {p : K} {κ : ℕ} (hp : v p = 1)
    {F : CauchyFrame K} (hκ : F.PolarDepth v p κ) (r s : Fin F.n) (h : F.xs r ≠ F.ys s)
    (hu : v (((F.ys s - F.xs r : ℤ) : K)) = 0) : 1 ≤ v (F.normA p κ r s) := by
  rw [normA_apply_ne p κ F r s h, AddValuation.map_mul]
  have h1 := v_mul_inv_ge_one (a := p) (w := ((F.ys s - F.xs r : ℤ) : K)) hp hu
  have h2 : 0 ≤ v (p ^ κ * F.f (F.ys s) - p ^ κ * F.f (F.xs r)) :=
    le_trans (le_min (hκ.1 _ (ys_mem_nodes F s)) (hκ.1 _ (xs_mem_nodes F r))) (v.map_sub _ _)
  calc (1 : WithTop ℤ) = 1 + 0 := by simp
    _ ≤ _ := add_le_add h1 h2

/-- `det A = (p^{κ+1})^n det Φ`. -/
theorem det_normA (p : K) (κ : ℕ) (F : CauchyFrame K) :
    (F.normA p κ).det = (p ^ (κ + 1)) ^ F.n * F.lowner.det := by
  simp [normA]

/-- `v(det A) = (κ+1) n + v(det Φ)` ([F2] (1.1), the normalisation half). -/
theorem v_det_normA {v : AddValuation K (WithTop ℤ)} {p : K} (hp : v p = 1) (κ : ℕ)
    (F : CauchyFrame K) :
    v (F.normA p κ).det = (((κ + 1) * F.n : ℕ) : WithTop ℤ) + v F.lowner.det := by
  rw [det_normA, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hp]
  have : F.n • ((κ + 1) • (1 : WithTop ℤ)) = (((κ + 1) * F.n : ℕ) : WithTop ℤ) := by
    rw [smul_smul, nsmul_one, mul_comm]
  rw [this]

/-- **The trivial lower bound** `v(det Φ) ≥ −(κ+1) n` ([F2] Proposition 5.1's local form). -/
theorem v_det_lowner_ge_of_sep {v : AddValuation K (WithTop ℤ)} {p : K} {κ : ℕ} (hp : v p = 1)
    {F : CauchyFrame K} (hS : F.Sep v) (hκ : F.PolarDepth v p κ) :
    (((-(((κ + 1) * F.n : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ v F.lowner.det := by
  have h0 : 0 ≤ v (F.normA p κ).det := v_det_nonneg _ (normA_integral_of_sep hp hS hκ)
  rw [v_det_normA hp] at h0
  exact neg_le_of_nonneg_add h0

/-- **`A` is integral in the bulk range** ([F2] Prop 3.1): (C1) is derived from `|t' − t| < q²`. -/
theorem normA_integral {v : AddValuation K (WithTop ℤ)} {p : K} {κ : ℕ} (hp : v p = 1) {q : ℕ}
    (hq : q.Prime) (hpv : PAdicVal v q) {F : CauchyFrame K} (hr : F.BulkRange q)
    (hκ : F.PolarDepth v p κ) (r s : Fin F.n) : 0 ≤ v (F.normA p κ r s) :=
  normA_integral_of_sep hp (Sep_of_bulkRange hq hpv hr) hκ r s

/-- **The trivial bound in the bulk range.** -/
theorem v_det_lowner_ge {v : AddValuation K (WithTop ℤ)} {p : K} {κ : ℕ} (hp : v p = 1) {q : ℕ}
    (hq : q.Prime) (hpv : PAdicVal v q) {F : CauchyFrame K} (hr : F.BulkRange q)
    (hκ : F.PolarDepth v p κ) :
    (((-(((κ + 1) * F.n : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ v F.lowner.det :=
  v_det_lowner_ge_of_sep hp (Sep_of_bulkRange hq hpv hr) hκ

end CauchyFrame

end

end CatalanCore.Uniform.Content.Generic.HOL
