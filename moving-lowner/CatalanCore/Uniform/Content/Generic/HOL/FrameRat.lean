module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameVal
public import CatalanCore.Uniform.Content.Generic.HOL.FrameDiv
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-!
# The polar depth of a rational frame (ledger entry C07; [F2] Definition 1.2, (C2))

For the frame of rational data `r(z) = Σ c_{j,m}(z + s_j)^{-m} + q(z)` ([F2] Def 1.2) the polar depth `κ` of (C2)
is bounded by the pole level of the shifts.  With `W` an upper bound of `v(k + s_j)` for `k < T` and `M` a bound of
the pole orders, **every** `κ` with `M·W ≤ κ` and `(M+1)·W ≤ κ + 1` is a polar depth (`PolarDepth`): `p^κ f_t` and
`p^{κ+1} d_t` are integral on the nodes `t ≤ T`.

(The paper writes `κ ≤ M·max v_p(k + s_j)` ([F2] after Def 1.2, [BCF] §0).  For the diagonal `d_t`, whose
terms carry `(z + s_j)^{-m-1}`, the exact requirement is `κ + 1 ≥ (M+1)·W`: the paper's bound is the case `W ≤ 1`
(simple poles, `v(k + s_j) ≤ 1`, where `M·W = (M+1)W − 1`); for `W ≥ 2` it is `(M+1)W − 1`.)
Hypotheses are the paper's own `p`-integrality of the data (`p` prime to the denominators of `s_j`, `c_{j,m}`, `q`;
[F2] Proposition 3.2) and of the free constants `x`, `e₀`, `ι`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

section Aux

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

theorem v_list_sum_nonneg (L : List K) (h : ∀ x ∈ L, 0 ≤ v x) : 0 ≤ v L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons]
    exact le_trans (le_min (h a (by simp)) (ih fun x hx => h x (by simp [hx]))) (v.map_add _ _)

/-- `v((x^m)⁻¹) ≥ −m W` when `x = 0` or `v x ≤ W` (`0⁻¹ = 0` has valuation `⊤`). -/
theorem v_inv_pow_ge {x : K} {W : ℕ} (hx : x = 0 ∨ v x ≤ (W : ℕ)) (m : ℕ) :
    (((-((m * W : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ v ((x ^ m)⁻¹) := by
  rcases hx with rfl | hx
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [zero_pow (by omega), inv_zero, AddValuation.map_zero]; exact le_top
  have hm : ∃ a : ℤ, v x = (a : WithTop ℤ) := by
    cases h : v x with
    | top => rw [h] at hx; simp at hx
    | coe a => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hm
  rw [ha] at hx
  have hxa : a ≤ (W : ℤ) := by exact_mod_cast hx
  rw [AddValuation.map_inv, AddValuation.map_pow, ha]
  have : m • (a : WithTop ℤ) = ((m * a : ℤ) : WithTop ℤ) := by
    rw [← WithTop.coe_nsmul, nsmul_eq_mul]
  rw [this]
  have h2 : -(((m * a : ℤ)) : WithTop ℤ) = ((-(m * a) : ℤ) : WithTop ℤ) := by norm_cast
  rw [h2]
  have : -((m * W : ℕ) : ℤ) ≤ -(m * a) := by
    push_cast
    nlinarith [Int.natCast_nonneg m]
  exact_mod_cast this

/-- `0 ≤ κ' + b + c` from `v c ≥ −mW`, `0 ≤ v b`, `mW ≤ κ'`. -/
theorem nonneg_of_parts {b c : WithTop ℤ} {κ' : ℕ} {mW : ℕ} (hb : 0 ≤ b)
    (hc : (((-(mW : ℤ)) : ℤ) : WithTop ℤ) ≤ c) (h : mW ≤ κ') :
    0 ≤ ((κ' : ℕ) : WithTop ℤ) + b + c := by
  cases b with
  | top => simp
  | coe b' =>
    cases c with
    | top => simp
    | coe c' =>
      have hb' : (0 : ℤ) ≤ b' := by exact_mod_cast hb
      have hc' : -(mW : ℤ) ≤ c' := by exact_mod_cast hc
      have : (0 : ℤ) ≤ (κ' : ℤ) + b' + c' := by omega
      exact_mod_cast this

/-- The value of an integral polynomial at a natural number is integral. -/
theorem v_eval_nat_nonneg (hint : ∀ m : ℕ, 0 ≤ v (m : K)) (q : K[X]) (hq : ∀ i, 0 ≤ v (q.coeff i))
    (k : ℕ) : 0 ≤ v (q.eval (k : K)) := by
  rw [Polynomial.eval_eq_sum_range]
  refine AddValuation.map_le_sum _ fun i _ => ?_
  rw [AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (hq i) (nsmul_nonneg (hint k) i)

end Aux

section Depth

variable {K : Type*} [Field K]

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- The largest pole order of the data. -/
def RatData.maxOrd (D : RatData K) : ℕ := (D.terms.map RatTerm.ord).foldr max 0

/-- The pole level `W`: the largest `v(k + s_j)` (as a natural number) over the terms and `k < T`. -/
def RatData.poleLevel (v : AddValuation K (WithTop ℤ)) (D : RatData K) (T : ℕ) : ℕ :=
  (D.terms.map fun t => (Finset.range T).sup fun k => ((v ((k : K) + t.shift)).untopD 0).toNat).foldr max 0

/-- **The polar depth chosen from the data**: the least `κ` with `M·W ≤ κ` and `(M+1)·W ≤ κ + 1`
(`M` the largest pole order, `W` the pole level below `T`). -/
def RatData.polarDepthOf (v : AddValuation K (WithTop ℤ)) (D : RatData K) (T : ℕ) : ℕ :=
  max (D.maxOrd * D.poleLevel v T) ((D.maxOrd + 1) * D.poleLevel v T - 1)

theorem RatData.ord_le_maxOrd (D : RatData K) {t : RatTerm K} (ht : t ∈ D.terms) : t.ord ≤ D.maxOrd :=
  le_foldr_max (List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem RatData.level_le (v : AddValuation K (WithTop ℤ)) (D : RatData K) (T : ℕ) {t : RatTerm K}
    (ht : t ∈ D.terms) {k : ℕ} (hk : k < T) :
    (k : K) + t.shift = 0 ∨ v ((k : K) + t.shift) ≤ ((D.poleLevel v T : ℕ) : WithTop ℤ) := by
  by_cases h0 : (k : K) + t.shift = 0
  · exact Or.inl h0
  right
  have hne : v ((k : K) + t.shift) ≠ ⊤ := fun h => h0 ((AddValuation.top_iff v).mp h)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  have hb : m.toNat ≤ D.poleLevel v T := by
    refine le_trans ?_ (le_foldr_max (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have := Finset.le_sup (s := Finset.range T) (f := fun k => ((v ((k : K) + t.shift)).untopD 0).toNat) (b := k) (Finset.mem_range.mpr hk)
    rw [← hm] at this
    simpa using this
  rw [← hm]
  calc (m : WithTop ℤ) ≤ ((m.toNat : ℕ) : WithTop ℤ) := by exact_mod_cast Int.self_le_toNat m
    _ ≤ _ := by exact_mod_cast hb

/-- The largest node (as a natural number). -/
def CauchyFrame.maxNode (F : CauchyFrame K) : ℕ := F.nodes.sup Int.toNat

theorem CauchyFrame.toNat_le_maxNode (F : CauchyFrame K) {t : ℤ} (ht : t ∈ F.nodes) : t.toNat ≤ F.maxNode :=
  Finset.le_sup (f := Int.toNat) ht

end Depth

namespace CauchyFrame

variable {K : Type*} [Field K]

/-- **The free constant `x` enters the Löwner matrix of a rational frame only on the double diagonal**
([F2] Corollary 7: `Φ(x) = Φ(0) + x·diag(ι)`). -/
theorem lowner_ofRat_x (D : RatData K) (x e₀ : K) (ι : ℕ → K) {n : ℕ} (xs ys : Fin n → ℤ)
    (hxs : Function.Injective xs) (hys : Function.Injective ys) (r s : Fin n) :
    (ofRat D x e₀ ι xs ys hxs hys).lowner r s =
      (ofRat D 0 e₀ ι xs ys hxs hys).lowner r s + (if xs r = ys s then x * ι (xs r).toNat else 0) := by
  by_cases h : xs r = ys s
  · rw [lowner_apply_diag (ofRat D x e₀ ι xs ys hxs hys) r s h,
      lowner_apply_diag (ofRat D 0 e₀ ι xs ys hxs hys) r s h]
    simp only [ofRat, RatData.diag, h, ↓reduceIte]
    ring
  · rw [lowner_apply_ne (ofRat D x e₀ ι xs ys hxs hys) r s h,
      lowner_apply_ne (ofRat D 0 e₀ ι xs ys hxs hys) r s h]
    simp [ofRat, h]

/-- The off-diagonal entry of a rational frame on integer nodes `0 ≤ t < t'`:
`(Σ_{t ≤ k < t'} r(k))/(t' − t)`. -/
theorem lowner_ofRat_off (D : RatData K) (x e₀ : K) (ι : ℕ → K) {n : ℕ} (xs ys : Fin n → ℤ)
    (hxs : Function.Injective xs) (hys : Function.Injective ys) (r s : Fin n) (h0 : 0 ≤ xs r)
    (hlt : xs r < ys s) :
    (ofRat D x e₀ ι xs ys hxs hys).lowner r s =
      (((ys s - xs r : ℤ) : K))⁻¹ * ∑ k ∈ Finset.Ico (xs r).toNat (ys s).toNat, D.r (k : K) := by
  have h : xs r ≠ ys s := ne_of_lt hlt
  rw [lowner_apply_ne (ofRat D x e₀ ι xs ys hxs hys) r s h]
  simp only [ofRat]
  rw [ofRat_f_sub D (xs r).toNat (ys s).toNat (by omega)]

/-- **Polar depth of a rational frame, parametrised** ([F2] Def 1.2, (C2)): any `κ` with the two conditions. -/
theorem polarDepth_ofRat_param {v : AddValuation K (WithTop ℤ)} {p : K} (hp : v p = 1)
    (hint : ∀ m : ℕ, 0 ≤ v (m : K)) (D : RatData K) (x e₀ : K) (ι : ℕ → K)
    (hx : 0 ≤ v x) (he : 0 ≤ v e₀) (hι : ∀ t, 0 ≤ v (ι t))
    (hc : ∀ t ∈ D.terms, 0 ≤ v t.coeff) (hq : ∀ i, 0 ≤ v (D.q.coeff i))
    (M W T : ℕ) (hM : ∀ t ∈ D.terms, t.ord ≤ M)
    (hW : ∀ t ∈ D.terms, ∀ k < T, (k : K) + t.shift = 0 ∨ v ((k : K) + t.shift) ≤ (W : ℕ))
    {n : ℕ} (xs ys : Fin n → ℤ) (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (hT : ∀ t ∈ (ofRat D x e₀ ι xs ys hxs hys).nodes, t.toNat ≤ T)
    {κ : ℕ} (hκ1 : M * W ≤ κ) (hκ2 : (M + 1) * W ≤ κ + 1) :
    (ofRat D x e₀ ι xs ys hxs hys).PolarDepth v p κ := by
  have hpκ : ∀ e : ℕ, v (p ^ e) = (e : WithTop ℤ) := fun e => by
    rw [AddValuation.map_pow, hp]; simp
  -- each summand of `r(k)` and `r'(k)` after multiplying by `p^κ`, `p^{κ+1}`
  have hr : ∀ k < T, 0 ≤ v (p ^ κ * D.r (k : K)) := by
    intro k hk
    unfold RatData.r
    rw [mul_add]
    refine le_trans (le_min ?_ ?_) (v.map_add _ _)
    · rw [← List.sum_map_mul_left]
      refine v_list_sum_nonneg _ fun y hy => ?_
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hy
      rw [AddValuation.map_mul, AddValuation.map_mul, hpκ]
      have h1 := v_inv_pow_ge (hW t' ht' k hk) t'.ord
      have := nonneg_of_parts (hc t' ht') h1 (le_trans (Nat.mul_le_mul_right W (hM t' ht')) hκ1)
      simpa [add_assoc] using this
    · rw [AddValuation.map_mul, hpκ]
      exact add_nonneg (by exact_mod_cast Nat.zero_le _) (v_eval_nat_nonneg hint D.q hq k)
  have hdr : ∀ k < T, 0 ≤ v (p ^ (κ + 1) * D.dr (k : K)) := by
    intro k hk
    unfold RatData.dr
    rw [mul_add]
    refine le_trans (le_min ?_ ?_) (v.map_add _ _)
    · rw [← List.sum_map_mul_left]
      refine v_list_sum_nonneg _ fun y hy => ?_
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hy
      rw [AddValuation.map_mul, AddValuation.map_mul, hpκ, AddValuation.map_neg, AddValuation.map_mul]
      have h1 := v_inv_pow_ge (hW t' ht' k hk) (t'.ord + 1)
      have h2 : 0 ≤ v (t'.ord : K) + v t'.coeff := add_nonneg (hint _) (hc t' ht')
      have := nonneg_of_parts h2 h1
        (le_trans (Nat.mul_le_mul_right W (Nat.succ_le_succ (hM t' ht'))) hκ2)
      simpa [add_assoc, mul_comm] using this
    · rw [AddValuation.map_mul, hpκ]
      refine add_nonneg (by exact_mod_cast Nat.zero_le _) (v_eval_nat_nonneg hint (derivative D.q) (fun i => ?_) k)
      rw [Polynomial.coeff_derivative, AddValuation.map_mul]
      have := hint (i + 1)
      push_cast at this
      exact add_nonneg (hq _) this
  constructor
  · intro t ht
    show 0 ≤ v (p ^ κ * D.f t.toNat)
    unfold RatData.f
    rw [Finset.mul_sum]
    refine AddValuation.map_le_sum _ fun k hk => hr k (lt_of_lt_of_le (Finset.mem_range.mp hk) (hT t ht))
  · intro t ht
    have htn := hT t (Finset.mem_union_left _ (Finset.mem_inter.mp ht).1)
    show 0 ≤ v (p ^ (κ + 1) * D.diag x e₀ ι t.toNat)
    unfold RatData.diag RatData.dsum
    rw [mul_add]
    refine le_trans (le_min ?_ ?_) (v.map_add _ _)
    · rw [AddValuation.map_mul, hpκ]
      refine add_nonneg (by exact_mod_cast Nat.zero_le _) ?_
      refine le_trans (le_min ?_ ?_) (v.map_sub _ _)
      · rw [AddValuation.map_mul]; exact add_nonneg hx (hι _)
      · exact he
    · rw [Finset.mul_sum]
      exact AddValuation.map_le_sum _ fun k hk => hdr k (lt_of_lt_of_le (Finset.mem_range.mp hk) htn)

/-- **The polar depth of a rational frame is the one chosen from the data** ([F2] Def 1.2, (C2)): with
`κ = D.polarDepthOf v maxNode`, the least `κ` with `M·W ≤ κ`, `(M+1)·W ≤ κ+1`, `PolarDepth` holds (no hypothesis
on `κ`; only the `p`-integrality of the data). -/
theorem polarDepth_ofRat {v : AddValuation K (WithTop ℤ)} {p : K} (hp : v p = 1)
    (hint : ∀ m : ℕ, 0 ≤ v (m : K)) (D : RatData K) (x e₀ : K) (ι : ℕ → K)
    (hx : 0 ≤ v x) (he : 0 ≤ v e₀) (hι : ∀ t, 0 ≤ v (ι t))
    (hc : ∀ t ∈ D.terms, 0 ≤ v t.coeff) (hq : ∀ i, 0 ≤ v (D.q.coeff i))
    {n : ℕ} (xs ys : Fin n → ℤ) (hxs : Function.Injective xs) (hys : Function.Injective ys) :
    (ofRat D x e₀ ι xs ys hxs hys).PolarDepth v p
      (D.polarDepthOf v (ofRat D x e₀ ι xs ys hxs hys).maxNode) := by
  refine polarDepth_ofRat_param hp hint D x e₀ ι hx he hι hc hq D.maxOrd
    (D.poleLevel v (ofRat D x e₀ ι xs ys hxs hys).maxNode) (ofRat D x e₀ ι xs ys hxs hys).maxNode
    (fun t ht => D.ord_le_maxOrd ht) (fun t ht k hk => D.level_le v _ ht hk) xs ys hxs hys
    (fun t ht => (ofRat D x e₀ ι xs ys hxs hys).toNat_le_maxNode ht) ?_ ?_
  · exact le_max_left _ _
  · have := le_max_right (D.maxOrd * D.poleLevel v (ofRat D x e₀ ι xs ys hxs hys).maxNode)
      ((D.maxOrd + 1) * D.poleLevel v (ofRat D x e₀ ι xs ys hxs hys).maxNode - 1)
    unfold RatData.polarDepthOf
    omega

/-- **`A` is integral for the rational frame, in the bulk range** (no hypothesis on `κ`). -/
theorem normA_integral_ofRat {v : AddValuation K (WithTop ℤ)} {p : K} (hp : v p = 1) {q : ℕ}
    (hq : q.Prime) (hpv : PAdicVal v q) (hint : ∀ m : ℕ, 0 ≤ v (m : K)) (D : RatData K) (x e₀ : K)
    (ι : ℕ → K) (hx : 0 ≤ v x) (he : 0 ≤ v e₀) (hι : ∀ t, 0 ≤ v (ι t))
    (hc : ∀ t ∈ D.terms, 0 ≤ v t.coeff) (hqc : ∀ i, 0 ≤ v (D.q.coeff i))
    {n : ℕ} (xs ys : Fin n → ℤ) (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (hr : (ofRat D x e₀ ι xs ys hxs hys).BulkRange q) (r s : Fin n) :
    0 ≤ v ((ofRat D x e₀ ι xs ys hxs hys).normA p
      (D.polarDepthOf v (ofRat D x e₀ ι xs ys hxs hys).maxNode) r s) :=
  normA_integral hp hq hpv hr (polarDepth_ofRat hp hint D x e₀ ι hx he hι hc hqc xs ys hxs hys) r s

/-- **The content identity for the rational frame, in the bulk range** ([F2] (1.1)): `κ` is the one chosen
from the data. -/
theorem v_det_lowner_eq_ofRat {v : AddValuation K (WithTop ℤ)} {p : K} (hp : v p = 1) {q : ℕ}
    (hq : q.Prime) (hpv : PAdicVal v q) (hint : ∀ m : ℕ, 0 ≤ v (m : K)) (D : RatData K) (x e₀ : K)
    (ι : ℕ → K) (hx : 0 ≤ v x) (he : 0 ≤ v e₀) (hι : ∀ t, 0 ≤ v (ι t))
    (hc : ∀ t ∈ D.terms, 0 ≤ v t.coeff) (hqc : ∀ i, 0 ≤ v (D.q.coeff i))
    {n : ℕ} (xs ys : Fin n → ℤ) (hxs : Function.Injective xs) (hys : Function.Injective ys)
    (hr : (ofRat D x e₀ ι xs ys hxs hys).BulkRange q)
    (hdet : (ofRat D x e₀ ι xs ys hxs hys).lowner.det ≠ 0) (B : ℕ)
    (hB : ∀ k < n, elemExp v ((ofRat D x e₀ ι xs ys hxs hys).normA p
      (D.polarDepthOf v (ofRat D x e₀ ι xs ys hxs hys).maxNode)) k ≤ B) :
    v (ofRat D x e₀ ι xs ys hxs hys).lowner.det +
        (((D.polarDepthOf v (ofRat D x e₀ ι xs ys hxs hys).maxNode + 1) * n : ℕ) : WithTop ℤ) =
      (((∑ j ∈ Finset.Icc 1 B, cntGe v ((ofRat D x e₀ ι xs ys hxs hys).normA p
        (D.polarDepthOf v (ofRat D x e₀ ι xs ys hxs hys).maxNode)) j : ℕ) : ℤ) : WithTop ℤ) :=
  v_det_lowner_eq hp hq hpv hr (polarDepth_ofRat hp hint D x e₀ ι hx he hι hc hqc xs ys hxs hys) hdet B hB

end CauchyFrame

end

end CatalanCore.Uniform.Content.Generic.HOL
