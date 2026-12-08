module

public import CatalanCore.Uniform.Content.Generic.UR.MinorRel
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The Heine lemma for point-mass class forms (spec A9; frame-A lists of row L4)

A class form that is a sum of point masses `ℒ = Σ_k ω_k ev_{x_k}` has the Hankel matrix
`H_{rs} = Σ_k ω_k x_k^{r+s}`.  Heine's formula: every leading `j`-minor is `Σ_{|S| = j} ∏_{k∈S} ω_k · Vand(S)²`.
For ALL minors (rows `f`, columns `g`) the same Cauchy–Binet expansion reads
`Σ_{|S| = j} ∏ ω_k · det (x_k^{f_r}) · det (x_k^{g_s})`.

`heine_minorRel`: with the points in the class disc (`v (x_k) ≥ 1`, centred coordinates, i.e. `x_k` the
position minus the class centre) and weights `v (ω_k) ≥ a_k` with `a` monotone, the Hankel matrix satisfies
`MinorRel` with the rungs `a_i + 2 i`, `i < n`.  The rank bound `n` is built in.  Pure algebra.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

noncomputable section

section Heine

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The Hankel matrix of the point-mass form `Σ_{k<n} ω_k ev_{x_k}`. -/
def pointHankel (n : ℕ) (ω x : ℕ → K) (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  Matrix.of fun r s => ∑ k : Fin n, ω k * x k ^ ((r : ℕ) + s)

/-- `A_{rk} = ω_k x_k^r`. -/
def ptA (n : ℕ) (ω x : ℕ → K) (h : ℕ) : Matrix (Fin h) (Fin n) K :=
  Matrix.of fun r k => ω k * x k ^ (r : ℕ)

/-- `B_{ks} = x_k^s`. -/
def ptB (n : ℕ) (x : ℕ → K) (h : ℕ) : Matrix (Fin n) (Fin h) K :=
  Matrix.of fun k s => x k ^ (s : ℕ)

lemma pointHankel_eq (n : ℕ) (ω x : ℕ → K) (h : ℕ) :
    pointHankel n ω x h = ptA n ω x h * ptB n x h := by
  ext r s
  simp only [pointHankel, ptA, ptB, Matrix.of_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma v_pow_ge_one {x : K} (hx : (1 : WithTop ℤ) ≤ v x) (s : ℕ) :
    ((s : ℤ) : WithTop ℤ) ≤ v (x ^ s) := by
  rw [AddValuation.map_pow]
  have := nsmul_le_nsmul_right hx s
  simpa [nsmul_one] using this

/-- `j` distinct indices of `Fin m` have weight sum at least that of `0, …, j − 1` (monotone weight). -/
lemma sum_inj_ge {j m : ℕ} (w : ℕ → ℤ) (hw : Monotone w) (k : Fin j → Fin m)
    (hk : Function.Injective k) : ∑ i ∈ range j, w i ≤ ∑ i, w (k i : ℕ) := by
  classical
  have hinj : Function.Injective (fun i => (k i : ℕ)) := Fin.val_injective.comp hk
  have hcard : (Finset.univ.image fun i => (k i : ℕ)).card = j := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have h1 := sum_range_le_sum_of_monotone w hw (Finset.univ.image fun i => (k i : ℕ))
  rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy), hcard] at h1
  exact h1

/-- **Heine, minor form.**  Every `j × j` minor of the point-mass Hankel matrix is `0` or has valuation at
least `Σ_{i<j} (a_i + 2 i)`, and is `0` for `j > n`. -/
theorem minor_ge_point (n h : ℕ) (ω x : ℕ → K) (a : ℕ → ℤ) (ha : Monotone a)
    (hω : ∀ k, k < n → ((a k : ℤ) : WithTop ℤ) ≤ v (ω k))
    (hx : ∀ k, k < n → (1 : WithTop ℤ) ≤ v (x k)) (j : ℕ)
    (f g : Fin j → Fin h) :
    ((pointHankel n ω x h).submatrix f g).det = 0 ∨
      (j ≤ n ∧ ((∑ i ∈ range j, (a i + 2 * (i : ℤ)) : ℤ) : WithTop ℤ) ≤
        v ((pointHankel n ω x h).submatrix f g).det) := by
  classical
  by_cases hfi : Function.Injective f
  swap
  · left
    simp only [Function.Injective, not_forall] at hfi
    obtain ⟨i, i', hii, hne⟩ := hfi
    exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [hii])
  by_cases hgi : Function.Injective g
  swap
  · left
    simp only [Function.Injective, not_forall] at hgi
    obtain ⟨i, i', hii, hne⟩ := hgi
    exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hii])
  have e : (pointHankel n ω x h).submatrix f g
      = ((ptA n ω x h).submatrix f id) * ((ptB n x h).submatrix id g) := by
    rw [pointHankel_eq]; ext i k; simp [Matrix.mul_apply]
  rw [e, det_mul_expand]
  -- the terms with a non-injective `p` vanish
  have hzero : ∀ p : Fin j → Fin n, ¬ Function.Injective p →
      ((((ptA n ω x h).submatrix f id).submatrix id p).det = 0) := by
    intro p hp
    simp only [Function.Injective, not_forall] at hp
    obtain ⟨i, i', hii, hne⟩ := hp
    exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hii])
  by_cases hjn : n < j
  · left
    refine Finset.sum_eq_zero fun p _ => ?_
    have : ¬ Function.Injective p := fun hp => by
      have := Fintype.card_le_of_injective p hp
      simp only [Fintype.card_fin] at this
      omega
    rw [hzero p this, mul_zero]
  right
  refine ⟨by omega, AddValuation.map_le_sum v fun p _ => ?_⟩
  by_cases hp : Function.Injective p
  swap
  · rw [hzero p hp, mul_zero, AddValuation.map_zero]; exact le_top
  rw [AddValuation.map_mul]
  -- the bound on the column product
  have hB : ((∑ i, (g i : ℕ) : ℤ) : WithTop ℤ) ≤
      v (∏ i, ((ptB n x h).submatrix id g) (p i) i) := by
    have := v_prod_ge (Finset.univ : Finset (Fin j))
      (fun i => ((ptB n x h).submatrix id g) (p i) i) (fun i => ((g i : ℕ) : ℤ))
      (fun i _ => by simpa [ptB] using v_pow_ge_one (hx (p i) (p i).2) (g i : ℕ))
    simpa using this
  -- the bound on the determinant
  have hD : ((∑ i, a (p i : ℕ) + ∑ i, ((f i : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      v ((((ptA n ω x h).submatrix f id).submatrix id p).det) := by
    rw [Matrix.det_apply']
    refine AddValuation.map_le_sum v fun σ _ => ?_
    rw [AddValuation.map_mul]
    have hprod := v_prod_ge (Finset.univ : Finset (Fin j))
      (fun i => (((ptA n ω x h).submatrix f id).submatrix id p) (σ i) i)
      (fun i => a (p i : ℕ) + ((f (σ i) : ℕ) : ℤ))
      (fun i _ => by
        simp only [ptA, Matrix.submatrix_apply, Matrix.of_apply, id]
        rw [AddValuation.map_mul]
        push_cast
        exact add_le_add (hω _ (p i).2) (v_pow_ge_one (hx (p i) (p i).2) _))
    have hσ : ∑ i, ((f (σ i) : ℕ) : ℤ) = ∑ i, ((f i : ℕ) : ℤ) :=
      Equiv.sum_comp σ (fun i => ((f i : ℕ) : ℤ))
    have hs : ((∑ i, a (p i : ℕ) + ∑ i, ((f i : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
        ((∑ i : Fin j, (a (p i : ℕ) + ((f (σ i) : ℕ) : ℤ)) : ℤ) : WithTop ℤ) := by
      refine WithTop.coe_le_coe.mpr (le_of_eq ?_)
      rw [Finset.sum_add_distrib, hσ]
    exact le_trans hs (le_trans hprod (le_add_of_nonneg_left (v_sign_nonneg
      (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]))))
  have h1 := sum_inj_ge a ha p hp
  have hf2 := sum_inj_ge (fun i : ℕ => (i : ℤ)) (fun a b hab => Int.ofNat_le.mpr hab) f hfi
  have hg2 := sum_inj_ge (fun i : ℕ => (i : ℤ)) (fun a b hab => Int.ofNat_le.mpr hab) g hgi
  have hBsum : (∑ i ∈ range j, (a i + 2 * (i : ℤ)))
      = ∑ i ∈ range j, a i + 2 * ∑ i ∈ range j, (i : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hle : ((∑ i ∈ range j, (a i + 2 * (i : ℤ)) : ℤ) : WithTop ℤ) ≤
      (((∑ i, ((g i : ℕ) : ℤ)) + (∑ i, a (p i : ℕ) + ∑ i, ((f i : ℕ) : ℤ)) : ℤ) : WithTop ℤ) := by
    refine WithTop.coe_le_coe.mpr ?_
    rw [hBsum]
    linarith
  refine le_trans hle ?_
  push_cast at hB hD ⊢
  exact add_le_add hB hD

/-- **Heine's lemma (A9), rung form.**  The point-mass Hankel matrix with weights `v (ω_k) ≥ a_k`
(`a` monotone) at points of the class disc (`v (x_k) ≥ 1`) satisfies `MinorRel` with the rungs
`a_i + 2 i`, `i < n`: the frame-A list of a simple-pole class (sorted `v (ω_k)`, plus `2 i`). -/
theorem heine_minorRel (n h : ℕ) (ω x : ℕ → K) (a : ℕ → ℤ) (ha : Monotone a)
    (hω : ∀ k, k < n → ((a k : ℤ) : WithTop ℤ) ≤ v (ω k))
    (hx : ∀ k, k < n → (1 : WithTop ℤ) ≤ v (x k)) :
    MinorRel v (fun i : Fin n => a (i : ℕ) + 2 * ((i : ℕ) : ℤ)) (pointHankel n ω x h) := by
  intro j f g
  rcases minor_ge_point n h ω x a ha hω hx j f g with h0 | ⟨hj, hv⟩
  · exact Or.inl h0
  · refine Or.inr ⟨(Finset.univ : Finset (Fin j)).map (Fin.castLEEmb hj), by simp, by simp, ?_⟩
    refine le_trans (le_of_eq ?_) hv
    rw [Finset.sum_map]
    simp only [Fin.castLEEmb_apply, Fin.val_castLE]
    rw [Fin.sum_univ_eq_sum_range (fun i => a i + 2 * (i : ℤ)) j]


/-! ### Uncentred points: the binomial change of test basis -/

lemma v_natCast_nonneg (m : ℕ) : (0 : WithTop ℤ) ≤ v (m : K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (le_of_eq (AddValuation.map_one v).symm)) (AddValuation.map_add v _ _)

/-- The change of basis `X^r = Σ_i C(r,i) c^{r−i} (X − c)^i`: `U_{ri} = C(r,i) c^{r−i}`. -/
def ptU (c : K) (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  Matrix.of fun r i => (((r : ℕ).choose i : ℕ) : K) * c ^ ((r : ℕ) - i)

lemma ptU_nonneg {c : K} (hc : 0 ≤ v c) (h : ℕ) (r i : Fin h) : 0 ≤ v (ptU c h r i) := by
  simp only [ptU, Matrix.of_apply]
  rw [AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (v_natCast_nonneg _) (nsmul_nonneg hc _)

lemma binom_expand (y c : K) (r h : ℕ) (hr : r < h) :
    (y + c) ^ r = ∑ i : Fin h, y ^ (i : ℕ) * (((r.choose i : ℕ) : K) * c ^ (r - i)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => y ^ i * (((r.choose i : ℕ) : K) * c ^ (r - i))) h,
    add_pow]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : r + 1 ≤ h))]
  · exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _ hi
    have : r < i := by simpa using hi
    rw [Nat.choose_eq_zero_of_lt this]; simp

lemma pointHankel_eq2 (n : ℕ) (ω x : ℕ → K) (h : ℕ) :
    pointHankel n ω x h
      = (ptB n x h)ᵀ * Matrix.diagonal (fun k : Fin n => ω k) * ptB n x h := by
  ext r s
  show (∑ k : Fin n, ω k * x k ^ ((r : ℕ) + s)) = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diagonal_mul]
  simp only [ptB, Matrix.of_apply, Matrix.transpose_apply]
  ring

lemma ptB_shift (n : ℕ) (x : ℕ → K) (c : K) (h : ℕ) :
    ptB n x h = ptB n (fun k => x k - c) h * (ptU c h)ᵀ := by
  ext k r
  simp only [ptB, ptU, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have := binom_expand (x k - c) c r h r.2
  rw [sub_add_cancel] at this
  exact this

lemma pointHankel_shift (n : ℕ) (ω x : ℕ → K) (c : K) (h : ℕ) :
    pointHankel n ω x h
      = ptU c h * pointHankel n ω (fun k => x k - c) h * (ptU c h)ᵀ := by
  rw [pointHankel_eq2, pointHankel_eq2 n ω (fun k => x k - c), ptB_shift n x c h]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **Heine, uncentred points.**  Points `x_k` with `v (x_k − c) ≥ 1` for an integral centre `c`. -/
theorem heine_minorRel_shift (n h : ℕ) (ω x : ℕ → K) (c : K) (a : ℕ → ℤ) (ha : Monotone a)
    (hc : 0 ≤ v c) (hω : ∀ k, k < n → ((a k : ℤ) : WithTop ℤ) ≤ v (ω k))
    (hx : ∀ k, k < n → (1 : WithTop ℤ) ≤ v (x k - c)) :
    MinorRel v (fun i : Fin n => a (i : ℕ) + 2 * ((i : ℕ) : ℤ)) (pointHankel n ω x h) := by
  rw [pointHankel_shift n ω x c h]
  exact (heine_minorRel n h ω (fun k => x k - c) a ha hω hx).mul_integral
    (ptU_nonneg hc h) (fun r s => by simpa using ptU_nonneg hc h s r)

/-- **Heine, sorted weights.**  Any lower bounds `b_k ≤ v (ω_k)` give the list `(b ∘ sort b)_i + 2 i`. -/
theorem heine_minorRel_sorted (n h : ℕ) (ω x : ℕ → K) (c : K) (b : Fin n → ℤ) (hc : 0 ≤ v c)
    (hb : ∀ k : Fin n, ((b k : ℤ) : WithTop ℤ) ≤ v (ω k))
    (hx : ∀ k : Fin n, (1 : WithTop ℤ) ≤ v (x k - c)) :
    MinorRel v (fun i : Fin n => b (Tuple.sort b i) + 2 * ((i : ℕ) : ℤ)) (pointHankel n ω x h) := by
  rcases n with _ | m
  · have := heine_minorRel_shift 0 h ω x c (fun _ => 0) (fun _ _ _ => le_rfl) hc
      (fun k hk => absurd hk (by omega)) (fun k hk => absurd hk (by omega))
    have e : (fun i : Fin 0 => b (Tuple.sort b i) + 2 * ((i : ℕ) : ℤ))
        = (fun i : Fin 0 => (fun _ : ℕ => (0 : ℤ)) (i : ℕ) + 2 * ((i : ℕ) : ℤ)) :=
      funext fun i => i.elim0
    rw [e]; exact this
  · set σ := Tuple.sort b with hσ
    have hs : Monotone (b ∘ σ) := Tuple.monotone_sort b
    let cl : ℕ → Fin (m + 1) := fun i => ⟨min i m, by omega⟩
    let a : ℕ → ℤ := fun i => b (σ (cl i))
    have ha : Monotone a := fun i j hij => hs (by
      show cl i ≤ cl j
      exact Fin.mk_le_mk.mpr (min_le_min hij le_rfl))
    let ω' : ℕ → K := fun i => ω (σ (cl i) : ℕ)
    let x' : ℕ → K := fun i => x (σ (cl i) : ℕ)
    have hcl : ∀ k : Fin (m + 1), cl (k : ℕ) = k := fun k => Fin.ext (by
      show min (k : ℕ) m = k
      have := k.2; omega)
    have hH : pointHankel (m + 1) ω' x' h = pointHankel (m + 1) ω x h := by
      ext r s
      simp only [pointHankel, Matrix.of_apply]
      simp only [ω', x', hcl]
      exact Equiv.sum_comp σ (fun k : Fin (m + 1) => ω (k : ℕ) * x (k : ℕ) ^ ((r : ℕ) + s))
    have key := heine_minorRel_shift (m + 1) h ω' x' c a ha hc
      (fun k hk => by
        have := hb (σ ⟨k, hk⟩)
        have e : cl k = ⟨k, hk⟩ := hcl ⟨k, hk⟩
        simpa [a, ω', e] using this)
      (fun k hk => by
        have e : cl k = ⟨k, hk⟩ := hcl ⟨k, hk⟩
        simpa [x', e] using hx (σ ⟨k, hk⟩))
    rw [hH] at key
    have e : (fun i : Fin (m + 1) => a (i : ℕ) + 2 * ((i : ℕ) : ℤ))
        = (fun i : Fin (m + 1) => b (σ i) + 2 * ((i : ℕ) : ℤ)) :=
      funext fun i => by simp only [a, hcl]
    rw [e] at key
    exact key

/-- **The frame-A list of a simple-pole class** (spec §3.4): `ℓ` late poles with `v (ω_k) ≥ e` and then
early ones with `v (ω_k) ≥ e + J + 1`: the rungs `(e + 2 i)_{i<ℓ}` then `(e + J + 1 + 2 i)`. -/
theorem heine_frameA (ℓ ε h : ℕ) (e : ℤ) (J : ℕ) (ω x : ℕ → K) (c : K) (hc : 0 ≤ v c)
    (hlate : ∀ k, k < ℓ → ((e : ℤ) : WithTop ℤ) ≤ v (ω k))
    (hearly : ∀ k, ℓ ≤ k → k < ℓ + ε → ((e + J + 1 : ℤ) : WithTop ℤ) ≤ v (ω k))
    (hx : ∀ k, k < ℓ + ε → (1 : WithTop ℤ) ≤ v (x k - c)) :
    MinorRel v (fun i : Fin (ℓ + ε) => (if (i : ℕ) < ℓ then e else e + J + 1) + 2 * ((i : ℕ) : ℤ))
      (pointHankel (ℓ + ε) ω x h) := by
  refine heine_minorRel_shift (ℓ + ε) h ω x c (fun i => if i < ℓ then e else e + J + 1) ?_ hc ?_ hx
  · intro i j hij
    by_cases hi : i < ℓ <;> by_cases hj : j < ℓ <;> simp only [hi, hj, ite_true, ite_false] <;>
      first | exact le_rfl | omega
  · intro k hk
    by_cases hl : k < ℓ
    · simpa [hl] using hlate k hl
    · simpa [hl] using hearly k (by omega) hk

/-! ### Dominated lists -/

/-- A rung list dominated through an injection keeps the relation (the frame-A list dominates the
block list). -/
theorem MinorRel.of_inj {m n ι ι' : Type*} (φ : ι → ι') (hφ : Function.Injective φ) {c : ι → ℤ}
    {c' : ι' → ℤ} (hcc : ∀ i, c' (φ i) ≤ c i) {H : Matrix m n K} (h : MinorRel v c H) :
    MinorRel v c' H := by
  classical
  intro j f g
  rcases h j f g with h0 | ⟨S, hS, _, hv⟩
  · exact Or.inl h0
  · refine Or.inr ⟨S.map ⟨φ, hφ⟩, by simp [hS], fun _ _ => trivial, le_trans ?_ hv⟩
    rw [Finset.sum_map]
    exact WithTop.coe_le_coe.mpr (Finset.sum_le_sum fun i _ => hcc i)

end Heine

end

end CatalanCore.Uniform.Content.Generic.UR
