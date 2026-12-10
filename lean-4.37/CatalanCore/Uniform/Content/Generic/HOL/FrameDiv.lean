module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameVal

@[expose] public section

/-!
# The content identity `v(det Φ) = Σ_j n_j − (κ + 1) n` (ledger entry C07; [F2] (1.1), [BCF] §0)

`n_j := #{i : e_i(A) ≥ j}` with `e_i(A)` the elementary-divisor exponents of the integral matrix `A = p^{κ+1} Φ`.
The exponents are defined by the **determinantal divisors** (the classical definition of the invariant factors,
no Smith form needed): `d_k(A) = min v(k × k minor)` and `e_k(A) = d_{k+1}(A) − d_k(A)`.

* `minorVal v A k = d_k`;
* `elemExp v A k = e_k` (for `k < n`);
* `cntGe v A j = n_j`;
* `v_det_eq_sum_cnt`: for an integral `A` with `det A ≠ 0`, `v(det A) = Σ_{j=1}^{B} n_j` for every `B ≥ max e_k`;
* `CauchyFrame.v_det_lowner_eq`: `v(det Φ) + (κ+1) n = Σ_{j=1}^{B} n_j(A)` for the frame (`A = normA`).
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

open Classical in
/-- `d_k`: the minimum valuation of the `k × k` minors (rows and columns increasing). -/
def minorVal {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (k : ℕ) : WithTop ℤ :=
  (((Finset.univ : Finset (Fin k → Fin n)) ×ˢ (Finset.univ : Finset (Fin k → Fin n))).filter
      (fun fg => StrictMono fg.1 ∧ StrictMono fg.2)).inf fun fg => v (A.submatrix fg.1 fg.2).det

/-- `e_k = d_{k+1} − d_k` (a natural number for an integral matrix of nonzero determinant). -/
def elemExp {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (k : ℕ) : ℕ :=
  (((minorVal v A (k + 1)).untopD 0) - ((minorVal v A k).untopD 0)).toNat

/-- `n_j = #{k < n : e_k ≥ j}`. -/
def cntGe {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (j : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => j ≤ elemExp v A k).card

section Div

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {n : ℕ} {A : Matrix (Fin n) (Fin n) K}

theorem minorVal_le_det {k : ℕ} {f g : Fin k → Fin n} (hf : StrictMono f) (hg : StrictMono g) :
    minorVal v A k ≤ v (A.submatrix f g).det := by
  classical
  unfold minorVal
  have hmem : ((f, g) : (Fin k → Fin n) × (Fin k → Fin n)) ∈
      (((Finset.univ : Finset (Fin k → Fin n)) ×ˢ (Finset.univ : Finset (Fin k → Fin n))).filter
        (fun fg => StrictMono fg.1 ∧ StrictMono fg.2)) := by
    simp [hf, hg]
  exact Finset.inf_le hmem

theorem le_minorVal {k : ℕ} {a : WithTop ℤ}
    (h : ∀ f g : Fin k → Fin n, StrictMono f → StrictMono g → a ≤ v (A.submatrix f g).det) :
    a ≤ minorVal v A k := by
  classical
  unfold minorVal
  refine Finset.le_inf fun fg hfg => ?_
  obtain ⟨-, hf, hg⟩ := Finset.mem_filter.mp hfg
  exact h _ _ hf hg

theorem minorVal_zero : minorVal v A 0 = 0 := by
  apply le_antisymm
  · have := minorVal_le_det (v := v) (A := A) (k := 0) (f := Fin.elim0) (g := Fin.elim0)
      (fun a => a.elim0) (fun a => a.elim0)
    simpa using this
  · exact le_minorVal fun f g _ _ => by simp

theorem minorVal_n : minorVal v A n = v A.det := by
  apply le_antisymm
  · have := minorVal_le_det (v := v) (A := A) (k := n) (f := id) (g := id) strictMono_id strictMono_id
    simpa using this
  · exact le_minorVal fun f g hf hg => by
      rw [hf.eq_id, hg.eq_id]
      simp

/-- Integral matrices: `d_k ≤ d_{k+1}` (Laplace expansion along the first row). -/
theorem minorVal_le_succ (hA : ∀ i j, 0 ≤ v (A i j)) (k : ℕ) : minorVal v A k ≤ minorVal v A (k + 1) := by
  refine le_minorVal fun f g hf hg => ?_
  rw [Matrix.det_succ_row _ 0]
  refine AddValuation.map_le_sum _ fun j _ => ?_
  have hsub : ((A.submatrix f g).submatrix (Fin.succAbove 0) (Fin.succAbove j)) =
      A.submatrix (f ∘ Fin.succ) (g ∘ j.succAbove) := by
    ext a b
    simp [Fin.succAbove_zero]
  rw [hsub, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_neg,
    AddValuation.map_one]
  have h1 : minorVal v A k ≤ v (A.submatrix (f ∘ Fin.succ) (g ∘ j.succAbove)).det :=
    minorVal_le_det (hf.comp (Fin.strictMono_succ)) (hg.comp (Fin.strictMono_succAbove j))
  have h2 : 0 ≤ v (A (f 0) (g j)) := hA _ _
  simp only [smul_zero, zero_add]
  calc minorVal v A k = 0 + minorVal v A k := by simp
    _ ≤ _ := add_le_add h2 h1

/-- A nonzero `(k+1)`-minor gives a nonzero `k`-minor. -/
theorem minorVal_lt_top_of_succ (k : ℕ) (h : minorVal v A (k + 1) < ⊤) : minorVal v A k < ⊤ := by
  classical
  have h' := h
  unfold minorVal at h'
  obtain ⟨fg, hfg, hlt⟩ := Finset.inf_lt_iff.mp h'
  obtain ⟨-, hf, hg⟩ := Finset.mem_filter.mp hfg
  have hne : (A.submatrix fg.1 fg.2).det ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hlt
    exact lt_irrefl _ hlt
  rw [Matrix.det_succ_row _ 0] at hne
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hsub : ((A.submatrix fg.1 fg.2).submatrix (Fin.succAbove 0) (Fin.succAbove j)) =
      A.submatrix (fg.1 ∘ Fin.succ) (fg.2 ∘ j.succAbove) := by
    ext a b
    simp [Fin.succAbove_zero]
  rw [hsub] at hj
  have hm : (A.submatrix (fg.1 ∘ Fin.succ) (fg.2 ∘ j.succAbove)).det ≠ 0 :=
    right_ne_zero_of_mul hj
  have h1 := minorVal_le_det (v := v) (A := A) (hf.comp (Fin.strictMono_succ))
    (hg.comp (Fin.strictMono_succAbove j))
  refine lt_of_le_of_lt h1 ?_
  rw [lt_top_iff_ne_top]
  intro htop
  exact hm ((AddValuation.top_iff v).mp htop)

/-- For a nonzero determinant every `d_k`, `k ≤ n`, is finite. -/
theorem minorVal_lt_top (hdet : A.det ≠ 0) : ∀ m ≤ n, minorVal v A (n - m) < ⊤ := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [Nat.sub_zero, minorVal_n, lt_top_iff_ne_top]
    intro h
    exact hdet ((AddValuation.top_iff v).mp h)
  | succ m ih =>
    intro hm
    apply minorVal_lt_top_of_succ
    have : n - (m + 1) + 1 = n - m := by omega
    rw [this]
    exact ih (by omega)

theorem minorVal_coe (hdet : A.det ≠ 0) {k : ℕ} (hk : k ≤ n) :
    ((((minorVal v A k).untopD 0 : ℤ)) : WithTop ℤ) = minorVal v A k := by
  have h : minorVal v A k < ⊤ := by
    have := minorVal_lt_top (v := v) (A := A) hdet (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at this
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
  rw [← hm]
  simp

theorem dInt_mono (hA : ∀ i j, 0 ≤ v (A i j)) (hdet : A.det ≠ 0) {k : ℕ} (hk : k + 1 ≤ n) :
    (minorVal v A k).untopD 0 ≤ (minorVal v A (k + 1)).untopD 0 := by
  have h := minorVal_le_succ hA k
  rw [← minorVal_coe hdet (by omega : k ≤ n), ← minorVal_coe hdet hk] at h
  exact_mod_cast h

theorem elemExp_cast (hA : ∀ i j, 0 ≤ v (A i j)) (hdet : A.det ≠ 0) {k : ℕ} (hk : k < n) :
    ((elemExp v A k : ℕ) : ℤ) = (minorVal v A (k + 1)).untopD 0 - (minorVal v A k).untopD 0 := by
  unfold elemExp
  rw [Int.toNat_of_nonneg]
  have := dInt_mono hA hdet (k := k) (by omega)
  omega

/-- `Σ_k e_k = v(det A)`. -/
theorem v_det_eq_sum_elemExp (hA : ∀ i j, 0 ≤ v (A i j)) (hdet : A.det ≠ 0) :
    v A.det = (((∑ k ∈ Finset.range n, elemExp v A k : ℕ) : ℤ) : WithTop ℤ) := by
  have h1 : ((∑ k ∈ Finset.range n, elemExp v A k : ℕ) : ℤ) = (minorVal v A n).untopD 0 := by
    push_cast
    rw [Finset.sum_congr rfl (fun k hk => elemExp_cast hA hdet (Finset.mem_range.mp hk))]
    rw [Finset.sum_range_sub (fun k => (minorVal v A k).untopD 0) n, minorVal_zero]
    simp
  rw [h1, minorVal_coe hdet le_rfl, minorVal_n]

theorem sum_cntGe (B : ℕ) (hB : ∀ k < n, elemExp v A k ≤ B) :
    ∑ j ∈ Finset.Icc 1 B, cntGe v A j = ∑ k ∈ Finset.range n, elemExp v A k := by
  unfold cntGe
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := hB k (Finset.mem_range.mp hk)
  rw [← Finset.card_filter]
  have : (Finset.Icc 1 B).filter (fun j => j ≤ elemExp v A k) = Finset.Icc 1 (elemExp v A k) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [this]
  simp

/-- **The content identity** ([F2] (1.1) for any integral matrix of nonzero determinant):
`v(det A) = Σ_{j=1}^{B} n_j` for every `B ≥ max_k e_k`, with `n_j = #{k : e_k ≥ j}`. -/
theorem v_det_eq_sum_cnt (hA : ∀ i j, 0 ≤ v (A i j)) (hdet : A.det ≠ 0) (B : ℕ)
    (hB : ∀ k < n, elemExp v A k ≤ B) :
    v A.det = (((∑ j ∈ Finset.Icc 1 B, cntGe v A j : ℕ) : ℤ) : WithTop ℤ) := by
  rw [sum_cntGe B hB, v_det_eq_sum_elemExp hA hdet]

end Div

namespace CauchyFrame

variable {K : Type*} [Field K]

/-- **[F2] (1.1), [BCF] §0: `v_p(det Φ) = Σ_j n_j − (κ + 1) n`.**  With `A = normA p κ F` integral (hypotheses
(C1), (C2)) and `det Φ ≠ 0`: `v(det Φ) + (κ+1) n = Σ_{j=1}^{B} n_j(A)` for every `B ≥ max e_k(A)`, where
`n_j(A) = #{k : e_k(A) ≥ j}` counts the elementary-divisor exponents of `A` (`FrameDiv.elemExp`). -/
theorem v_det_lowner_eq {v : AddValuation K (WithTop ℤ)} {p : K} {κ : ℕ} (hp : v p = 1) {q : ℕ}
    (hq : q.Prime) (hpv : PAdicVal v q) {F : CauchyFrame K} (hr : F.BulkRange q)
    (hκ : F.PolarDepth v p κ) (hdet : F.lowner.det ≠ 0) (B : ℕ)
    (hB : ∀ k < F.n, elemExp v (F.normA p κ) k ≤ B) :
    v F.lowner.det + (((κ + 1) * F.n : ℕ) : WithTop ℤ) =
      (((∑ j ∈ Finset.Icc 1 B, cntGe v (F.normA p κ) j : ℕ) : ℤ) : WithTop ℤ) := by
  have hd : (F.normA p κ).det ≠ 0 := by
    rw [det_normA]
    refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_)) hdet
    rintro rfl
    simp at hp
  rw [← v_det_eq_sum_cnt (normA_integral hp hq hpv hr hκ) hd B hB, v_det_normA hp, add_comm]

end CauchyFrame

end

end CatalanCore.Uniform.Content.Generic.HOL
