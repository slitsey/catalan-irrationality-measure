module

public import CatalanCore.Uniform.Content.Generic.UR.MinorRel
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Row L3, the valuation-ring lemma (spec A3, [F1] audit repair A4)

[F1] Props 3.2, 3.3: the class matrix is `P = B + C` with `C` integral and `rank B ≤ c` (`c` the cap).
Then at most `c` elementary divisors of `P` are negative, so `D_k(P) ≥ D_c(P)` for `k ≥ c`, where `D_k` is
the least valuation of a `k × k` minor.  Here this is proved in the **minor form** with no Smith normal
form: a `(k+1) × (k+1)` minor of `B + C` has dependent `B`-rows (`k + 1 > c`); scaling the dependency so
its largest coefficient is `1` (the one of least valuation) and replacing that row of the minor by the
combination leaves the determinant unchanged and makes the row integral.  Expanding along it, the minor
is an integral combination of `k × k` minors.

* `minor_ge_of_rank`: every `k × k` minor, `k ≥ c`, is `0` or has valuation `≥ d`, if every `c × c` minor is;
* `capped_minorRel`: from the first-order rungs `a` (monotone) of `H` and this, `MinorRel` of `H` with the
  capped rungs `a 0, …, a (c − 1), 0, 0, …` (the list `(r₀, …, r_{cap−1}, 0, 0, …)` of A4).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset

section

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- A nonzero vector is a scalar multiple of one with an entry `1` and all entries integral. -/
lemma exists_unit_combo {k : ℕ} (a : Fin (k + 1) → K) (ha : a ≠ 0) :
    ∃ (i0 : Fin (k + 1)) (c : Fin (k + 1) → K) (s : K),
      c i0 = 1 ∧ (∀ i, 0 ≤ v (c i)) ∧ s ≠ 0 ∧ ∀ i, a i = s * c i := by
  classical
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => v (a i))
    ⟨0, mem_univ _⟩
  have ha0 : a i0 ≠ 0 := by
    intro h0
    apply ha
    funext i
    have h1 := hmin i (mem_univ i)
    simp only [h0, AddValuation.map_zero] at h1
    exact (AddValuation.top_iff v).mp (top_le_iff.mp h1)
  refine ⟨i0, fun i => a i / a i0, a i0, by simp [ha0], ?_, ha0, ?_⟩
  · intro i
    have h1 := hmin i (mem_univ i)
    have hne : v (a i0) ≠ ⊤ := (AddValuation.ne_top_iff v).mpr ha0
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmul : v (a i) = v (a i / a i0) + v (a i0) := by
      rw [← AddValuation.map_mul]; congr 1; field_simp
    rw [← hz] at hmul h1
    generalize v (a i / a i0) = w at hmul ⊢
    rcases w with _ | w
    · exact le_top
    · rw [hmul] at h1
      have : (z : WithTop ℤ) ≤ (w : WithTop ℤ) + z := h1
      have h2 : (0 : ℤ) ≤ w := by
        have := WithTop.coe_le_coe.mp (by simpa using this : ((z : ℤ) : WithTop ℤ) ≤ ((w + z : ℤ) : WithTop ℤ))
        omega
      exact (WithTop.coe_le_coe.mpr h2 : ((0 : ℤ) : WithTop ℤ) ≤ (w : WithTop ℤ))
  · intro i
    field_simp

/-- **The step.**  If `M = B + C` with `C` integral and `det B = 0`, and all `k × k` minors of `M` are
`0` or `≥ d`, then `det M` is `0` or `≥ d`. -/
lemma det_ge_of_row_dep {k : ℕ} (M B C : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (hM : M = B + C)
    (hC : ∀ i j, 0 ≤ v (C i j)) (hB : B.det = 0) (d : ℤ)
    (hk : ∀ f g : Fin k → Fin (k + 1),
      (M.submatrix f g).det = 0 ∨ ((d : ℤ) : WithTop ℤ) ≤ v (M.submatrix f g).det) :
    M.det = 0 ∨ ((d : ℤ) : WithTop ℤ) ≤ v M.det := by
  classical
  obtain ⟨a, ha, haB⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr hB
  obtain ⟨i0, c, s, hc1, hc0, hs, hac⟩ := exists_unit_combo (v := v) a ha
  have hcB : c ᵥ* B = 0 := by
    have h1 : a = s • c := funext fun i => by simp [hac i]
    rw [h1, Matrix.smul_vecMul] at haB
    exact (smul_eq_zero.mp haB).resolve_left hs
  set r : Fin (k + 1) → K := ∑ l, c l • M l with hr
  set M' := M.updateRow i0 r with hM'
  have hdet : M'.det = M.det := by
    rw [hM', Matrix.det_updateRow_sum]; simp [hc1]
  have hrj : ∀ j, r j = ∑ l, c l * C l j := by
    intro j
    have h0 : (c ᵥ* B) j = 0 := by rw [hcB]; rfl
    simp only [hr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib]
    simp only [Matrix.vecMul, dotProduct] at h0
    rw [h0, zero_add]
  have hrv : ∀ j, 0 ≤ v (M' i0 j) := by
    intro j
    simp only [hM', Matrix.updateRow_self, hrj]
    refine AddValuation.map_le_sum v fun l _ => ?_
    rw [AddValuation.map_mul]
    exact add_nonneg (hc0 l) (hC l j)
  have hsub : ∀ j : Fin (k + 1), M'.submatrix i0.succAbove j.succAbove
      = M.submatrix i0.succAbove j.succAbove := by
    intro j; ext x y
    simp [hM']
  by_cases hz : M.det = 0
  · exact Or.inl hz
  refine Or.inr ?_
  rw [← hdet, Matrix.det_succ_row M' i0]
  refine AddValuation.map_le_sum v fun j _ => ?_
  rw [hsub j]
  rcases hk i0.succAbove j.succAbove with h0 | h1
  · rw [h0]; simp [AddValuation.map_zero]
  · rw [AddValuation.map_mul, AddValuation.map_mul]
    have hsg : (0 : WithTop ℤ) ≤ v ((-1 : K) ^ ((i0 : ℕ) + j)) :=
      v_sign_nonneg (neg_one_pow_eq_or K _)
    calc ((d : ℤ) : WithTop ℤ) = 0 + 0 + (d : WithTop ℤ) := by simp
      _ ≤ _ := add_le_add (add_le_add hsg (hrv j)) h1

end

section Rank

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- **Minors above the cap** (the DVR lemma of A4 in the minor form).  `P = B + C`, `C` integral, every
minor of `B` of size `> c` zero; if all `c × c` minors of `P` are `0` or `≥ d` then so are all `k × k`
minors, `k ≥ c`. -/
theorem minor_ge_of_rank {m n : Type*} (P B C : Matrix m n K) (hP : P = B + C)
    (hC : ∀ i j, 0 ≤ v (C i j)) (c : ℕ)
    (hB : ∀ (j : ℕ), c < j → ∀ (f : Fin j → m) (g : Fin j → n), (B.submatrix f g).det = 0)
    (d : ℤ)
    (hd : ∀ (f : Fin c → m) (g : Fin c → n),
      (P.submatrix f g).det = 0 ∨ ((d : ℤ) : WithTop ℤ) ≤ v (P.submatrix f g).det) :
    ∀ (k : ℕ), c ≤ k → ∀ (f : Fin k → m) (g : Fin k → n),
      (P.submatrix f g).det = 0 ∨ ((d : ℤ) : WithTop ℤ) ≤ v (P.submatrix f g).det := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hd
  | succ k hck ih =>
    intro f g
    refine det_ge_of_row_dep (P.submatrix f g) (B.submatrix f g) (C.submatrix f g) ?_
      (fun i j => hC _ _) (hB (k + 1) (by omega) f g) d ?_
    · ext i j; simp [hP]
    · intro f' g'
      have := ih (f ∘ f') (g ∘ g')
      simpa [Matrix.submatrix_submatrix] using this

end Rank

section Capped

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- Elements of `Fin N` below `j`: `j` of them, and a sum over them is the sum over `range j`. -/
lemma sum_filter_lt {N j : ℕ} (hj : j ≤ N) (F : ℕ → ℤ) :
    ∑ i ∈ (Finset.univ.filter fun i : Fin N => (i : ℕ) < j), F i = ∑ i ∈ Finset.range j, F i := by
  classical
  rw [← Finset.sum_image (f := F) (g := fun i : Fin N => (i : ℕ)) (fun x _ y _ h => Fin.ext h)]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩

lemma card_filter_lt {N j : ℕ} (hj : j ≤ N) :
    (Finset.univ.filter fun i : Fin N => (i : ℕ) < j).card = j := by
  classical
  have := sum_filter_lt hj (fun _ => 1)
  simpa using this

/-- The capped rung function: `a i` for `i < c`, then `0`. -/
def cappedRung (a : ℕ → ℤ) (c : ℕ) (i : ℕ) : ℤ := if i < c then a i else 0

lemma sum_range_cappedRung (a : ℕ → ℤ) (c j : ℕ) :
    ∑ i ∈ Finset.range j, cappedRung a c i = ∑ i ∈ Finset.range (min j c), a i := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : j < c
    · have e1 : min (j + 1) c = j + 1 := by omega
      have e2 : min j c = j := by omega
      rw [Finset.sum_range_succ, ih, e1, e2, Finset.sum_range_succ]
      simp [cappedRung, h]
    · have e1 : min (j + 1) c = min j c := by omega
      rw [Finset.sum_range_succ, ih, e1]
      simp [cappedRung, h]

/-- **The capped relation.**  `H = B + C`, `C` integral, `rank B ≤ c ≤ h` (minors of `B` of size `> c`
vanish) and `H` satisfies the first-order relation with monotone rungs `a i`, `i < h`.  Then `H` satisfies
the relation with the rungs `a 0, …, a (c − 1), 0, …, 0` on any index `Fin N`, provided the minors of size `> N` vanish. -/
theorem capped_minorRel {h N c : ℕ} (a : ℕ → ℤ) (ha : Monotone a) (_hcN : c ≤ h)
    (H B C : Matrix (Fin h) (Fin h) K) (hH : H = B + C) (hC : ∀ i j, 0 ≤ v (C i j))
    (hB : ∀ (j : ℕ), c < j → ∀ (f g : Fin j → Fin h), (B.submatrix f g).det = 0)
    (hz : ∀ j, N < j → ∀ f g : Fin j → Fin h, (H.submatrix f g).det = 0)
    (hL1 : MinorRel v (fun i : Fin h => a i) H) :
    MinorRel v (fun i : Fin N => cappedRung a c i) H := by
  classical
  -- first-order lower bound by the first `j` rungs
  have hfirst : ∀ (j : ℕ) (f g : Fin j → Fin h), (H.submatrix f g).det = 0 ∨
      ((∑ i ∈ Finset.range j, a i : ℤ) : WithTop ℤ) ≤ v (H.submatrix f g).det := by
    intro j f g
    rcases hL1 j f g with h0 | ⟨S, hS, -, hv⟩
    · exact Or.inl h0
    · refine Or.inr (le_trans ?_ hv)
      have := sum_range_le_sum_of_monotone a ha (S.map Fin.valEmbedding)
      rw [Finset.card_map, hS, Finset.sum_map] at this
      exact_mod_cast this
  intro j f g
  by_cases hjh : h < j
  · left
    obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hjh)
    exact Matrix.det_zero_of_row_eq hxy (by ext z; simp [hf])
  push Not at hjh
  by_cases hjN : j ≤ N
  swap
  · exact Or.inl (hz j (by omega) f g)
  by_cases hz0 : (H.submatrix f g).det = 0
  · exact Or.inl hz0
  refine Or.inr ⟨Finset.univ.filter fun i : Fin N => (i : ℕ) < j, card_filter_lt hjN,
    fun _ _ => trivial, ?_⟩
  have hsum : ∑ i ∈ (Finset.univ.filter fun i : Fin N => (i : ℕ) < j), cappedRung a c i
      = ∑ i ∈ Finset.range (min j c), a i := by
    rw [sum_filter_lt hjN, sum_range_cappedRung]
  rw [hsum]
  rcases le_total j c with hjc | hcj
  · rw [min_eq_left hjc]
    exact (hfirst j f g).resolve_left hz0
  · rw [min_eq_right hcj]
    have := minor_ge_of_rank H B C hH hC c hB (∑ i ∈ Finset.range c, a i) (fun f g => hfirst c f g)
      j hcj f g
    exact this.resolve_left hz0

end Capped

end CatalanCore.Uniform.Content.Generic.UR
