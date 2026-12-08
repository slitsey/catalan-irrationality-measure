module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The determinantal rung relation (UR step 2)

Rows L1 and L3 rest on [F1] Theorem 3.1 and A4, which prove only partial-sum bounds: the `k`-th
elementary divisor sum is at least the sum of the `k` smallest rungs.  The relation the papers prove is
therefore the **determinantal form**, not an exact factorisation `H = P · diag(ϖ^a) · Q`:

`MinorRel v a H`: for every `j` and every choice of `j` rows `f` and `j` columns `g` of `H`, the minor
`det (H.submatrix f g)` is `0`, or has valuation at least the sum `Σ_{i ∈ S} a i` of some `j` rungs
`S` (a `j`-subset of the rung index).  A `j`-subset of minimal sum is the sum of the `j` smallest
rungs; the existential form needs no sorting.  Minors with repeated rows or columns vanish, so the
quantification over all `f g : Fin j → n` is the quantification over all `j × j` minors.

`MinorRelOn p a H` additionally records that the witnessing rungs lie in the support `p` of the rung
index (used to pool several classes whose rungs live on disjoint supports of one index type).

This module proves, for a field `K` with an additive valuation `v : K → ℤ ∪ {∞}`:

* `MinorRelOn.add`: the relation is closed under sums of matrices whose supports are disjoint
  (Laplace expansion of `det (A + B)` into products of complementary minors; the pooling of the class
  forms of UR step 2), and `MinorRel.finsum` for a finite family (sigma index);
* `MinorRelOn.mul_right`, `mul_left`: stability under multiplication by integral matrices (the easy
  half of Cauchy–Binet: every term is an integral multiple of a minor with repeated indices);
* `MinorRel.of_entries`: an entrywise bound `v (H r c) ≥ e + r + c` gives the rungs `e + 2i`
  (row L1's arithmetic in the basis `(t − β)^i`);
* `MinorRel.det_ge`: the ladder for one matrix.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset

section Wit

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- `Wit v p c k x`: `x` is `0`, or has valuation at least the sum of `k` rungs of `c` taken from
the support `p`. -/
def Wit {ι : Type*} (p : ι → Prop) (c : ι → ℤ) (k : ℕ) (x : K) : Prop :=
  x = 0 ∨ ∃ S : Finset ι, S.card = k ∧ (∀ i ∈ S, p i) ∧ ((∑ i ∈ S, c i : ℤ) : WithTop ℤ) ≤ v x

variable {v}

lemma Wit.weaken {ι : Type*} {p q : ι → Prop} {c : ι → ℤ} {k : ℕ} {x : K} (hpq : ∀ i, p i → q i)
    (h : Wit v p c k x) : Wit v q c k x := by
  rcases h with h | ⟨S, hS, hp, hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨S, hS, fun i hi => hpq i (hp i hi), hv⟩

/-- A product of witnessed elements with disjoint supports. -/
lemma Wit.mul {ι : Type*} {p q : ι → Prop} {c : ι → ℤ} {j j' : ℕ} {x y : K}
    (hpq : ∀ i, p i → ¬ q i) (hx : Wit v p c j x) (hy : Wit v q c j' y) :
    Wit v (fun i => p i ∨ q i) c (j + j') (x * y) := by
  classical
  rcases hx with hx | ⟨S, hS, hSp, hvx⟩
  · exact Or.inl (by simp [hx])
  rcases hy with hy | ⟨T, hT, hTq, hvy⟩
  · exact Or.inl (by simp [hy])
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact hpq i (hSp i hi) (hTq i hi')
  refine Or.inr ⟨S ∪ T, by rw [Finset.card_union_of_disjoint hdisj, hS, hT], ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact Or.inl (hSp i h)
    · exact Or.inr (hTq i h)
  · rw [Finset.sum_union hdisj, AddValuation.map_mul]
    push_cast
    exact add_le_add hvx hvy

/-- Multiplication by an element of nonnegative valuation keeps the witness. -/
lemma Wit.mul_nonneg {ι : Type*} {p : ι → Prop} {c : ι → ℤ} {k : ℕ} {u x : K} (hu : 0 ≤ v u)
    (hx : Wit v p c k x) : Wit v p c k (u * x) := by
  rcases hx with hx | ⟨S, hS, hSp, hvx⟩
  · exact Or.inl (by simp [hx])
  refine Or.inr ⟨S, hS, hSp, ?_⟩
  rw [AddValuation.map_mul]
  exact le_trans hvx (le_add_of_nonneg_left hu)

lemma Wit.mul_nonneg' {ι : Type*} {p : ι → Prop} {c : ι → ℤ} {k : ℕ} {u x : K} (hu : 0 ≤ v u)
    (hx : Wit v p c k x) : Wit v p c k (x * u) := by
  rw [mul_comm]; exact hx.mul_nonneg hu

/-- A finite sum of witnessed elements is witnessed (the minimum of the witnesses). -/
lemma Wit.sum {ι T : Type*} {p : ι → Prop} {c : ι → ℤ} {k : ℕ} (s : Finset T) (x : T → K)
    (h : ∀ t ∈ s, Wit v p c k (x t)) : Wit v p c k (∑ t ∈ s, x t) := by
  classical
  by_cases hall : ∀ t ∈ s, x t = 0
  · exact Or.inl (Finset.sum_eq_zero hall)
  push Not at hall
  set s' := s.filter (fun t => x t ≠ 0) with hs'
  have hne : s'.Nonempty := by
    obtain ⟨t, ht, h0⟩ := hall
    exact ⟨t, by simp [hs', ht, h0]⟩
  have hw : ∀ t ∈ s', ∃ S : Finset ι, S.card = k ∧ (∀ i ∈ S, p i) ∧
      ((∑ i ∈ S, c i : ℤ) : WithTop ℤ) ≤ v (x t) := by
    intro t ht
    rw [hs', Finset.mem_filter] at ht
    rcases h t ht.1 with h0 | h1
    · exact absurd h0 ht.2
    · exact h1
  choose! S hS using hw
  obtain ⟨t0, ht0, hmin⟩ := Finset.exists_min_image s' (fun t => ∑ i ∈ S t, c i) hne
  refine Or.inr ⟨S t0, (hS t0 ht0).1, (hS t0 ht0).2.1, AddValuation.map_le_sum v ?_⟩
  intro t ht
  by_cases h0 : x t = 0
  · rw [h0, AddValuation.map_zero]; exact le_top
  · have ht' : t ∈ s' := by simp [hs', ht, h0]
    exact le_trans (WithTop.coe_le_coe.mpr (hmin t ht')) (hS t ht').2.2

/-- The empty minor: the witness of size `0` is the empty set. -/
lemma Wit.one {ι : Type*} (p : ι → Prop) (c : ι → ℤ) : Wit v p c 0 (1 : K) :=
  Or.inr ⟨∅, by simp, by simp, by simp [AddValuation.map_one]⟩

end Wit

/-! ### The relation -/

section Rel

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- **The determinantal rung relation**, with the rungs witnessing inside the support `p`.  Every
`j × j` minor of `H` is `0` or has valuation at least the sum of some `j` rungs of `a` (in `p`). -/
def MinorRelOn {m n ι : Type*} (p : ι → Prop) (a : ι → ℤ) (H : Matrix m n K) : Prop :=
  ∀ (j : ℕ) (f : Fin j → m) (g : Fin j → n), Wit v p a j (H.submatrix f g).det

/-- The determinantal rung relation (all rungs available). -/
def MinorRel {m n ι : Type*} (a : ι → ℤ) (H : Matrix m n K) : Prop :=
  MinorRelOn v (fun _ => True) a H

variable {v}

lemma MinorRelOn.submatrix {m n m' n' ι : Type*} {p : ι → Prop} {a : ι → ℤ} {H : Matrix m n K}
    (h : MinorRelOn v p a H) (f : m' → m) (g : n' → n) : MinorRelOn v p a (H.submatrix f g) := by
  intro j f' g'
  rw [Matrix.submatrix_submatrix]
  exact h j _ _

lemma MinorRelOn.weaken {m n ι : Type*} {p q : ι → Prop} {a : ι → ℤ} {H : Matrix m n K}
    (hpq : ∀ i, p i → q i) (h : MinorRelOn v p a H) : MinorRelOn v q a H :=
  fun j f g => (h j f g).weaken hpq

lemma MinorRelOn.transpose {m n ι : Type*} {p : ι → Prop} {a : ι → ℤ} {H : Matrix m n K}
    (h : MinorRelOn v p a H) : MinorRelOn v p a Hᵀ := by
  intro j f g
  have := h j g f
  rwa [show (Hᵀ.submatrix f g) = (H.submatrix g f)ᵀ by ext; simp, Matrix.det_transpose]

end Rel

/-! ### Laplace expansion of `det (A + B)` -/

section Laplace

variable {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]

/-- The matrix whose rows in `R` and columns in `S` come from `A`, whose rows outside `R` and
columns outside `S` come from `B`, and whose other entries are `0`. -/
def lapN (A B : Matrix m m K) (R S : Finset m) : Matrix m m K :=
  Matrix.of fun r c => if r ∈ R then (if c ∈ S then A r c else 0) else (if c ∈ S then 0 else B r c)

/-- Multilinearity in the rows, then in the columns: `det (A + B) = Σ_{R,S} det N_{R,S}`. -/
theorem det_add_expand (A B : Matrix m m K) :
    (A + B).det = ∑ R : Finset m, ∑ S : Finset m, (lapN A B R S).det := by
  have h1 : (A + B).det = ∑ R : Finset m, (Matrix.of fun r => if r ∈ R then A r else B r).det := by
    have := (Matrix.detRowAlternating (R := K) (n := m)).map_add_univ (A : m → m → K) (B : m → m → K)
    exact this
  rw [h1]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [← Matrix.det_transpose]
  have h2 : (Matrix.of fun r => if r ∈ R then A r else B r)ᵀ =
      ((Matrix.of fun c r => if r ∈ R then A r c else 0 : Matrix m m K) +
        (Matrix.of fun c r => if r ∈ R then 0 else B r c : Matrix m m K)) := by
    ext c r
    by_cases hr : r ∈ R <;> simp [hr]
  rw [h2]
  have := (Matrix.detRowAlternating (R := K) (n := m)).map_add_univ
    ((Matrix.of fun c r => if r ∈ R then A r c else 0 : Matrix m m K) : m → m → K)
    ((Matrix.of fun c r => if r ∈ R then 0 else B r c : Matrix m m K) : m → m → K)
  refine this.trans (Finset.sum_congr rfl fun S _ => ?_)
  have hM : (S.piecewise ((Matrix.of fun c r => if r ∈ R then A r c else 0 : Matrix m m K) : m → m → K)
      ((Matrix.of fun c r => if r ∈ R then 0 else B r c : Matrix m m K) : m → m → K)) =
      ((lapN A B R S)ᵀ : Matrix m m K) := by
    ext c r
    by_cases hc : c ∈ S <;> by_cases hr : r ∈ R <;> simp [lapN, hc, hr, Finset.piecewise]
  rw [hM]
  exact Matrix.det_transpose _

/-- If `|R| ≠ |S|` the matrix `N_{R,S}` is singular (no permutation avoids a zero entry). -/
theorem det_lapN_eq_zero (A B : Matrix m m K) (R S : Finset m) (h : R.card ≠ S.card) :
    (lapN A B R S).det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hz : ∃ c, lapN A B R S (σ c) c = 0 := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · -- |R| < |S|: some column of S is sent outside R
      by_contra hcon
      push Not at hcon
      have hmap : ∀ c ∈ S, σ c ∈ R := by
        intro c hc
        by_contra hr
        exact hcon c (by simp [lapN, hr, hc])
      have := Finset.card_le_card_of_injOn (fun c => σ c) (s := S) (t := R) hmap
        (σ.injective.injOn)
      omega
    · -- |R| > |S|: some column outside S is sent into R
      by_contra hcon
      push Not at hcon
      have hmap : ∀ r ∈ R, σ.symm r ∈ S := by
        intro r hr
        by_contra hc
        exact hcon (σ.symm r) (by simp [lapN, hr, hc])
      have := Finset.card_le_card_of_injOn (fun r => σ.symm r) (s := R) (t := S) hmap
        (σ.symm.injective.injOn)
      omega
  obtain ⟨c, hc⟩ := hz
  rw [Finset.prod_eq_zero (f := fun i => lapN A B R S (σ i) i) (Finset.mem_univ c) hc, mul_zero]

/-- If `|R| = |S|`, `det N_{R,S}` is `±` the product of the complementary minors. -/
theorem det_lapN_eq (A B : Matrix m m K) (R S : Finset m) (h : R.card = S.card) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
      ∃ (f g : Fin R.card → m) (f' g' : Fin (Fintype.card {x // x ∉ R}) → m),
        (lapN A B R S).det = ε * (A.submatrix f g).det * (B.submatrix f' g').det := by
  classical
  set N := lapN A B R S with hN
  let φ : {x // x ∈ R} ⊕ {x // x ∉ R} ≃ m := Equiv.sumCompl (· ∈ R)
  let ψ : {x // x ∈ S} ⊕ {x // x ∉ S} ≃ m := Equiv.sumCompl (· ∈ S)
  have c1 : Fintype.card {x // x ∈ R} = Fintype.card {x // x ∈ S} := by simp [h]
  have c2 : Fintype.card {x // x ∉ R} = Fintype.card {x // x ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [h]
  let e1 : {x // x ∈ R} ≃ {x // x ∈ S} := Fintype.equivOfCardEq c1
  let e2 : {x // x ∉ R} ≃ {x // x ∉ S} := Fintype.equivOfCardEq c2
  let χ : {x // x ∈ R} ⊕ {x // x ∉ R} ≃ m := (Equiv.sumCongr e1 e2).trans ψ
  have hblock : N.submatrix φ χ =
      Matrix.fromBlocks (N.submatrix (fun a : {x // x ∈ R} => (a : m)) (fun a => (e1 a : m))) 0 0
        (N.submatrix (fun a : {x // x ∉ R} => (a : m)) (fun a => (e2 a : m))) := by
    ext (a | a) (b | b)
    · simp [φ, χ, ψ, hN, lapN, a.2, (e1 b).2]
    · simp [φ, χ, ψ, hN, lapN, a.2, (e2 b).2]
    · simp [φ, χ, ψ, hN, lapN, a.2, (e1 b).2]
    · simp [φ, χ, ψ, hN, lapN, a.2, (e2 b).2]
  have hdet : (N.submatrix φ χ).det =
      (N.submatrix (fun a : {x // x ∈ R} => (a : m)) (fun a => (e1 a : m))).det *
      (N.submatrix (fun a : {x // x ∉ R} => (a : m)) (fun a => (e2 a : m))).det := by
    rw [hblock, Matrix.det_fromBlocks_zero₂₁]
  have hperm : N.submatrix φ χ = (N.submatrix φ φ).submatrix id (χ.trans φ.symm) := by
    ext i j; simp
  have hsign : (N.submatrix φ χ).det = ((Equiv.Perm.sign (χ.trans φ.symm) : ℤ) : K) * N.det := by
    rw [hperm, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  let eF : Fin R.card ≃ {x // x ∈ R} := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let eF' : Fin (Fintype.card {x // x ∉ R}) ≃ {x // x ∉ R} := (Fintype.equivFin _).symm
  refine ⟨((Equiv.Perm.sign (χ.trans φ.symm) : ℤ) : K), ?_,
    fun i => (eF i : m), fun i => (e1 (eF i) : m), fun i => (eF' i : m), fun i => (e2 (eF' i) : m), ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (χ.trans φ.symm)) with h1 | h1 <;> simp [h1]
  · have hA : A.submatrix (fun i => (eF i : m)) (fun i => (e1 (eF i) : m)) =
        (N.submatrix (fun a : {x // x ∈ R} => (a : m)) (fun a => (e1 a : m))).submatrix eF eF := by
      ext i j
      simp [hN, lapN, (eF i).2, (e1 (eF j)).2]
    have hB : B.submatrix (fun i => (eF' i : m)) (fun i => (e2 (eF' i) : m)) =
        (N.submatrix (fun a : {x // x ∉ R} => (a : m)) (fun a => (e2 a : m))).submatrix eF' eF' := by
      ext i j
      simp [hN, lapN, (eF' i).2, (e2 (eF' j)).2]
    rw [hA, hB, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]
    have hs : ((Equiv.Perm.sign (χ.trans φ.symm) : ℤ) : K) *
        (((Equiv.Perm.sign (χ.trans φ.symm) : ℤ) : K) * N.det) = N.det := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (χ.trans φ.symm)) with h1 | h1 <;> simp [h1]
    rw [mul_assoc, ← hdet, hsign, hs]

end Laplace

/-! ### Closure under sums -/

section Sum

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma v_sign_nonneg {ε : K} (h : ε = 1 ∨ ε = -1) : 0 ≤ v ε := by
  rcases h with h | h <;> simp [h, AddValuation.map_neg, AddValuation.map_one]

/-- **Pooling.**  The sum of two matrices whose rungs live on disjoint supports satisfies the
relation on the union of the supports (the sum of the `j` smallest of the pooled rungs).  Laplace
expansion of `det (A + B)` into products of complementary minors. -/
theorem MinorRelOn.add {m ι : Type*} [Fintype m] [DecidableEq m] {p q : ι → Prop} {a : ι → ℤ}
    (hpq : ∀ i, p i → ¬ q i) {A B : Matrix m m K} (hA : MinorRelOn v p a A)
    (hB : MinorRelOn v q a B) : MinorRelOn v (fun i => p i ∨ q i) a (A + B) := by
  intro j f g
  rw [show (A + B).submatrix f g = A.submatrix f g + B.submatrix f g by ext; simp, det_add_expand]
  refine Wit.sum _ _ fun R _ => Wit.sum _ _ fun S _ => ?_
  set A' := A.submatrix f g
  set B' := B.submatrix f g
  by_cases hcard : R.card = S.card
  · obtain ⟨ε, hε, f1, g1, f2, g2, hdet⟩ := det_lapN_eq A' B' R S hcard
    rw [hdet, mul_assoc]
    have hw1 : Wit v p a R.card (A'.submatrix f1 g1).det := by
      have := hA R.card (f ∘ f1) (g ∘ g1)
      rwa [← Matrix.submatrix_submatrix] at this
    have hw2 : Wit v q a (Fintype.card {x // x ∉ R}) (B'.submatrix f2 g2).det := by
      have := hB (Fintype.card {x // x ∉ R}) (f ∘ f2) (g ∘ g2)
      rwa [← Matrix.submatrix_submatrix] at this
    have hk : R.card + Fintype.card {x // x ∉ R} = j := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      have := Finset.card_le_univ R
      simp only [Fintype.card_fin] at this
      omega
    have := (Wit.mul hpq hw1 hw2)
    rw [hk] at this
    exact this.mul_nonneg (v_sign_nonneg hε)
  · rw [det_lapN_eq_zero A' B' R S hcard]
    exact Or.inl rfl

end Sum

/-! ### Several matrices, a finite family -/

section Sum2

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma MinorRelOn.zero {m n ι : Type*} (p : ι → Prop) (a : ι → ℤ) :
    MinorRelOn v p a (0 : Matrix m n K) := by
  intro j f g
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Matrix.det_isEmpty]
    exact Wit.one _ _
  · left
    have : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
    simp [Matrix.det_zero]

/-- **Pooling over a finite family of classes.**  If the class matrices `H t` satisfy the relation
on pairwise disjoint supports `P t`, the sum satisfies it on the union of the supports. -/
theorem MinorRelOn.finsum {m ι s : Type*} [Fintype m] [DecidableEq m] [DecidableEq s]
    (a : ι → ℤ) (P : s → ι → Prop) (hP : ∀ t t', t ≠ t' → ∀ i, P t i → ¬ P t' i)
    (H : s → Matrix m m K) (u : Finset s) (h : ∀ t ∈ u, MinorRelOn v (P t) a (H t)) :
    MinorRelOn v (fun i => ∃ t ∈ u, P t i) a (∑ t ∈ u, H t) := by
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact MinorRelOn.zero _ _
  | insert t0 u ht0 ih =>
    rw [Finset.sum_insert ht0]
    have hdis : ∀ i, P t0 i → ¬ (fun i => ∃ t ∈ u, P t i) i := by
      rintro i hi ⟨t, ht, hti⟩
      exact hP t0 t (fun h' => ht0 (h' ▸ ht)) i hi hti
    have := MinorRelOn.add hdis (h t0 (Finset.mem_insert_self _ _))
      (ih fun t ht => h t (Finset.mem_insert_of_mem ht))
    refine this.weaken fun i hi => ?_
    rcases hi with hi | ⟨t, ht, hti⟩
    · exact ⟨t0, Finset.mem_insert_self _ _, hi⟩
    · exact ⟨t, Finset.mem_insert_of_mem ht, hti⟩

/-! ### Multiplication by integral matrices (the easy half of Cauchy–Binet) -/

/-- `det (X · W) = Σ_p (Π_i W (p i) i) · det X_p`, `X_p` the columns `p` of `X`. -/
theorem det_mul_expand {j : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix (Fin j) n K)
    (W : Matrix n (Fin j) K) :
    (X * W).det = ∑ p : Fin j → n, (∏ i, W (p i) i) * (X.submatrix id p).det := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul]
  have hrow : (Wᵀ * Xᵀ : Matrix (Fin j) (Fin j) K) = fun i => ∑ l : n, W l i • (Xᵀ l) := by
    ext i k
    simp [Matrix.mul_apply, Finset.sum_apply]
  have key := (Matrix.detRowAlternating (R := K) (n := Fin j)).toMultilinearMap.map_sum
    (g := fun i (l : n) => W l i • (Xᵀ l))
  change Matrix.detRowAlternating (Wᵀ * Xᵀ) = _
  rw [hrow]
  refine key.trans (Finset.sum_congr rfl fun p _ => ?_)
  have h1 := (Matrix.detRowAlternating (R := K) (n := Fin j)).map_smul_univ
    (fun i => W (p i) i) (fun i => Xᵀ (p i))
  have h2 : (fun i => Xᵀ (p i)) = ((X.submatrix id p)ᵀ : Matrix (Fin j) (Fin j) K) := by
    ext i k; simp
  have h3 : Matrix.detRowAlternating (R := K) (n := Fin j) ((X.submatrix id p)ᵀ) =
      (X.submatrix id p).det := Matrix.det_transpose _
  rw [h2, h3, smul_eq_mul] at h1
  exact h1

lemma v_prod_nonneg {ι : Type*} (s : Finset ι) (x : ι → K) (h : ∀ i ∈ s, 0 ≤ v (x i)) :
    0 ≤ v (∏ i ∈ s, x i) :=
  Finset.prod_induction x (fun y => 0 ≤ v y)
    (fun a b ha hb => by rw [AddValuation.map_mul]; exact add_nonneg ha hb)
    (by simp [AddValuation.map_one]) h

/-- Right multiplication by an integral matrix keeps the relation. -/
theorem MinorRelOn.mul_right {m n n' ι : Type*} [Fintype n] [DecidableEq n] {p : ι → Prop}
    {a : ι → ℤ} {H : Matrix m n K} {W : Matrix n n' K} (hW : ∀ r c, 0 ≤ v (W r c))
    (h : MinorRelOn v p a H) : MinorRelOn v p a (H * W) := by
  intro j f g
  have e : (H * W).submatrix f g = (H.submatrix f id) * (W.submatrix id g) := by
    ext i k; simp [Matrix.mul_apply]
  rw [e, det_mul_expand]
  refine Wit.sum _ _ fun q _ => ?_
  have hprod : 0 ≤ v (∏ i, (W.submatrix id g) (q i) i) :=
    v_prod_nonneg _ _ fun i _ => hW _ _
  have hw := h j f q
  have e2 : (H.submatrix f id).submatrix id q = H.submatrix f q := by ext; simp
  rw [e2]
  exact hw.mul_nonneg hprod

/-- Left multiplication by an integral matrix keeps the relation. -/
theorem MinorRelOn.mul_left {m m' n ι : Type*} [Fintype m] [DecidableEq m] {p : ι → Prop}
    {a : ι → ℤ} {H : Matrix m n K} {U : Matrix m' m K} (hU : ∀ r c, 0 ≤ v (U r c))
    (h : MinorRelOn v p a H) : MinorRelOn v p a (U * H) := by
  have := (h.transpose.mul_right (W := Uᵀ) (fun r c => hU c r)).transpose
  simpa [Matrix.transpose_mul] using this

/-- Two-sided: a congruence by integral matrices (a unimodular change of test basis). -/
theorem MinorRelOn.mul_integral {m m' n n' ι : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {p : ι → Prop} {a : ι → ℤ} {H : Matrix m n K} {U : Matrix m' m K}
    {W : Matrix n n' K} (hU : ∀ r c, 0 ≤ v (U r c)) (hW : ∀ r c, 0 ≤ v (W r c))
    (h : MinorRelOn v p a H) : MinorRelOn v p a (U * H * W) :=
  (h.mul_left hU).mul_right hW

/-! ### Entrywise bounds give the rungs `e + wf i + wg i` (monotone weights) -/

lemma v_prod_ge {ι : Type*} (s : Finset ι) (x : ι → K) (w : ι → ℤ)
    (h : ∀ i ∈ s, ((w i : ℤ) : WithTop ℤ) ≤ v (x i)) :
    ((∑ i ∈ s, w i : ℤ) : WithTop ℤ) ≤ v (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddValuation.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul]
    push_cast
    exact add_le_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A monotone weight summed over `j` distinct naturals is at least its sum over `0, …, j - 1`. -/
lemma sum_range_le_sum_of_monotone (w : ℕ → ℤ) (hw : Monotone w) (S : Finset ℕ) :
    ∑ i ∈ Finset.range S.card, w i ≤ ∑ x ∈ S, w x := by
  refine Finset.induction_on_max S (by simp) ?_
  intro a s hlt ih
  have ha : a ∉ s := fun h => lt_irrefl _ (hlt a h)
  have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hlt x hx)
  have hc : s.card ≤ a := by simpa using Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_range_succ]
  have := hw hc
  linarith

/-- **The entrywise arithmetic.**  If `v (H r c) ≥ e + wf r + wg c` with `wf`, `wg` monotone, every
`j × j` minor is `0` or has valuation `≥ Σ_{i<j} (e + wf i + wg i)`, the sum of the first `j` rungs. -/
theorem minor_ge_of_entries {h : ℕ} (e : ℤ) (wf wg : ℕ → ℤ) (hf : Monotone wf) (hg : Monotone wg)
    (H : Matrix (Fin h) (Fin h) K)
    (hm : ∀ r c : Fin h, ((e + wf r + wg c : ℤ) : WithTop ℤ) ≤ v (H r c)) (j : ℕ)
    (f g : Fin j → Fin h) :
    (H.submatrix f g).det = 0 ∨
      ((∑ i ∈ Finset.range j, (e + wf i + wg i) : ℤ) : WithTop ℤ) ≤ v (H.submatrix f g).det := by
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
  right
  classical
  have hsum : ∀ (w : ℕ → ℤ), Monotone w → ∀ k : Fin j → Fin h, Function.Injective k →
      ∑ i ∈ Finset.range j, w i ≤ ∑ i, w (k i : ℕ) := by
    intro w hw k hk
    have hinj : Function.Injective (fun i => (k i : ℕ)) := Fin.val_injective.comp hk
    have hcard : (Finset.univ.image fun i => (k i : ℕ)).card = j := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    have h1 := sum_range_le_sum_of_monotone w hw (Finset.univ.image fun i => (k i : ℕ))
    rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy), hcard] at h1
    exact h1
  have hf2 := hsum wf hf f hfi
  have hg2 := hsum wg hg g hgi
  rw [Matrix.det_apply']
  refine AddValuation.map_le_sum v fun σ _ => ?_
  rw [AddValuation.map_mul]
  have hprod := v_prod_ge (Finset.univ : Finset (Fin j))
    (fun i => (H.submatrix f g) (σ i) i) (fun i => e + wf (f (σ i) : ℕ) + wg (g i : ℕ))
    (fun i _ => hm _ _)
  have hσ : ∑ i, wf (f (σ i) : ℕ) = ∑ i, wf (f i : ℕ) :=
    Equiv.sum_comp σ (fun i => wf (f i : ℕ))
  have hs : ((∑ i ∈ Finset.range j, (e + wf i + wg i) : ℤ) : WithTop ℤ) ≤
      ((∑ i : Fin j, (e + wf (f (σ i) : ℕ) + wg (g i : ℕ)) : ℤ) : WithTop ℤ) := by
    refine WithTop.coe_le_coe.mpr ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.card_range]
    rw [hσ]
    linarith
  exact le_trans hs (le_trans hprod (le_add_of_nonneg_left (v_sign_nonneg
    (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]))))

/-- **The rung relation from entrywise bounds.**  With `wf`, `wg` monotone and rank at most `m` (the
minors of size `> m` vanish), the matrix satisfies `MinorRel` with the rungs `e + wf i + wg i`,
`i < m`. -/
theorem MinorRel.of_entries {h m : ℕ} (e : ℤ) (wf wg : ℕ → ℤ) (hf : Monotone wf)
    (hg : Monotone wg) (H : Matrix (Fin h) (Fin h) K)
    (hm : ∀ r c : Fin h, ((e + wf r + wg c : ℤ) : WithTop ℤ) ≤ v (H r c))
    (hz : ∀ j, m < j → ∀ f g : Fin j → Fin h, (H.submatrix f g).det = 0) :
    MinorRel v (fun i : Fin m => e + wf (i : ℕ) + wg (i : ℕ)) H := by
  intro j f g
  by_cases hj : j ≤ m
  · rcases minor_ge_of_entries e wf wg hf hg H hm j f g with h0 | hv
    · exact Or.inl h0
    · refine Or.inr ⟨(Finset.univ : Finset (Fin j)).map (Fin.castLEEmb hj), by simp, by simp, ?_⟩
      refine le_trans (le_of_eq ?_) hv
      rw [Finset.sum_map]
      simp only [Fin.castLEEmb_apply, Fin.val_castLE]
      rw [Fin.sum_univ_eq_sum_range (fun i => e + wf i + wg i) j]
  · exact Or.inl (hz j (by omega) f g)

/-- The Hankel case `wf = wg = id`: the rungs `e + 2 i`. -/
theorem MinorRel.lin_of_entries {h m : ℕ} (e : ℤ) (H : Matrix (Fin h) (Fin h) K)
    (hm : ∀ r c : Fin h, ((e + (r : ℕ) + (c : ℕ) : ℤ) : WithTop ℤ) ≤ v (H r c))
    (hz : ∀ j, m < j → ∀ f g : Fin j → Fin h, (H.submatrix f g).det = 0) :
    MinorRel v (fun i : Fin m => e + 2 * ((i : ℕ) : ℤ)) H := by
  have := MinorRel.of_entries (m := m) e (fun i : ℕ => (i : ℤ)) (fun i : ℕ => (i : ℤ))
    (fun a b hab => Int.ofNat_le.mpr hab) (fun a b hab => Int.ofNat_le.mpr hab) H hm hz
  intro j f g
  have := this j f g
  rcases this with h0 | ⟨S, hS, hp, hv⟩
  · exact Or.inl h0
  · exact Or.inr ⟨S, hS, hp, le_trans (le_of_eq (by congr 1; exact Finset.sum_congr rfl fun i _ => by ring)) hv⟩

/-! ### The ladder for one matrix -/

/-- **Ladder.**  If `H` satisfies the relation and `S` is a `card m`-subset of the support whose rung
sum is minimal, then `v (det H) ≥ Σ_S a`. -/
theorem MinorRelOn.det_ge {m ι : Type*} [Fintype m] [DecidableEq m] {p : ι → Prop} {a : ι → ℤ}
    {H : Matrix m m K} (h : MinorRelOn v p a H) (S : Finset ι) (hS : S.card = Fintype.card m)
    (hmin : ∀ T : Finset ι, (∀ i ∈ T, p i) → T.card = S.card → ∑ i ∈ S, a i ≤ ∑ i ∈ T, a i) :
    ((∑ i ∈ S, a i : ℤ) : WithTop ℤ) ≤ v H.det := by
  have e := (Fintype.equivFin m).symm
  have hw := h (Fintype.card m) e e
  rw [Matrix.det_submatrix_equiv_self] at hw
  rcases hw with h0 | ⟨T, hT, hTp, hv⟩
  · rw [h0, AddValuation.map_zero]; exact le_top
  · exact le_trans (WithTop.coe_le_coe.mpr (hmin T hTp (by rw [hT, hS]))) hv

end Sum2

end CatalanCore.Uniform.Content.Generic.UR
