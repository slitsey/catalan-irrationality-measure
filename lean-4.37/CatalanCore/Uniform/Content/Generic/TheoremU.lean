module

public import CatalanCore.Linalg.RankDvd
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

/-!
# Theorem U (row C05): the Smith ladder plus the corank of the tie matrix

Let `R` be a discrete valuation ring with uniformiser `ϖ`, residue map `φ : R → k`, and `K` its
fraction field.  Let `H` be an `n × n` matrix over `K` with a one-sided factorisation up to the
level `c`:
`H = P · diag(ϖ^{a_i}) · Q + ϖ^{c+1} E`   (`P : n × ι`, `Q : ι × n`, `E : n × n` over `R`,
rungs `a : ι → ℤ`).  A sum of class forms `∑_s P_s diag(ϖ^{r_{s,j}}) Q_s` is the case
`ι = Σ s, m s` (`smith_ladder_corank_classes`).

* `bordered` is the square matrix `𝓜_c` over `R` of size `|A| + n`, `A = {i | a_i < c}`;
* `tie` is its reduction `[[0, Q̄_A], [P̄_A, P̄_T Q̄_T]]` (`map_bordered_eq_tie`);
* `det_eq_ladder_bordered`: the exact identity
  `det H = (-1)^{|A|} · ϖ^{L(c)} · det 𝓜_c`, `L(c) = n c − ∑_i (c − a_i)₊` (`ladder`);
* `pow_dvd_det_bordered`: `ϖ^{corank 𝔗_c} ∣ det 𝓜_c` (the rank principle `Linalg.dvd_det_of_rank`);
* `smith_ladder_corank_level`: for a valuation `v` with `v ϖ = 1` and `v ≥ 0` on `R`,
  `v(det H) = L(c) + v(det 𝓜_c) ≥ L(c) + corank 𝔗_c`, with `v(det H) = L(c)` iff `det 𝔗_c ≠ 0`;
* `ladder_le_sum`, `exists_ladder_eq`: `max_c L(c)` is the sum of the `n` smallest rungs, attained
  at the `n`-th smallest rung;
* `smith_ladder_corank`: the headline, `v(det H) = (sum of the n smallest rungs) + v(det 𝓜_c)`
  at that level, and `≥ … + corank 𝔗_c`.

No hypothesis is placed on `H` beyond the factorisation.
-/

open Matrix Finset

namespace CatalanCore.Uniform.Content.Generic

/-! ### Helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

/-- A sum over a subtype is a sum with an indicator. -/
lemma sum_subtype_ite {β : Type*} [AddCommMonoid β] (p : ι → Prop) [DecidablePred p]
    (f : ι → β) : ∑ i : {i // p i}, f i = ∑ i, if p i then f i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (by simp) f).symm

/-- Entries of a matrix product with a diagonal in the middle. -/
lemma mul_diagonal_mul_apply {α β γ S : Type*} [CommRing S] [Fintype β] [DecidableEq β]
    (M : Matrix α β S) (d : β → S) (N : Matrix β γ S) (j : α) (l : γ) :
    (M * Matrix.diagonal d * N) j l = ∑ i, M j i * d i * N i l := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal]

end Helpers

/-! ### The objects -/

/-- The rungs strictly below the level `c`. -/
abbrev Below {ι : Type*} (a : ι → ℤ) (c : ℤ) : Type _ := {i : ι // a i < c}

/-- The rungs exactly at the level `c`. -/
abbrev Tied {ι : Type*} (a : ι → ℤ) (c : ℤ) : Type _ := {i : ι // a i = c}

/-- The ladder value `L(c) = h c − ∑_i (c − a_i)₊`. -/
def ladder {ι : Type*} [Fintype ι] (a : ι → ℤ) (h : ℕ) (c : ℤ) : ℤ :=
  (h : ℤ) * c - ∑ i, max (c - a i) 0

/-- `ϖ^{(c - a_i)}` on the rungs below the level (the diagonal of `Λ̃_A⁻¹`). -/
def ut {S : Type*} [CommRing S] {ι : Type*} (ϖ : S) (a : ι → ℤ) (c : ℤ) : Below a c → S :=
  fun i => ϖ ^ (c - a i).toNat

/-- `ϖ^{(a_i - c)}` on the rungs at or above the level, `0` below (the diagonal of `Λ̃_B`). -/
def wt {S : Type*} [CommRing S] {ι : Type*} (ϖ : S) (a : ι → ℤ) (c : ℤ) : ι → S :=
  fun i => if a i < c then 0 else ϖ ^ (a i - c).toNat

/-- The columns `A` of `P`. -/
def colA {S : Type*} {n ι : Type*} (P : Matrix n ι S) (a : ι → ℤ) (c : ℤ) :
    Matrix n (Below a c) S :=
  P.submatrix id Subtype.val

/-- The rows `A` of `Q`. -/
def rowA {S : Type*} {n ι : Type*} (Q : Matrix ι n S) (a : ι → ℤ) (c : ℤ) :
    Matrix (Below a c) n S :=
  Q.submatrix Subtype.val id

/-- The columns `T` of `P`. -/
def colT {S : Type*} {n ι : Type*} (P : Matrix n ι S) (a : ι → ℤ) (c : ℤ) :
    Matrix n (Tied a c) S :=
  P.submatrix id Subtype.val

/-- The rows `T` of `Q`. -/
def rowT {S : Type*} {n ι : Type*} (Q : Matrix ι n S) (a : ι → ℤ) (c : ℤ) :
    Matrix (Tied a c) n S :=
  Q.submatrix Subtype.val id

/-- The block `−Λ̃_A⁻¹`. -/
def bDiag {S : Type*} [CommRing S] {ι : Type*} [DecidableEq ι] (ϖ : S) (a : ι → ℤ) (c : ℤ) :
    Matrix (Below a c) (Below a c) S :=
  -(Matrix.diagonal (ut ϖ a c))

/-- The square matrix `𝓜_c = [[−Λ̃_A⁻¹, Q_A], [P_A, P_B Λ̃_B Q_B + ϖ E]]` over `R`, indexed by
`A ⊕ n` with `A = {i | a_i < c}`. -/
def bordered {S : Type*} [CommRing S] {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] (ϖ : S) (a : ι → ℤ) (c : ℤ) (P : Matrix n ι S) (Q : Matrix ι n S)
    (E : Matrix n n S) : Matrix (Below a c ⊕ n) (Below a c ⊕ n) S :=
  Matrix.fromBlocks (bDiag ϖ a c) (rowA Q a c) (colA P a c)
    (P * Matrix.diagonal (wt ϖ a c) * Q + ϖ • E)

/-- The tie matrix `𝔗_c = [[0, Q̄_A], [P̄_A, P̄_T Q̄_T]]`. -/
def tie {S : Type*} [CommRing S] {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] (a : ι → ℤ) (c : ℤ) (P : Matrix n ι S) (Q : Matrix ι n S) :
    Matrix (Below a c ⊕ n) (Below a c ⊕ n) S :=
  Matrix.fromBlocks 0 (rowA Q a c) (colA P a c) (colT P a c * rowT Q a c)

/-- The corank of a square matrix over a field: size minus rank. -/
noncomputable def corank {k : Type*} [Field k] {I : Type*} [Fintype I] (T : Matrix I I k) : ℕ :=
  Fintype.card I - T.rank

/-! ### Reduction of the bordered matrix -/

section Reduction

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

lemma map_bDiag {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (ϖ : S) (a : ι → ℤ)
    (c : ℤ) : (bDiag ϖ a c).map f = bDiag (f ϖ) a c := by
  unfold bDiag ut
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

lemma map_diag_wt {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (ϖ : S) (a : ι → ℤ)
    (c : ℤ) : (Matrix.diagonal (wt ϖ a c)).map f = Matrix.diagonal (wt (f ϖ) a c) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h : a i < c <;> simp [wt, h]
  · simp [hij]

lemma bDiag_zero {S : Type*} [CommRing S] (a : ι → ℤ) (c : ℤ) : bDiag (0 : S) a c = 0 := by
  unfold bDiag ut
  ext i j
  by_cases hij : i = j
  · subst hij
    have hm : (c - a i).toNat ≠ 0 := by have := i.2; omega
    simp [zero_pow hm]
  · simp [hij]

/-- At `ϖ = 0` the weights `Λ̃_B` become the indicator of the rungs at the level. -/
lemma mul_wt_zero_mul {S : Type*} [CommRing S] {m m' : Type*} (a : ι → ℤ) (c : ℤ)
    (M : Matrix m ι S) (N : Matrix ι m' S) :
    M * Matrix.diagonal (wt (0 : S) a c) * N = colT M a c * rowT N a c := by
  ext j l
  rw [mul_diagonal_mul_apply]
  calc (∑ i, M j i * wt (0 : S) a c i * N i l)
      = ∑ i, if a i = c then M j i * N i l else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : a i < c
        · have h2 : a i ≠ c := ne_of_lt h1
          simp [wt, h1, h2]
        · by_cases h2 : a i = c
          · simp [wt, h2]
          · have h3 : (a i - c).toNat ≠ 0 := by omega
            simp [wt, h1, h2, zero_pow h3]
    _ = ∑ i : Tied a c, M j i * N i l :=
        (sum_subtype_ite (fun i => a i = c) (fun i => M j i * N i l)).symm
    _ = (colT M a c * rowT N a c) j l := by simp [Matrix.mul_apply, colT, rowT]

/-- A diagonal sandwiched between the columns `A` of `P` and the rows `A` of `M` is a diagonal
restricted to the rungs below the level. -/
lemma colA_mul_diag_mul_rowA {S : Type*} [CommRing S] {m m' : Type*} (P : Matrix m ι S)
    (a : ι → ℤ) (c : ℤ) (d : ι → S) (M : Matrix ι m' S) :
    colA P a c * Matrix.diagonal (fun i : Below a c => d i) * rowA M a c
      = P * Matrix.diagonal (fun i => if a i < c then d i else 0) * M := by
  ext j l
  rw [mul_diagonal_mul_apply, mul_diagonal_mul_apply]
  rw [show (∑ i : Below a c, colA P a c j i * d i * rowA M a c i l)
      = ∑ i, if a i < c then P j i * d i * M i l else 0 from
    sum_subtype_ite (fun i => a i < c) (fun i => P j i * d i * M i l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i < c <;> simp [h]

lemma colA_mul {S : Type*} [CommRing S] {m m' : Type*} [Fintype m'] (X : Matrix m m' S)
    (Y : Matrix m' ι S) (a : ι → ℤ) (c : ℤ) : colA (X * Y) a c = X * colA Y a c := by
  ext j i
  simp [colA, Matrix.mul_apply]

lemma rowA_mul {S : Type*} [CommRing S] {m m' : Type*} [Fintype m'] (X : Matrix ι m' S)
    (Y : Matrix m' m S) (a : ι → ℤ) (c : ℤ) : rowA (X * Y) a c = rowA X a c * Y := by
  ext i j
  simp [rowA, Matrix.mul_apply]

/-- `bordered` commutes with ring homomorphisms. -/
lemma map_bordered {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (ϖ : S) (a : ι → ℤ)
    (c : ℤ) (P : Matrix n ι S) (Q : Matrix ι n S) (E : Matrix n n S) :
    (bordered ϖ a c P Q E).map f
      = bordered (f ϖ) a c (P.map f) (Q.map f) (E.map f) := by
  unfold bordered
  rw [Matrix.fromBlocks_map]
  refine Matrix.fromBlocks_inj.2 ⟨map_bDiag f ϖ a c, rfl, rfl, ?_⟩
  have hs : (ϖ • E).map f = f ϖ • E.map f := by
    ext i j
    simp [Matrix.smul_apply]
  have hsum : ∀ X Y : Matrix n n S, (X + Y).map f = X.map f + Y.map f := by
    intro X Y
    ext i j
    simp
  rw [hsum, Matrix.map_mul, Matrix.map_mul, map_diag_wt, hs]

/-- At `ϖ = 0` the bordered matrix is the tie matrix. -/
lemma bordered_zero {S : Type*} [CommRing S] (a : ι → ℤ) (c : ℤ) (P : Matrix n ι S)
    (Q : Matrix ι n S) (E : Matrix n n S) : bordered (0 : S) a c P Q E = tie a c P Q := by
  unfold bordered tie
  refine Matrix.fromBlocks_inj.2 ⟨bDiag_zero a c, rfl, rfl, ?_⟩
  rw [zero_smul, add_zero]
  exact mul_wt_zero_mul a c P Q

/-- The reduction of `𝓜_c` modulo `ϖ` is the tie matrix of the reductions. -/
lemma map_bordered_eq_tie {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k) {ϖ : R}
    (hϖ : φ ϖ = 0) (a : ι → ℤ) (c : ℤ) (P : Matrix n ι R) (Q : Matrix ι n R)
    (E : Matrix n n R) :
    (bordered ϖ a c P Q E).map φ = tie a c (P.map φ) (Q.map φ) := by
  rw [map_bordered, hϖ, bordered_zero]

end Reduction

/-! ### The determinant identity -/

section Identity

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- The inverse of `−Λ̃_A⁻¹`. -/
@[instance_reducible]
noncomputable def bDiagInvertible {K : Type*} [Field K] {p : K} (hp : p ≠ 0) (a : ι → ℤ)
    (c : ℤ) : Invertible (bDiag p a c) where
  invOf := -(Matrix.diagonal fun i : Below a c => (ut p a c i)⁻¹)
  invOf_mul_self := by
    unfold bDiag
    rw [neg_mul_neg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (pow_ne_zero _ hp)
  mul_invOf_self := by
    unfold bDiag
    rw [neg_mul_neg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (pow_ne_zero _ hp)

omit [DecidableEq ι] in
lemma sum_below (a : ι → ℤ) (c : ℤ) :
    ∑ i : Below a c, (((c - a i).toNat : ℕ) : ℤ) = ∑ i, max (c - a i) 0 := by
  rw [show (∑ i : Below a c, (((c - a i).toNat : ℕ) : ℤ))
      = ∑ i, if a i < c then (((c - a i).toNat : ℕ) : ℤ) else 0 from
    sum_subtype_ite (fun i => a i < c) (fun i => (((c - a i).toNat : ℕ) : ℤ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i < c
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    omega

lemma final_algebra {K : Type*} [Field K] (X s pL pS q : K) (hsq : s * s = 1)
    (key : pL * (pS * q) = 1) : X = s * pL * (s * pS * (q * X)) := by
  linear_combination (-(X * (pL * (pS * q)))) * hsq + (-X) * key

/-- **The identity over a field.** -/
theorem det_eq_ladder_bordered_field {K : Type*} [Field K] {p : K} (hp : p ≠ 0) (a : ι → ℤ)
    (c : ℤ) (P : Matrix n ι K) (Q : Matrix ι n K) (E : Matrix n n K) (H : Matrix n n K)
    (hH : H = P * Matrix.diagonal (fun i => p ^ a i) * Q + p ^ (c + 1) • E) :
    H.det = (-1) ^ Fintype.card (Below a c) * p ^ ladder a (Fintype.card n) c
      * (bordered p a c P Q E).det := by
  letI : Invertible (bDiag p a c) := bDiagInvertible hp a c
  have hdet : (bordered p a c P Q E).det = (bDiag p a c).det
      * ((P * Matrix.diagonal (wt p a c) * Q + p • E)
          - colA P a c * ⅟(bDiag p a c) * rowA Q a c).det := by
    unfold bordered
    exact Matrix.det_fromBlocks₁₁ _ _ _ _
  have hinv : ⅟(bDiag p a c) = -(Matrix.diagonal fun i : Below a c => (ut p a c i)⁻¹) := rfl
  have hpc : p ^ (-c) * p ^ (c + 1) = p := by
    rw [← zpow_add₀ hp]; simp
  have hschur : ((P * Matrix.diagonal (wt p a c) * Q + p • E)
      - colA P a c * ⅟(bDiag p a c) * rowA Q a c)
      = p ^ (-c) • H := by
    subst hH
    ext j l
    have e2 : (colA P a c * ⅟(bDiag p a c) * rowA Q a c) j l
        = -∑ i : Below a c, (colA P a c) j i * (ut p a c i)⁻¹ * (rowA Q a c) i l := by
      rw [hinv, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, mul_diagonal_mul_apply]
    have hD : (P * Matrix.diagonal (wt p a c) * Q + p • E) j l
        = (∑ i, P j i * wt p a c i * Q i l) + p * E j l := by
      rw [Matrix.add_apply, mul_diagonal_mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hH' : (p ^ (-c) • (P * Matrix.diagonal (fun i => p ^ a i) * Q + p ^ (c + 1) • E)) j l
        = ∑ i, p ^ (-c) * (P j i * p ^ a i * Q i l) + p * E j l := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        mul_diagonal_mul_apply, mul_add, Finset.mul_sum, ← mul_assoc (p ^ (-c)), hpc]
    have hsumA : ∑ i : Below a c, (colA P a c) j i * (ut p a c i)⁻¹ * (rowA Q a c) i l
        = ∑ i, if a i < c then P j i * (p ^ (c - a i).toNat)⁻¹ * Q i l else 0 :=
      sum_subtype_ite (fun i => a i < c) (fun i => P j i * (p ^ (c - a i).toNat)⁻¹ * Q i l)
    have hterm : ∀ i, P j i * wt p a c i * Q i l
        + (if a i < c then P j i * (p ^ (c - a i).toNat)⁻¹ * Q i l else 0)
        = p ^ (-c) * (P j i * p ^ a i * Q i l) := by
      intro i
      by_cases h : a i < c
      · have hz : (p ^ (c - a i).toNat)⁻¹ = p ^ (-c) * p ^ a i := by
          rw [← zpow_add₀ hp, ← zpow_natCast, ← zpow_neg]
          congr 1
          omega
        have hw : wt p a c i = 0 := by simp [wt, h]
        simp only [h, ↓reduceIte]
        rw [hz, hw]
        ring
      · have hz : p ^ (a i - c).toNat = p ^ (-c) * p ^ a i := by
          rw [← zpow_add₀ hp, ← zpow_natCast]
          congr 1
          omega
        have hw : wt p a c i = p ^ (a i - c).toNat := by simp [wt, h]
        simp only [h, ↓reduceIte]
        rw [hw, hz]
        ring
    rw [Matrix.sub_apply, hD, e2, hH', sub_neg_eq_add, hsumA]
    have hs : ∑ i, p ^ (-c) * (P j i * p ^ a i * Q i l)
        = ∑ i, (P j i * wt p a c i * Q i l
          + (if a i < c then P j i * (p ^ (c - a i).toNat)⁻¹ * Q i l else 0)) :=
      Finset.sum_congr rfl fun i _ => (hterm i).symm
    rw [hs, Finset.sum_add_distrib]
    ring
  have hdetD : (bDiag p a c).det
      = (-1) ^ Fintype.card (Below a c) * ∏ i : Below a c, p ^ (c - a i).toNat := by
    unfold bDiag
    rw [Matrix.det_neg, Matrix.det_diagonal]
    rfl
  have hprod : ∏ i : Below a c, p ^ (c - a i).toNat = p ^ (∑ i, max (c - a i) 0) := by
    rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast]
    congr 1
    exact_mod_cast sum_below a c
  have key : p ^ ladder a (Fintype.card n) c
      * (p ^ (∑ i, max (c - a i) 0) * (p ^ (-c)) ^ Fintype.card n) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp, ← zpow_add₀ hp]
    have h0 : ladder a (Fintype.card n) c
        + ((∑ i, max (c - a i) 0) + (-c * ((Fintype.card n : ℕ) : ℤ))) = 0 := by
      unfold ladder; ring
    rw [h0, zpow_zero]
  have hsq : ((-1 : K) ^ Fintype.card (Below a c)) * (-1) ^ Fintype.card (Below a c) = 1 := by
    rw [← mul_pow]; simp
  rw [hdet, hschur, Matrix.det_smul, hdetD, hprod]
  exact final_algebra _ _ _ _ _ hsq key

end Identity

/-! ### The identity over `R`, the rank principle, and the ladder -/

section RingLevel

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **Theorem U(a): the exact identity** `det H = (-1)^{|A|} ϖ^{L(c)} det 𝓜_c`. -/
theorem det_eq_ladder_bordered {ϖ : R} (hϖ0 : algebraMap R K ϖ ≠ 0) (a : ι → ℤ) (c : ℤ)
    (P : Matrix n ι R) (Q : Matrix ι n R) (E : Matrix n n R) (H : Matrix n n K)
    (hH : H = P.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K ϖ ^ a i)
      * Q.map (algebraMap R K) + algebraMap R K ϖ ^ (c + 1) • E.map (algebraMap R K)) :
    H.det = (-1) ^ Fintype.card (Below a c) * algebraMap R K ϖ ^ ladder a (Fintype.card n) c
      * algebraMap R K (bordered ϖ a c P Q E).det := by
  have h := det_eq_ladder_bordered_field hϖ0 a c (P.map (algebraMap R K))
    (Q.map (algebraMap R K)) (E.map (algebraMap R K)) H hH
  have hm : algebraMap R K (bordered ϖ a c P Q E).det
      = (bordered (algebraMap R K ϖ) a c (P.map (algebraMap R K)) (Q.map (algebraMap R K))
          (E.map (algebraMap R K))).det := by
    rw [← map_bordered (algebraMap R K) ϖ a c P Q E]
    exact RingHom.map_det (algebraMap R K) (bordered ϖ a c P Q E)
  rw [h, hm]

/-- Entries of the residue-field reduction: `φ det 𝓜_c = det 𝔗_c`. -/
lemma map_det_bordered {k : Type*} [Field k] (φ : R →+* k) {ϖ : R} (hϖ : φ ϖ = 0)
    (a : ι → ℤ) (c : ℤ) (P : Matrix n ι R) (Q : Matrix ι n R) (E : Matrix n n R) :
    φ (bordered ϖ a c P Q E).det = (tie a c (P.map φ) (Q.map φ)).det := by
  calc φ (bordered ϖ a c P Q E).det = ((bordered ϖ a c P Q E).map φ).det :=
        RingHom.map_det φ (bordered ϖ a c P Q E)
    _ = (tie a c (P.map φ) (Q.map φ)).det := by rw [map_bordered_eq_tie φ hϖ]

/-- The rank principle on a finite index type. -/
lemma dvd_det_of_rank_fintype [IsDomain R] {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
    (φ : R →+* k) {ϖ : R} (hϖ : Prime ϖ) (hker : ∀ x, φ x = 0 ↔ ϖ ∣ x) (B : Matrix I I R)
    (m : ℕ) (hrk : (B.map φ).rank + m ≤ Fintype.card I) : ϖ ^ m ∣ B.det := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have h := CatalanCore.Linalg.dvd_det_of_rank φ hϖ hker (Fintype.card I) m (B.submatrix e e) (by
    have hmap : (B.submatrix e e).map φ = (B.map φ).submatrix e e := rfl
    rw [hmap, Matrix.rank_submatrix]
    exact hrk)
  rwa [Matrix.det_submatrix_equiv_self] at h

/-- **Theorem U(b): the corank of the tie matrix divides `det 𝓜_c`.** -/
theorem pow_dvd_det_bordered [IsDomain R] {k : Type*} [Field k] (φ : R →+* k) {ϖ : R}
    (hϖ : Prime ϖ) (hker : ∀ x, φ x = 0 ↔ ϖ ∣ x) (a : ι → ℤ) (c : ℤ) (P : Matrix n ι R)
    (Q : Matrix ι n R) (E : Matrix n n R) :
    ϖ ^ corank (tie a c (P.map φ) (Q.map φ)) ∣ (bordered ϖ a c P Q E).det := by
  have hφ : φ ϖ = 0 := (hker ϖ).2 dvd_rfl
  refine dvd_det_of_rank_fintype φ hϖ hker _ _ ?_
  rw [map_bordered_eq_tie φ hφ]
  unfold corank
  have := Matrix.rank_le_card_width (tie a c (P.map φ) (Q.map φ))
  omega

end RingLevel

/-! ### Class sums -/

section Classes

variable {R : Type*} [CommRing R]

/-- The columns of the class factors, stacked. -/
def stackP {n s : Type*} {m : s → Type*} (Pc : ∀ t, Matrix n (m t) R) :
    Matrix n (Σ t, m t) R :=
  Matrix.of fun j x => Pc x.1 j x.2

/-- The rows of the class factors, stacked. -/
def stackQ {n s : Type*} {m : s → Type*} (Qc : ∀ t, Matrix (m t) n R) :
    Matrix (Σ t, m t) n R :=
  Matrix.of fun x l => Qc x.1 x.2 l

lemma stack_mul {n s : Type*} {m : s → Type*} [Fintype s] [∀ t, Fintype (m t)]
    [∀ t, DecidableEq (m t)] [DecidableEq (Σ t, m t)]
    (Pc : ∀ t, Matrix n (m t) R) (Qc : ∀ t, Matrix (m t) n R) (d : ∀ t, m t → R) :
    stackP Pc * Matrix.diagonal (fun x : Σ t, m t => d x.1 x.2) * stackQ Qc
      = ∑ t, Pc t * Matrix.diagonal (d t) * Qc t := by
  ext j l
  rw [mul_diagonal_mul_apply, Matrix.sum_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun t _ =>
    (mul_diagonal_mul_apply (Pc t) (d t) (Qc t) j l).symm

lemma map_stackP {R' : Type*} [CommRing R'] (f : R →+* R') {n s : Type*} {m : s → Type*}
    (Pc : ∀ t, Matrix n (m t) R) : (stackP Pc).map f = stackP fun t => (Pc t).map f := rfl

lemma map_stackQ {R' : Type*} [CommRing R'] (f : R →+* R') {n s : Type*} {m : s → Type*}
    (Qc : ∀ t, Matrix (m t) n R) : (stackQ Qc).map f = stackQ fun t => (Qc t).map f := rfl

end Classes

/-! ### The ladder maximum -/

section LadderSum

variable {ι : Type*} [Fintype ι]

/-- Every level gives at most the sum of any `h` rungs. -/
lemma ladder_le_sum (a : ι → ℤ) (h : ℕ) (c : ℤ) (S : Finset ι) (hS : S.card = h) :
    ladder a h c ≤ ∑ i ∈ S, a i := by
  unfold ladder
  have h1 : ∑ i ∈ S, max (c - a i) 0 ≤ ∑ i, max (c - a i) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => le_max_right _ _)
  have h2 : ∑ i ∈ S, (c - a i) ≤ ∑ i ∈ S, max (c - a i) 0 :=
    Finset.sum_le_sum fun i _ => le_max_left _ _
  have h3 : ∑ i ∈ S, (c - a i) = (h : ℤ) * c - ∑ i ∈ S, a i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul]
  linarith

/-- The maximum over levels is the sum of the `h` smallest rungs, attained at the `h`-th. -/
lemma exists_ladder_eq (a : ι → ℤ) (S : Finset ι)
    (hS : ∀ T : Finset ι, T.card = S.card → ∑ i ∈ S, a i ≤ ∑ i ∈ T, a i) :
    ∃ c : ℤ, ladder a S.card c = ∑ i ∈ S, a i := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨-(∑ i, |a i|), ?_⟩
    unfold ladder
    have h0 : ∀ i, max (-(∑ j, |a j|) - a i) 0 = 0 := by
      intro i
      have h1 : |a i| ≤ ∑ j, |a j| :=
        Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := neg_abs_le (a i)
      apply max_eq_right
      linarith
    simp [h0]
  · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_mem_eq_sup' hne a
    set c := S.sup' hne a with hc
    refine ⟨c, ?_⟩
    have hle : ∀ i ∈ S, a i ≤ c := fun i hi => Finset.le_sup' a hi
    have hge : ∀ i, i ∉ S → c ≤ a i := by
      intro i hi
      by_contra hlt0
      have hlt : a i < c := not_le.1 hlt0
      have hnot : i ∉ S.erase i0 := fun h => hi (Finset.mem_of_mem_erase h)
      have hcard : (insert i (S.erase i0)).card = S.card := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hi0]
        have : 0 < S.card := Finset.card_pos.2 hne
        omega
      have h1 := hS _ hcard
      rw [Finset.sum_insert hnot] at h1
      have h2 := Finset.add_sum_erase S a hi0
      linarith
    have e1 : ∀ i ∈ S, max (c - a i) 0 = c - a i := fun i hi =>
      max_eq_left (by linarith [hle i hi])
    have e2 : ∀ i ∈ (Finset.univ : Finset ι), i ∉ S → max (c - a i) 0 = 0 := fun i _ hi =>
      max_eq_right (by linarith [hge i hi])
    have hsum : ∑ i, max (c - a i) 0 = ∑ i ∈ S, (c - a i) :=
      (Finset.sum_subset (Finset.subset_univ S) e2).symm.trans (Finset.sum_congr rfl e1)
    unfold ladder
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring

end LadderSum

/-! ### The DVR statements -/

section DVR

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

lemma residue_ker {ϖ : R} (hϖ : Irreducible ϖ) (x : R) :
    IsLocalRing.residue R x = 0 ↔ ϖ ∣ x := by
  rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma algebraMap_ne_zero {ϖ : R} (hϖ : Irreducible ϖ) : algebraMap R K ϖ ≠ 0 := fun h =>
  hϖ.ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective R K)).1 h)

/-- **Theorem U (integral form).**  For every level `c`, with `T = 𝔗_c` over the residue field:
the exact identity; `det H ∈ ϖ^{L(c) + corank T} R`; and `det T ≠ 0` iff `det H = ± ϖ^{L(c)}`
times a unit. -/
theorem smith_ladder_corank_integral {ϖ : R} (hϖ : Irreducible ϖ) (a : ι → ℤ) (c : ℤ)
    (P : Matrix n ι R) (Q : Matrix ι n R) (E : Matrix n n R) (H : Matrix n n K)
    (hH : H = P.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K ϖ ^ a i)
      * Q.map (algebraMap R K) + algebraMap R K ϖ ^ (c + 1) • E.map (algebraMap R K)) :
    (H.det = (-1) ^ Fintype.card (Below a c) * algebraMap R K ϖ ^ ladder a (Fintype.card n) c
        * algebraMap R K (bordered ϖ a c P Q E).det) ∧
    (∃ w : R, H.det = (-1) ^ Fintype.card (Below a c)
        * algebraMap R K ϖ ^ (ladder a (Fintype.card n) c
          + (corank (tie a c (P.map (IsLocalRing.residue R)) (Q.map (IsLocalRing.residue R))) : ℤ))
        * algebraMap R K w) ∧
    ((tie a c (P.map (IsLocalRing.residue R)) (Q.map (IsLocalRing.residue R))).det ≠ 0
      ↔ IsUnit (bordered ϖ a c P Q E).det) := by
  have hp0 : algebraMap R K ϖ ≠ 0 := algebraMap_ne_zero hϖ
  have h1 := det_eq_ladder_bordered hp0 a c P Q E H hH
  have hφ : IsLocalRing.residue R ϖ = 0 := (residue_ker hϖ ϖ).2 dvd_rfl
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := pow_dvd_det_bordered (IsLocalRing.residue R) (irreducible_iff_prime.1 hϖ)
      (residue_ker hϖ) a c P Q E
    refine ⟨w, ?_⟩
    rw [h1, hw, map_mul, map_pow, zpow_add₀ hp0, zpow_natCast]
    ring
  · have hdet := map_det_bordered (IsLocalRing.residue R) hφ a c P Q E
    constructor
    · intro hne
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hm
      apply hne
      rw [← hdet]
      exact (IsLocalRing.residue_eq_zero_iff _).2 hm
    · intro hu hz
      have h2 := hu.map (IsLocalRing.residue R)
      rw [hdet] at h2
      exact h2.ne_zero hz

end DVR

/-! ### Valuations -/

section Val

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

lemma v_zpow (v : AddValuation K (WithTop ℤ)) {x : K} (hx : v x = 1) (z : ℤ) :
    v (x ^ z) = ((z : ℤ) : WithTop ℤ) := by
  have hn : ∀ m : ℕ, v (x ^ m) = (((m : ℕ) : ℤ) : WithTop ℤ) := by
    intro m
    rw [AddValuation.map_pow, hx]
    simp
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hn]
  · rw [zpow_neg, zpow_natCast, AddValuation.map_inv, hn]
    simp

lemma v_neg_one_pow (v : AddValuation K (WithTop ℤ)) (m : ℕ) : v ((-1 : K) ^ m) = 0 := by
  rw [AddValuation.map_pow, AddValuation.map_neg, AddValuation.map_one, smul_zero]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma v_unit (v : AddValuation K (WithTop ℤ)) (hv2 : ∀ r : R, 0 ≤ v (algebraMap R K r))
    {u : R} (hu : IsUnit u) : v (algebraMap R K u) = 0 := by
  obtain ⟨u', rfl⟩ := hu
  have h1 := hv2 (u' : R)
  have h2 := hv2 ((u'⁻¹ : Rˣ) : R)
  have h3 : v (algebraMap R K (u' : R)) + v (algebraMap R K ((u'⁻¹ : Rˣ) : R)) = 0 := by
    rw [← AddValuation.map_mul, ← map_mul, Units.mul_inv, map_one, AddValuation.map_one]
  have h4 : v (algebraMap R K (u' : R)) ≤ 0 := by
    calc v (algebraMap R K (u' : R))
        ≤ v (algebraMap R K (u' : R)) + v (algebraMap R K ((u'⁻¹ : Rˣ) : R)) :=
          le_add_of_nonneg_right h2
      _ = 0 := h3
  exact le_antisymm h4 h1

/-- **Theorem U at a level `c`** (valuation form).  Let `v` be the `ϖ`-adic valuation: `v ϖ = 1`
and `v ≥ 0` on `R`.  With `T = 𝔗_c` over the residue field:
`v(det H) = L(c) + v(det 𝓜_c)`; `v(det H) ≥ L(c) + corank T`; and `v(det H) = L(c)` iff
`det T ≠ 0`. -/
theorem smith_ladder_corank_level {ϖ : R} (hϖ : Irreducible ϖ) (v : AddValuation K (WithTop ℤ))
    (hv1 : v (algebraMap R K ϖ) = 1) (hv2 : ∀ r : R, 0 ≤ v (algebraMap R K r)) (a : ι → ℤ)
    (c : ℤ) (P : Matrix n ι R) (Q : Matrix ι n R) (E : Matrix n n R) (H : Matrix n n K)
    (hH : H = P.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K ϖ ^ a i)
      * Q.map (algebraMap R K) + algebraMap R K ϖ ^ (c + 1) • E.map (algebraMap R K)) :
    (v H.det = ((ladder a (Fintype.card n) c : ℤ) : WithTop ℤ)
        + v (algebraMap R K (bordered ϖ a c P Q E).det)) ∧
    ((((ladder a (Fintype.card n) c
        + (corank (tie a c (P.map (IsLocalRing.residue R)) (Q.map (IsLocalRing.residue R))) : ℤ)
        : ℤ)) : WithTop ℤ) ≤ v H.det) ∧
    (v H.det = ((ladder a (Fintype.card n) c : ℤ) : WithTop ℤ)
      ↔ (tie a c (P.map (IsLocalRing.residue R)) (Q.map (IsLocalRing.residue R))).det ≠ 0) := by
  obtain ⟨h1, ⟨w, hw⟩, h3⟩ := smith_ladder_corank_integral hϖ a c P Q E H hH
  have hv : v H.det = ((ladder a (Fintype.card n) c : ℤ) : WithTop ℤ)
      + v (algebraMap R K (bordered ϖ a c P Q E).det) := by
    rw [h1, AddValuation.map_mul, AddValuation.map_mul, v_neg_one_pow, v_zpow v hv1, zero_add]
  refine ⟨hv, ?_, ?_⟩
  · rw [hw, AddValuation.map_mul, AddValuation.map_mul, v_neg_one_pow, v_zpow v hv1, zero_add]
    exact le_add_of_nonneg_right (hv2 w)
  · constructor
    · intro heq hT
      have hz : IsLocalRing.residue R (bordered ϖ a c P Q E).det = 0 := by
        rw [map_det_bordered (IsLocalRing.residue R) ((residue_ker hϖ ϖ).2 dvd_rfl) a c P Q E]
        exact hT
      obtain ⟨D', hD'⟩ := (residue_ker hϖ _).1 hz
      have h1le : (1 : WithTop ℤ) ≤ v (algebraMap R K (bordered ϖ a c P Q E).det) := by
        rw [hD', map_mul, AddValuation.map_mul, hv1]
        exact le_add_of_nonneg_right (hv2 D')
      have hle : ((ladder a (Fintype.card n) c : ℤ) : WithTop ℤ) + 1
          ≤ ((ladder a (Fintype.card n) c : ℤ) : WithTop ℤ)
            + v (algebraMap R K (bordered ϖ a c P Q E).det) := add_le_add le_rfl h1le
      have hlt : ((ladder a (Fintype.card n) c : ℤ) : WithTop ℤ)
          < ((ladder a (Fintype.card n) c : ℤ) : WithTop ℤ) + 1 := by
        rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_lt_coe]
        omega
      rw [hv] at heq
      exact lt_irrefl _ (lt_of_lt_of_le hlt (hle.trans heq.le))
    · intro hT
      have hu := (h3.1 hT)
      rw [hv, v_unit v hv2 hu, add_zero]

end Val

/-! ### The headline -/

section Headline

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **Theorem U (`smith_ladder_corank`).**  Let `R` be a DVR with uniformiser `ϖ`, `v` its valuation
(`v ϖ = 1`, `v ≥ 0` on `R`), and `H = P · diag(ϖ^{a_i}) · Q` over the fraction field (`P`, `Q`
over `R`; a sum of class forms `∑_s P_s diag(ϖ^{r_{s,j}}) Q_s` is the case `ι = Σ s, m s`,
`smith_ladder_corank_classes`).  Let `S` be a set of `n` smallest rungs.  There is a level `c`
(the `n`-th smallest rung) at which `L(c)` is the sum of the `n` smallest rungs, and there
`v(det H) = (that sum) + v(det 𝓜_c) ≥ (that sum) + corank 𝔗_c`, with equality in
`v(det H) ≥ (that sum)` iff `det 𝔗_c ≠ 0`.  No hypothesis on `H`. -/
theorem smith_ladder_corank {ϖ : R} (hϖ : Irreducible ϖ) (v : AddValuation K (WithTop ℤ))
    (hv1 : v (algebraMap R K ϖ) = 1) (hv2 : ∀ r : R, 0 ≤ v (algebraMap R K r)) (a : ι → ℤ)
    (P : Matrix n ι R) (Q : Matrix ι n R) (H : Matrix n n K)
    (hH : H = P.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K ϖ ^ a i)
      * Q.map (algebraMap R K))
    (S : Finset ι) (hSc : S.card = Fintype.card n)
    (hS : ∀ T : Finset ι, T.card = S.card → ∑ i ∈ S, a i ≤ ∑ i ∈ T, a i) :
    ∃ c : ℤ, ladder a (Fintype.card n) c = ∑ i ∈ S, a i ∧
      (v H.det = ((∑ i ∈ S, a i : ℤ) : WithTop ℤ)
        + v (algebraMap R K (bordered ϖ a c P Q 0).det)) ∧
      ((((∑ i ∈ S, a i)
        + (corank (tie a c (P.map (IsLocalRing.residue R)) (Q.map (IsLocalRing.residue R))) : ℤ)
        : ℤ) : WithTop ℤ) ≤ v H.det) ∧
      (v H.det = ((∑ i ∈ S, a i : ℤ) : WithTop ℤ)
        ↔ (tie a c (P.map (IsLocalRing.residue R)) (Q.map (IsLocalRing.residue R))).det ≠ 0) := by
  obtain ⟨c, hc⟩ := exists_ladder_eq a S hS
  rw [hSc] at hc
  have hH' : H = P.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K ϖ ^ a i)
      * Q.map (algebraMap R K) + algebraMap R K ϖ ^ (c + 1) • (0 : Matrix n n R).map
        (algebraMap R K) := by
    rw [hH]; simp
  obtain ⟨h1, h2, h3⟩ := smith_ladder_corank_level hϖ v hv1 hv2 a c P Q 0 H hH'
  rw [hc] at h1 h2 h3
  exact ⟨c, hc, h1, h2, h3⟩

/-- **Theorem U for class sums.**  `H = ∑_s P_s · diag(ϖ^{r_{s,j}}) · Q_s`; the rungs are the
union of the class rungs (`ι = Σ s, m s`). -/
theorem smith_ladder_corank_classes {ϖ : R} (hϖ : Irreducible ϖ) (v : AddValuation K (WithTop ℤ))
    (hv1 : v (algebraMap R K ϖ) = 1) (hv2 : ∀ r : R, 0 ≤ v (algebraMap R K r))
    {s : Type*} {m : s → Type*} [Fintype s] [DecidableEq s] [∀ t, Fintype (m t)]
    [∀ t, DecidableEq (m t)] (r : ∀ t, m t → ℤ) (Pc : ∀ t, Matrix n (m t) R)
    (Qc : ∀ t, Matrix (m t) n R) (H : Matrix n n K)
    (hH : H = ∑ t, (Pc t).map (algebraMap R K)
      * Matrix.diagonal (fun i => algebraMap R K ϖ ^ r t i) * (Qc t).map (algebraMap R K))
    (S : Finset (Σ t, m t)) (hSc : S.card = Fintype.card n)
    (hS : ∀ T : Finset (Σ t, m t), T.card = S.card →
      ∑ x ∈ S, r x.1 x.2 ≤ ∑ x ∈ T, r x.1 x.2) :
    ∃ c : ℤ, ladder (fun x : Σ t, m t => r x.1 x.2) (Fintype.card n) c
        = ∑ x ∈ S, r x.1 x.2 ∧
      (v H.det = ((∑ x ∈ S, r x.1 x.2 : ℤ) : WithTop ℤ)
        + v (algebraMap R K (bordered ϖ (fun x : Σ t, m t => r x.1 x.2) c (stackP Pc)
            (stackQ Qc) 0).det)) ∧
      ((((∑ x ∈ S, r x.1 x.2)
        + (corank (tie (fun x : Σ t, m t => r x.1 x.2) c ((stackP Pc).map (IsLocalRing.residue R))
            ((stackQ Qc).map (IsLocalRing.residue R))) : ℤ) : ℤ) : WithTop ℤ) ≤ v H.det) ∧
      (v H.det = ((∑ x ∈ S, r x.1 x.2 : ℤ) : WithTop ℤ)
        ↔ (tie (fun x : Σ t, m t => r x.1 x.2) c ((stackP Pc).map (IsLocalRing.residue R))
            ((stackQ Qc).map (IsLocalRing.residue R))).det ≠ 0) := by
  have hH' : H = (stackP Pc).map (algebraMap R K)
      * Matrix.diagonal (fun x : Σ t, m t => algebraMap R K ϖ ^ r x.1 x.2)
      * (stackQ Qc).map (algebraMap R K) := by
    rw [hH, map_stackP, map_stackQ]
    exact (stack_mul (fun t => (Pc t).map (algebraMap R K)) (fun t => (Qc t).map (algebraMap R K))
      (fun t i => algebraMap R K ϖ ^ r t i)).symm
  exact smith_ladder_corank hϖ v hv1 hv2 (fun x : Σ t, m t => r x.1 x.2) (stackP Pc)
    (stackQ Qc) H hH' S hSc hS

end Headline

end CatalanCore.Uniform.Content.Generic
