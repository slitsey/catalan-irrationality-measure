module

public import CatalanCore.Uniform.Content.Generic.UR.MinorRel
public import CatalanCore.Uniform.Content.Generic.TheoremU
public import CatalanCore.Uniform.Content.Generic.TieCorank
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

/-!
# WF (ledger C42, R3 of Theorem UR): cut, ladder, level-set term

* §1 Cut and ladder.  For a rung family `a : ι → ℤ` supported on `Sup` (the pooled rungs of all classes,
  the `∞` slots included as one more class), `N(v) = #{i ∈ Sup : a i ≤ v}`, `S(v)` the sum, the cut is
  `c = min{v : N(v) ≥ H}` (`IsCut`) and the ladder is `S(c-1) + (H - N(c-1)) c` (`ladderVal`).
  `ladder_isMin`: it is the sum of the `H` smallest rungs.  `det_ge_ladder`: it bounds `v (det)`
  (through `MinorRelOn.det_ge`); `pooled_det_ge_ladder`: for a sum of class matrices
  (`MinorRelOn.finsum`).  `det_ge_ladder_corank`: with a factorisation, `v(det) ≥ ladder + corank 𝔗_c`
  at any level, in particular at the cut (`smith_ladder_corank_level`).
* §2 Level sets: `resHankel`, the residue Hankel matrix of `Ξ` on `F[t]/q`; `corank_resHankel_ge_level`
  (Theorem L(1) of [THRG] = [CT] Thm 2.8, lower bound): a level set of size `n_j` gives corank
  `≥ n_j - max(n - d + β, d + α)`; `corank_resHankel_ge_W` with `W` the largest level set.
* §3 The join rule of the level sets as a closed predicate on `(ν, ℓ, doubled)`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-! ### 1. Cut and ladder -/

section Cut

variable {ι : Type*} [DecidableEq ι] (a : ι → ℤ) (Sup : Finset ι)

/-- `N(v)`: the number of pooled rungs `≤ v`. -/
def cntLE (v : ℤ) : ℕ := (Sup.filter fun i => a i ≤ v).card

/-- `S(v)`: the sum of the pooled rungs `≤ v`. -/
def sumLE (v : ℤ) : ℤ := ∑ i ∈ Sup.filter (fun i => a i ≤ v), a i

/-- `c = min{v : N(v) ≥ H}`. -/
def IsCut (H : ℕ) (c : ℤ) : Prop := H ≤ cntLE a Sup c ∧ ∀ v < c, cntLE a Sup v < H

/-- The ladder `S(c-1) + (H - N(c-1)) c`. -/
def ladderVal (H : ℕ) (c : ℤ) : ℤ := sumLE a Sup (c - 1) + ((H : ℤ) - cntLE a Sup (c - 1)) * c

lemma cntLE_pred (c : ℤ) : cntLE a Sup (c - 1) = (Sup.filter fun i => a i < c).card := by
  unfold cntLE
  congr 1
  apply Finset.filter_congr
  intro i _
  omega

lemma sumLE_pred (c : ℤ) : sumLE a Sup (c - 1) = ∑ i ∈ Sup.filter (fun i => a i < c), a i := by
  unfold sumLE
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro i _
  omega

/-- The ladder is `H c - Σ_i (c - a_i)₊` (the function `L(c)` of Theorem U), for every `c`. -/
lemma ladderVal_eq (H : ℕ) (c : ℤ) :
    ladderVal a Sup H c = (H : ℤ) * c - ∑ i ∈ Sup, max (c - a i) 0 := by
  have h1 : ∑ i ∈ Sup, max (c - a i) 0 = ∑ i ∈ Sup.filter (fun i => a i < c), (c - a i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a i < c
    · rw [if_pos h]; exact max_eq_left (by omega)
    · rw [if_neg h]; exact max_eq_right (by omega)
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ladderVal, cntLE_pred,
    sumLE_pred]
  ring

/-- Every `H`-subset of the support has rung sum at least `ladderVal` at any level. -/
lemma ladderVal_le_sum (H : ℕ) (c : ℤ) (T : Finset ι) (hT : T ⊆ Sup) (hc : T.card = H) :
    ladderVal a Sup H c ≤ ∑ i ∈ T, a i := by
  rw [ladderVal_eq]
  have h1 : ∑ i ∈ T, max (c - a i) 0 ≤ ∑ i ∈ Sup, max (c - a i) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (fun i _ _ => le_max_right _ _)
  have h2 : ∑ i ∈ T, (c - a i) ≤ ∑ i ∈ T, max (c - a i) 0 :=
    Finset.sum_le_sum fun i _ => le_max_left _ _
  have h3 : ∑ i ∈ T, (c - a i) = (H : ℤ) * c - ∑ i ∈ T, a i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul]
  linarith

/-- The cut exists for `0 < H ≤ |Sup|`. -/
lemma exists_cut (H : ℕ) (hH : 0 < H) (hHS : H ≤ Sup.card) : ∃ c, IsCut a Sup H c := by
  set B : ℤ := ∑ i ∈ Sup, |a i| with hB
  have hbd : ∀ i ∈ Sup, |a i| ≤ B := fun i hi =>
    Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) hi
  have hbound : ∃ b : ℤ, ∀ z : ℤ, H ≤ cntLE a Sup z → b ≤ z := by
    refine ⟨-B - 1, ?_⟩
    intro z hz
    by_contra hlt
    push_neg at hlt
    have h0 : cntLE a Sup z = 0 := by
      unfold cntLE
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      have h1 := hbd i hi
      have h2 := neg_abs_le (a i)
      omega
    omega
  have hex : ∃ z : ℤ, H ≤ cntLE a Sup z := by
    refine ⟨B, ?_⟩
    have : cntLE a Sup B = Sup.card := by
      unfold cntLE
      rw [Finset.filter_true_of_mem]
      intro i hi
      have h1 := hbd i hi
      have h2 := le_abs_self (a i)
      omega
    omega
  obtain ⟨c, hc, hmin⟩ := Int.exists_least_of_bdd hbound hex
  refine ⟨c, hc, fun v hv => ?_⟩
  by_contra h
  have := hmin v (not_lt.1 h)
  omega

/-- **The ladder is the sum of the `H` smallest pooled rungs.**  At the cut there is an
`H`-subset of the support with rung sum `ladderVal`, and every `H`-subset has rung sum at least that. -/
theorem ladder_isMin (H : ℕ) (c : ℤ) (hc : IsCut a Sup H c) :
    ∃ S ⊆ Sup, S.card = H ∧ ∑ i ∈ S, a i = ladderVal a Sup H c ∧
      ∀ T ⊆ Sup, T.card = H → ∑ i ∈ S, a i ≤ ∑ i ∈ T, a i := by
  have hlt : cntLE a Sup (c - 1) < H := hc.2 (c - 1) (by omega)
  have hge : H ≤ cntLE a Sup c := hc.1
  set A := Sup.filter (fun i => a i < c) with hA
  set E := Sup.filter (fun i => a i = c) with hE
  have hAc : A.card = cntLE a Sup (c - 1) := (cntLE_pred a Sup c).symm
  have hsplit : cntLE a Sup c = A.card + E.card := by
    unfold cntLE
    have : Sup.filter (fun i => a i ≤ c) = A ∪ E := by
      ext i
      simp only [hA, hE, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h2 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.le⟩
        · exact ⟨h1, h2.le⟩
    rw [this, Finset.card_union_of_disjoint]
    rw [hA, hE, Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  obtain ⟨B, hBE, hBc⟩ := Finset.exists_subset_card_eq (s := E) (n := H - A.card) (by omega)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := (Finset.mem_filter.1 hiA).2
    have h2 := (Finset.mem_filter.1 (hBE hiB)).2
    omega
  have hBsum : ∑ i ∈ B, a i = ∑ i ∈ B, c := Finset.sum_congr rfl fun i hi =>
    (Finset.mem_filter.1 (hBE hi)).2
  have hval : ∑ i ∈ A ∪ B, a i = ladderVal a Sup H c := by
    rw [Finset.sum_union hdisj, ladderVal, sumLE_pred, ← hA, hBsum, Finset.sum_const, hBc, ← hAc,
      nsmul_eq_mul]
    have : ((H - A.card : ℕ) : ℤ) = (H : ℤ) - A.card := by omega
    rw [this]
  refine ⟨A ∪ B, ?_, ?_, hval, ?_⟩
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact (Finset.mem_filter.1 h).1
    · exact (Finset.mem_filter.1 (hBE h)).1
  · rw [Finset.card_union_of_disjoint hdisj, hBc]; omega
  · intro T hT hTc
    rw [hval]
    exact ladderVal_le_sum a Sup H c T hT hTc

/-- **The ladder bounds the determinant.**  For a matrix with the rung relation on the support. -/
theorem det_ge_ladder {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {m : Type*} [Fintype m]
    [DecidableEq m] {M : Matrix m m K} (hM : MinorRelOn v (fun i => i ∈ Sup) a M) {c : ℤ}
    (hc : IsCut a Sup (Fintype.card m) c) :
    ((ladderVal a Sup (Fintype.card m) c : ℤ) : WithTop ℤ) ≤ v M.det := by
  obtain ⟨S, hS, hSc, hSv, hSmin⟩ := ladder_isMin a Sup _ c hc
  rw [← hSv]
  exact hM.det_ge S hSc (fun T hT hTc => hSmin T (fun i hi => hT i hi) (by rw [hTc, hSc]))

/-- **Pooling.**  A sum of class matrices with the rung relation on pairwise disjoint class supports
`P t` (the `∞` class is one more `t`, its slots in `Sup`) satisfies the ladder bound on the union of
the supports. -/
theorem pooled_det_ge_ladder {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {m s : Type*}
    [Fintype m] [DecidableEq m] [DecidableEq s] (P : s → ι → Prop)
    (hP : ∀ t t', t ≠ t' → ∀ i, P t i → ¬ P t' i) (Hc : s → Matrix m m K) (u : Finset s)
    (h : ∀ t ∈ u, MinorRelOn v (P t) a (Hc t)) (hSup : ∀ i, i ∈ Sup ↔ ∃ t ∈ u, P t i) {c : ℤ}
    (hc : IsCut a Sup (Fintype.card m) c) :
    ((ladderVal a Sup (Fintype.card m) c : ℤ) : WithTop ℤ) ≤ v (∑ t ∈ u, Hc t).det := by
  have := MinorRelOn.finsum a P hP Hc u h
  exact det_ge_ladder a Sup (this.weaken (fun i hi => (hSup i).2 hi)) hc

end Cut

/-- `ladder` of Theorem U is `ladderVal` for the full support. -/
lemma ladder_eq_ladderVal {ι : Type*} [DecidableEq ι] [Fintype ι] (a : ι → ℤ) (H : ℕ) (c : ℤ) :
    ladder a H c = ladderVal a Finset.univ H c := by
  rw [ladderVal_eq]; rfl

/-- **Cut ladder plus corank (Theorem U at a level `c`, in particular at the cut).**  With a
factorisation `H = P diag(ϖ^a) Q`, `v(det H) ≥ ladderVal + corank 𝔗_c`. -/
theorem det_ge_ladder_corank {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {ϖ : R} (hϖ : Irreducible ϖ) (v : AddValuation K (WithTop ℤ))
    (hv1 : v (algebraMap R K ϖ) = 1) (hv2 : ∀ r : R, 0 ≤ v (algebraMap R K r)) (a : ι → ℤ)
    (P : Matrix n ι R) (Q : Matrix ι n R) (H : Matrix n n K)
    (hH : H = P.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K ϖ ^ a i)
      * Q.map (algebraMap R K)) (c : ℤ) :
    ((ladderVal a Finset.univ (Fintype.card n) c
        + (corank (tie a c (P.map (IsLocalRing.residue R)) (Q.map (IsLocalRing.residue R))) : ℤ)
        : ℤ) : WithTop ℤ) ≤ v H.det := by
  have hH' : H = P.map (algebraMap R K) * Matrix.diagonal (fun i => algebraMap R K ϖ ^ a i)
      * Q.map (algebraMap R K) + algebraMap R K ϖ ^ (c + 1) • (0 : Matrix n n R).map
        (algebraMap R K) := by
    rw [hH]; simp
  obtain ⟨_, h2, _⟩ := smith_ladder_corank_level hϖ v hv1 hv2 a c P Q 0 H hH'
  rwa [ladder_eq_ladderVal] at h2

/-! ### 2. The level-set term -/

section Residue

open Polynomial

variable {F : Type*} [Field F]

/-- The `d × d` residue Hankel matrix of `Ξ` on `F[t]/q` (`q` monic of degree `n`): the matrix of
`B_{Ξ,d}(u, u') = Σ_s Res_{t = s}(Ξ u u' dt / q)` on `F[t]_{<d}` in the monomial basis, i.e. the Hankel
matrix of the Laurent coefficients of `Ξ̂/q` at `∞`. -/
noncomputable def resHankel (q Ξ : F[X]) (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j => ((Ξ * X ^ ((i : ℕ) + j)) %ₘ q).coeff (q.natDegree - 1)

lemma corank_eq_finrank_ker {d : ℕ} (M : Matrix (Fin d) (Fin d) F) :
    corank M = Module.finrank F (LinearMap.ker M.mulVecLin) := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hr : M.rank = Module.finrank F (LinearMap.range M.mulVecLin) :=
    (Matrix.finrank_range_mulVecLin _).symm
  unfold corank
  simp only [Fintype.card_fin] at h ⊢
  omega

/-- **Theorem L(1) ([THRG], [CT] Thm 2.8; lower bound).**  Let `q` be monic of degree `n`, `q₁ ∣ q`
of degree `n₁` (a level set), `Ξ B₀ ≡ c A₀ (mod q₁)` (that is, `Ξ ≡ c A₀/B₀` on the level set),
`deg A₀ ≤ α`, `deg B₀ ≤ β`, `B₀ ≠ 0`.  Then the `d × d` residue Hankel of `Ξ` has corank at least
`n₁ - max(n - d + β, d + α)`. -/
theorem corank_resHankel_ge_level (q Ξ q₁ A₀ B₀ : F[X]) (hq : q.Monic) (c : F) (hq1 : q₁ ∣ q)
    (hB : B₀ ≠ 0) (hlev : q₁ ∣ Ξ * B₀ - C c * A₀) (α β d : ℕ) (hA : A₀.natDegree ≤ α)
    (hBd : B₀.natDegree ≤ β) :
    (q₁.natDegree : ℤ) - max ((q.natDegree : ℤ) - d + β) ((d : ℤ) + α)
      ≤ (corank (resHankel q Ξ d) : ℤ) := by
  obtain ⟨q', hqq⟩ := hq1
  have hq0 : q ≠ 0 := hq.ne_zero
  have hq1ne : q₁ ≠ 0 := fun h => hq0 (by rw [hqq, h, zero_mul])
  have hq'ne : q' ≠ 0 := fun h => hq0 (by rw [hqq, h, mul_zero])
  have hdeg : q.natDegree = q₁.natDegree + q'.natDegree := by
    rw [hqq, natDegree_mul hq1ne hq'ne]
  by_cases hs : (q₁.natDegree : ℤ) - max ((q.natDegree : ℤ) - d + β) ((d : ℤ) + α) ≤ 0
  · have : (0 : ℤ) ≤ corank (resHankel q Ξ d) := by positivity
    omega
  push_neg at hs
  obtain ⟨s, hs'⟩ : ∃ s : ℕ,
      (s : ℤ) = (q₁.natDegree : ℤ) - max ((q.natDegree : ℤ) - d + β) ((d : ℤ) + α) :=
    ⟨((q₁.natDegree : ℤ) - max ((q.natDegree : ℤ) - d + β) ((d : ℤ) + α)).toNat, by omega⟩
  rw [← hs']
  have e1 := le_max_left ((q.natDegree : ℤ) - d + β) ((d : ℤ) + α)
  have e2 := le_max_right ((q.natDegree : ℤ) - d + β) ((d : ℤ) + α)
  have ar1 : s + q'.natDegree + β ≤ d := by omega
  have ar2 : s + q'.natDegree + α + d ≤ q.natDegree := by omega
  have hs0 : 0 < s := by omega
  set u0 : F[X] := q' * B₀ with hu0
  set r0 : F[X] := C c * q' * A₀ with hr0
  have hu0ne : u0 ≠ 0 := mul_ne_zero hq'ne hB
  have hdu0 : u0.natDegree ≤ q'.natDegree + β := by
    calc u0.natDegree ≤ q'.natDegree + B₀.natDegree := natDegree_mul_le
      _ ≤ _ := by omega
  have hdr0 : r0.natDegree ≤ q'.natDegree + α := by
    have h1 : r0.natDegree ≤ (C c * q').natDegree + A₀.natDegree := natDegree_mul_le
    have h2 := natDegree_C_mul_le c q'
    omega
  have hdiv : q ∣ Ξ * u0 - r0 := by
    have : Ξ * u0 - r0 = q' * (Ξ * B₀ - C c * A₀) := by
      rw [hu0, hr0]; ring
    rw [this, hqq, mul_comm q₁ q']
    exact mul_dvd_mul_left q' hlev
  let φ : F[X] →ₗ[F] (Fin d → F) :=
    LinearMap.pi fun i : Fin d => (Polynomial.lcoeff F (i : ℕ)).comp (LinearMap.mulRight F u0)
  have hφ : ∀ x, φ x = fun i : Fin d => (x * u0).coeff i := fun x => rfl
  have hxs : ∀ x ∈ degreeLT F s, x.natDegree < s := by
    intro x hx
    rcases eq_or_ne x 0 with h | h
    · rw [h]; simpa using hs0
    · exact (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.1 hx)
  have hwd : ∀ x ∈ degreeLT F s, (x * u0).natDegree < d := by
    intro x hx
    have h1 := natDegree_mul_le (p := x) (q := u0)
    have h2 := hxs x hx
    omega
  have hker : ∀ x ∈ degreeLT F s, φ x ∈ LinearMap.ker (resHankel q Ξ d).mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    set w := x * u0 with hw
    have hwd' := hwd x hx
    -- the functional Ψ(f) = coeff_{n-1} ((Ξ X^i f) mod q)
    let Ψ : F[X] →ₗ[F] F :=
      (Polynomial.lcoeff F (q.natDegree - 1)).comp
        ((modByMonicHom q).comp (LinearMap.mulLeft F (Ξ * X ^ (i : ℕ))))
    have hΨ : ∀ f, Ψ f = ((Ξ * X ^ (i : ℕ) * f) %ₘ q).coeff (q.natDegree - 1) := fun f => rfl
    have hwsum : w = ∑ j ∈ Finset.range d, w.coeff j • (X : F[X]) ^ j := by
      conv_lhs => rw [as_sum_range_C_mul_X_pow' w hwd']
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_eq_C_mul]
    have h1 : Ψ w = ((resHankel q Ξ d).mulVec (φ x)) i := by
      rw [hwsum, map_sum]
      simp only [map_smul, Matrix.mulVec, dotProduct, hφ, smul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range (fun j => w.coeff j * Ψ (X ^ j)) d]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm, hΨ]
      simp only [resHankel, Matrix.of_apply]
      rw [mul_assoc, ← pow_add]
    rw [← h1, hΨ]
    -- reduce to the polynomial `X^i x r0` of degree ≤ n - 2
    have hmod : (Ξ * X ^ (i : ℕ) * w) %ₘ q = (X ^ (i : ℕ) * x * r0) %ₘ q := by
      apply modByMonic_eq_of_dvd_sub hq
      have : Ξ * X ^ (i : ℕ) * w - X ^ (i : ℕ) * x * r0 = (X ^ (i : ℕ) * x) * (Ξ * u0 - r0) := by
        rw [hw]; ring
      rw [this]
      exact Dvd.dvd.mul_left hdiv _
    rw [hmod]
    have hdg : (X ^ (i : ℕ) * x * r0).natDegree + 2 ≤ q.natDegree := by
      have a1 : (X ^ (i : ℕ) * x * r0).natDegree
          ≤ (X ^ (i : ℕ) * x).natDegree + r0.natDegree := natDegree_mul_le
      have a2 : (X ^ (i : ℕ) * x).natDegree ≤ (X ^ (i : ℕ) : F[X]).natDegree + x.natDegree :=
        natDegree_mul_le
      have a3 : ((X : F[X]) ^ (i : ℕ)).natDegree = i := natDegree_X_pow _
      have a4 := hxs x hx
      have a5 := i.isLt
      omega
    have hself : (X ^ (i : ℕ) * x * r0) %ₘ q = X ^ (i : ℕ) * x * r0 := by
      rw [modByMonic_eq_self_iff hq]
      apply degree_lt_degree
      omega
    rw [hself]
    apply coeff_eq_zero_of_natDegree_lt
    omega
  have hinj : Function.Injective
      ((φ.domRestrict (degreeLT F s)).codRestrict (LinearMap.ker (resHankel q Ξ d).mulVecLin)
        (fun x => hker x.1 x.2)) := by
    intro x y hxy
    have h1 : φ x.1 = φ y.1 := congrArg Subtype.val hxy
    have h2 : φ (x.1 - y.1) = 0 := by rw [map_sub, h1, sub_self]
    have hxy' : x.1 - y.1 ∈ degreeLT F s := Submodule.sub_mem _ x.2 y.2
    have hw0 : (x.1 - y.1) * u0 = 0 := by
      refine Polynomial.ext (fun j => ?_)
      by_cases hj : j < d
      · have := congrFun h2 ⟨j, hj⟩
        simpa [hφ] using this
      · rw [coeff_zero]
        apply coeff_eq_zero_of_natDegree_lt
        have := hwd _ hxy'
        omega
    rcases mul_eq_zero.1 hw0 with h | h
    · exact Subtype.ext (sub_eq_zero.1 h)
    · exact absurd h hu0ne
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  have hdl : Module.finrank F (degreeLT F s) = s := by
    rw [(degreeLTEquiv F s).finrank_eq, Module.finrank_fin_fun]
  rw [hdl] at hfin
  rw [corank_eq_finrank_ker]
  exact_mod_cast hfin

/-- **Theorem L(1) with the largest level set.**  For level sets `q_j ∣ q` (`j ∈ Js`) with
`Ξ B₀ ≡ c_j A₀ (mod q_j)`, the corank of the residue Hankel is at least `W - max(n - d + β, d + α)`,
`W` the largest level set (`W = 0`, the structured case of distinct class constants, gives the
trivial bound). -/
theorem corank_resHankel_ge_W {J : Type*} (q Ξ A₀ B₀ : F[X]) (hq : q.Monic) (Js : Finset J)
    (qj : J → F[X]) (cj : J → F) (hdvd : ∀ j ∈ Js, qj j ∣ q) (hB : B₀ ≠ 0)
    (hlev : ∀ j ∈ Js, qj j ∣ Ξ * B₀ - C (cj j) * A₀) (α β d : ℕ) (hA : A₀.natDegree ≤ α)
    (hBd : B₀.natDegree ≤ β) :
    ((Js.sup fun j => (qj j).natDegree : ℕ) : ℤ) - max ((q.natDegree : ℤ) - d + β) ((d : ℤ) + α)
      ≤ (corank (resHankel q Ξ d) : ℤ) := by
  rcases Js.eq_empty_or_nonempty with rfl | hne
  · have h0 : (0 : ℤ) ≤ corank (resHankel q Ξ d) := by positivity
    have h1 := le_max_right ((q.natDegree : ℤ) - d + β) ((d : ℤ) + α)
    simp only [Finset.sup_empty, bot_eq_zero]
    push_cast
    omega
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup Js hne (fun j => (qj j).natDegree)
    rw [hjeq]
    exact corank_resHankel_ge_level q Ξ (qj j) A₀ B₀ hq (cj j) (hdvd j hj) hB (hlev j hj) α β d hA hBd

end Residue

/-! ### 3. The join rule on tie types -/

/-- A tie type at the cut: `(ν, ℓ)` and whether the class is doubled. -/
structure TieType where
  ν : ℕ
  ℓ : ℕ
  doubled : Bool
  deriving DecidableEq

/-- The closed rule `non-doubled (ν, ℓ) ∼ doubled (ν, ℓ ± 1)` (U5′; [THRG] TN Prop 3.3). -/
def TieType.Joined (t t' : TieType) : Prop :=
  t.ν = t'.ν ∧ t.doubled ≠ t'.doubled ∧ (t'.ℓ = t.ℓ + 1 ∨ t.ℓ = t'.ℓ + 1)

lemma TieType.Joined.symm {t t' : TieType} (h : t.Joined t') : t'.Joined t :=
  ⟨h.1.symm, fun e => h.2.1 e.symm, h.2.2.symm⟩

/-- Level sets are the classes of the equivalence generated by the join rule. -/
def TieType.Level (t t' : TieType) : Prop := Relation.EqvGen TieType.Joined t t'

end CatalanCore.Uniform.Content.Generic.UR
