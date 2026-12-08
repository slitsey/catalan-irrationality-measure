module

public import CatalanCore.Uniform.Content.Generic.UR.PointForm
public import CatalanCore.Uniform.Content.Generic.UR.LocalForm
public import CatalanCore.Uniform.Content.Generic.UR.InfForm
public import CatalanCore.Uniform.Content.Generic.UR.FamilyForm
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFormRefl
public import CatalanCore.Uniform.Content.Generic.UR.LocalFormGamma
public import CatalanCore.Uniform.Content.Generic.UR.Shift
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Representations generated from the point form (ledger entry C01, Lemmas G-a, G-b, G-c)

Formal counterpart of `N9-CONTENT-UNIVERSAL-SCHEMA-2026-11-24` §6.  A representation `g : 𝒫 ↦ (𝒫′, r_g)` has
`Q = r_g · Q_{𝒫′}` coefficient by coefficient.  The equation is stated between the **formal** construction
forms (free constants as indeterminates, so coefficientwise equality is equality of forms and needs no
independence hypothesis), for the three operation types:

* **G-a(1)** permutations of Gamma points / Gamma runs: the form depends on the Gamma data only through the
  multiset of runs (`famConf_perm`, `constructionForm_perm`, `datumPermA_w`, `gammaForm_permA`); the scalar is the
  ratio of the factorial normalisers (`rep_scalar`).  G-a(2) (Thomae/Bailey moves) is ledger entry C50.
  G-a(3) (finiteness of the orbit) is in `UR/RepresentationsOrbit`.
* **G-b** rearrangements of sums: shift `t ↦ t + s` (`pointFormG_shift`, `hankel_det_taylor`; twisted
  coefficients scale by a power of `z`, `hankel_det_smul`), reflection (`hankel_det_reflect`), coset splitting
  (`sum_range_mul_split`).
* **G-c** sub-quantities: finiteness of the candidate family (`card_candidates`), affine values
  (`subValue_affine`), the best member (`exists_best`).
* **The maximum** (Theorem UR (2)): `val_ge_of_rep`, `val_ge_sup`, `det_val_ge_sup`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Polynomial
open scoped Matrix

noncomputable section

/-! ### The maximum over representations (Theorem UR (2)) -/

section Max

variable {K : Type*} [Field K]

/-- `x = r^e · y` and `v y ≥ c` give `v x ≥ e · v r + c`. -/
theorem val_ge_of_rep (v : AddValuation K (WithTop ℤ)) {x y r : K} {e : ℕ} {c : ℤ}
    (h : x = r ^ e * y) (hy : ((c : ℤ) : WithTop ℤ) ≤ v y) :
    e • v r + ((c : ℤ) : WithTop ℤ) ≤ v x := by
  subst h
  rw [AddValuation.map_mul, AddValuation.map_pow]
  exact add_le_add le_rfl hy

/-- **The representation maximum**: if `x = r_g^{e_g} · y_g` and `v y_g ≥ c_g` for every `g` of a finite
nonempty family, then `v x ≥ max_g (e_g · v r_g + c_g)`. -/
theorem val_ge_sup (v : AddValuation K (WithTop ℤ)) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {x : K}
    (r : ι → K) (e : ι → ℕ) (y : ι → K) (c : ι → ℤ)
    (hrep : ∀ g ∈ s, x = r g ^ e g * y g) (hy : ∀ g ∈ s, ((c g : ℤ) : WithTop ℤ) ≤ v (y g)) :
    s.sup' hs (fun g => e g • v (r g) + ((c g : ℤ) : WithTop ℤ)) ≤ v x :=
  Finset.sup'_le hs _ fun g hg => val_ge_of_rep v (hrep g hg) (hy g hg)

/-- `gramG (r • L) Φ = r • gramG L Φ`. -/
lemma gramG_smul (r : K) (L : Germs K →ₗ[K] K) {h : ℕ} (Φ : Fin h → Fin h → Germs K) :
    gramG (r • L) Φ = r • gramG L Φ := by
  ext a b
  simp [gramG]

lemma hankelMat_smul (r : K) (L : PolyForm K) (h : ℕ) : hankelMat (r • L) h = r • hankelMat L h := by
  ext a b
  simp [hankelMat]

/-- The determinant scales by `r^h` (A1: for `H > 1` the scalar is the determinant scalar `r_g^h`). -/
theorem hankel_det_smul (r : K) (L : PolyForm K) (h : ℕ) :
    (hankelMat (r • L) h).det = r ^ h * (hankelMat L h).det := by
  rw [hankelMat_smul, Matrix.det_smul, Fintype.card_fin]

theorem gramG_det_smul (r : K) (L : Germs K →ₗ[K] K) {h : ℕ} (Φ : Fin h → Fin h → Germs K) :
    (gramG (r • L) Φ).det = r ^ h * (gramG L Φ).det := by
  rw [gramG_smul, Matrix.det_smul, Fintype.card_fin]

/-- **The maximum for Hankel determinants**: if `ℒ = r_g • ℒ_g` for each `g` of the family and
`v det H_h(ℒ_g) ≥ c_g`, then `v det H_h(ℒ) ≥ max_g (h · v r_g + c_g)`. -/
theorem det_val_ge_sup (v : AddValuation K (WithTop ℤ)) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (L : PolyForm K) (r : ι → K) (Lg : ι → PolyForm K) (h : ℕ) (c : ι → ℤ)
    (hrep : ∀ g ∈ s, L = r g • Lg g)
    (hc : ∀ g ∈ s, ((c g : ℤ) : WithTop ℤ) ≤ v (hankelMat (Lg g) h).det) :
    s.sup' hs (fun g => h • v (r g) + ((c g : ℤ) : WithTop ℤ)) ≤ v (hankelMat L h).det :=
  val_ge_sup v s hs (r := r) (e := fun _ => h) (y := fun g => (hankelMat (Lg g) h).det) c
    (fun g hg => by rw [hrep g hg, hankel_det_smul]) hc

/-- The scalar of a permutation representation: `Q(e) = N(e) S`, `Q(σe) = N(σe) S`. -/
theorem rep_scalar {N N' S : K} (h : N' ≠ 0) : N * S = (N / N') * (N' * S) := by
  field_simp

end Max

/-! ### G-a(1): permutations of Gamma data -/

section Perm

/-- Permuting the segments (the Gamma runs) of a node family preserves the zero profile. -/
lemma zprof_perm (F : NodeFamily) {l : List Segment} (hl : l.Perm F.segments) (y : ℚ) :
    ({ F with segments := l } : NodeFamily).zprof y = F.zprof y := by
  unfold NodeFamily.zprof
  exact (hl.map _).sum_eq

lemma pprof_perm (F : NodeFamily) {l : List Segment} (hl : l.Perm F.segments) (y : ℚ) :
    ({ F with segments := l } : NodeFamily).pprof y = F.pprof y := by
  unfold NodeFamily.pprof
  exact (hl.map _).sum_eq

lemma profile_perm (F : NodeFamily) {l : List Segment} (hl : l.Perm F.segments) (y : ℚ) :
    ({ F with segments := l } : NodeFamily).profile y = F.profile y := by
  unfold NodeFamily.profile
  rw [zprof_perm F hl, pprof_perm F hl]

lemma support_perm (F : NodeFamily) {l : List Segment} (hl : l.Perm F.segments) :
    ({ F with segments := l } : NodeFamily).support = F.support := by
  ext y
  simp only [NodeFamily.support, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hl.mem_iff.mp hs, h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hl.mem_iff.mpr hs, h⟩

lemma Conf.ofFamilyPos_perm (F : NodeFamily) {l : List Segment} (hl : l.Perm F.segments) (n : ℕ) :
    Conf.ofFamilyPos ({ F with segments := l } : NodeFamily) n = Conf.ofFamilyPos F n := by
  classical
  unfold Conf.ofFamilyPos
  simp only [Conf.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ext j
    simp only [Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨s, hs, hj⟩
      exact ⟨s, hl.mem_iff.mp hs, hj⟩
    · rintro ⟨s, hs, hj⟩
      exact ⟨s, hl.mem_iff.mpr hs, hj⟩
  · funext j
    exact profile_perm F hl _
  · rfl

lemma Conf.ofFamilyRefl_perm (F : NodeFamily) {l : List Segment} (hl : l.Perm F.segments) (n : ℕ) :
    Conf.ofFamilyRefl ({ F with segments := l } : NodeFamily) n = Conf.ofFamilyRefl F n := by
  unfold Conf.ofFamilyRefl
  simp only [Conf.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Conf.ofFamilyPos_perm F hl]
  · funext a
    simp only [profile_perm F hl]
  · rfl

/-- The weight configuration of a family (one-sided or reflected). -/
def NodeFamily.famConf (F : NodeFamily) (n : ℕ) : Conf :=
  if F.reflection then Conf.ofFamilyRefl F n else Conf.ofFamily F n

lemma famConf_perm (F : NodeFamily) {l : List Segment} (hl : l.Perm F.segments) (n : ℕ) :
    ({ F with segments := l } : NodeFamily).famConf n = F.famConf n := by
  unfold NodeFamily.famConf
  by_cases hr : F.reflection = true
  · have : ({ F with segments := l } : NodeFamily).reflection = true := hr
    rw [if_pos this, if_pos hr, Conf.ofFamilyRefl_perm F hl]
  · have : ¬ ({ F with segments := l } : NodeFamily).reflection = true := hr
    rw [if_neg this, if_neg hr]
    unfold Conf.ofFamily
    rw [Conf.ofFamilyPos_perm F hl]

/-- **The formal construction form of a node family** (point part plus `ℒ_∞`), for constants `Ω`
and the infinity kind `kind`: `Σ_P ℒ_P + ℒ_∞` on polynomial test functions (API §9.5). -/
def NodeFamily.constructionForm {K : Type*} [Field K] (F : NodeFamily) (n : ℕ) (Ω : ℤ → ℕ → K)
    (kind : InfKind K) : PolyForm K :=
  PolyForm.ofGerms (pointFormG (F.famConf n) F.J Ω (F.coefZ n K)) +
    infForm kind F.J (F.k0 n) (F.famConf n)

/-- **Lemma G-a(1), form level.**  Permuting the Gamma runs of a node family does not change its
construction form: `ℒ_{σ𝒫} = ℒ_𝒫`, for every constants `Ω` and every infinity kind.  Hence
`Q(e) = (N(e)/N(σe)) · Q(σe)` with the normaliser ratio as scalar (`rep_scalar`), coefficient by coefficient. -/
theorem constructionForm_perm {K : Type*} [Field K] (F : NodeFamily) {l : List Segment}
    (hl : l.Perm F.segments) (n : ℕ) (Ω : ℤ → ℕ → K) (kind : InfKind K) :
    ({ F with segments := l } : NodeFamily).constructionForm n Ω kind = F.constructionForm n Ω kind := by
  unfold NodeFamily.constructionForm
  rw [famConf_perm F hl]
  rfl

/-- The point form with the `i`-th family's segments replaced by `l`. -/
def PointForm.permuteFamily (P : PointForm) (i : ℕ) (l : List Segment) : PointForm :=
  match P.families[i]? with
  | some F => { P with families := P.families.set i { F with segments := l } }
  | none => P

/-- The orbit representation of a permutation of the Gamma runs of the `i`-th family, with scalar `s`
(the normaliser ratio `N(e)/N(σe)`, a ratio of factorials). -/
def PointForm.permuteRep (P : PointForm) (i : ℕ) (l : List Segment) (s : ℕ → ℚ) : Representation P where
  kind := .orbit
  image := P.permuteFamily i l
  scalar := s

lemma permuteFamily_families (P : PointForm) {i : ℕ} {F : NodeFamily} (hi : P.families[i]? = some F)
    (l : List Segment) :
    (P.permuteFamily i l).families[i]? = some { F with segments := l } := by
  unfold PointForm.permuteFamily
  rw [hi]
  simp only
  rw [List.getElem?_set_self]
  exact (List.getElem?_eq_some_iff.mp hi).1

/-- **G-a(1) for a point form**: the form of the permuted family equals the form of the original, for
every scale, constants and infinity kind. -/
theorem permuteFamily_constructionForm {K : Type*} [Field K] (P : PointForm) {i : ℕ} {F : NodeFamily}
    (hi : P.families[i]? = some F) {l : List Segment} (hl : l.Perm F.segments) :
    ∃ F', (P.permuteFamily i l).families[i]? = some F' ∧
      ∀ (n : ℕ) (Ω : ℤ → ℕ → K) (kind : InfKind K), F'.constructionForm n Ω kind = F.constructionForm n Ω kind :=
  ⟨_, permuteFamily_families P hi l, fun n Ω kind => constructionForm_perm F hl n Ω kind⟩

/-! #### Gamma summands (Theorem D data) -/

open CatalanCore.Uniform.Content.Generic.TheoremD

variable {p : ℕ} [Fact p.Prime]

/-- Permute the numerator parameters of a Gamma summand datum. -/
def datumPermA (D : Datum p) (σ : Equiv.Perm (Fin D.r)) : Datum p :=
  { D with a := fun j => D.a (σ j) }

/-- Permute the denominator parameters of a Gamma summand datum. -/
def datumPermB (D : Datum p) (σ : Equiv.Perm (Fin D.r)) : Datum p :=
  { D with b := fun j => D.b (σ j) }

/-- **G-a(1), term by term**: the summand `w(k) = z^k ∏ (a_j)_k/(b_j)_k` is invariant under permutations of
the numerator parameters. -/
theorem datumPermA_w (D : Datum p) (σ : Equiv.Perm (Fin D.r)) : (datumPermA D σ).w = D.w := by
  funext k
  unfold Datum.w datumPermA
  simp only
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib,
    Equiv.prod_comp σ (fun j => ((poch (D.a j) k : ℤ_[p]) : ℚ_[p]))]

theorem datumPermB_w (D : Datum p) (σ : Equiv.Perm (Fin D.r)) : (datumPermB D σ).w = D.w := by
  funext k
  unfold Datum.w datumPermB
  simp only
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib,
    Equiv.prod_comp σ (fun j => ((poch (D.b j) k : ℤ_[p]) : ℚ_[p]))]

/-- The form of a Gamma summand is invariant under permutations of its numerator / denominator
parameters. -/
theorem gammaForm_permA (D : Datum p) (σ : Equiv.Perm (Fin D.r)) (N : ℕ) :
    gammaForm (datumPermA D σ) N = gammaForm D N := by
  unfold gammaForm
  rw [datumPermA_w]

theorem gammaForm_permB (D : Datum p) (σ : Equiv.Perm (Fin D.r)) (N : ℕ) :
    gammaForm (datumPermB D σ) N = gammaForm D N := by
  unfold gammaForm
  rw [datumPermB_w]

/-- The numerator (`side = num`) / denominator arguments of a Gamma endpoint, as a multiset of positions
with multiplicity: the data the summand depends on. -/
def GammaData.argList (D : GammaData) (side : GammaSide) : List (AffExpr × ℕ) :=
  D.gammas.filterMap fun g =>
    match g.side, side with
    | .num, .num => some (g.pos, g.mult)
    | .den, .den => some (g.pos, g.mult)
    | _, _ => none

/-- Permuting the Gamma points of an endpoint permutes its numerator and denominator argument lists
(G-a(1) at the point-form level: the summand is a product over the points). -/
theorem GammaData.argList_perm (D : GammaData) {l : List GammaPoint} (hl : l.Perm D.gammas)
    (side : GammaSide) : ({ D with gammas := l } : GammaData).argList side |>.Perm (D.argList side) := by
  unfold GammaData.argList
  exact hl.filterMap _

end Perm

/-! ### G-b: rearrangements of sums -/

section Rearrange

variable {K : Type*} [Field K]

/-- The change of basis `(X + s)^r = Σ_k C(r,k) s^{r−k} X^k` as a matrix identity for the Hankel
matrix: `H(ℒ) = U · H(ℒ ∘ taylor(−β)) · Uᵀ` with the unitriangular binomial matrix `U = Umat β`. -/
lemma hankelMat_eq_U (L : PolyForm K) (β : K) (h : ℕ) :
    hankelMat L h = Umat β h * hankelMat (L ∘ₗ Polynomial.taylor (-β)) h * (Umat β h)ᵀ := by
  ext r s
  have hT : ∀ m : ℕ, Polynomial.taylor (-β) ((Polynomial.X : Polynomial K) ^ m) =
      (Polynomial.X - Polynomial.C β) ^ m := by
    intro m
    rw [Polynomial.taylor_apply, Polynomial.pow_comp, Polynomial.X_comp, map_neg, ← sub_eq_add_neg]
  have key : (Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)) =
      ∑ k : Fin h, ∑ l : Fin h, (Umat β h r k * Umat β h s l) •
        (Polynomial.X - Polynomial.C β) ^ ((k : ℕ) + (l : ℕ)) := by
    rw [pow_add]
    conv_lhs => rw [poly_expand β r.2, poly_expand β s.2]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, ← pow_add]
  simp only [hankelMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.comp_apply]
  rw [key]
  simp only [map_sum, map_smul, smul_eq_mul, hT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma det_Umat' (β : K) (h : ℕ) : (Umat β h).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [Umat]
  · intro i j hij
    have : (i : ℕ) < (j : ℕ) := by simpa using hij
    simp [Umat, Nat.choose_eq_zero_of_lt this]

/-- **Lemma G-b(1), shift** `t ↦ t + s`: the Hankel determinant of `ℒ ∘ taylor s` equals that of `ℒ`
(`r_g = 1`; the change of basis is unitriangular).  For twisted coefficients the shifted form is
`z^{±s} · (ℒ ∘ taylor s)` and the determinant scalar is `z^{±s h}` (`hankel_det_smul`; audit R4). -/
theorem hankel_det_taylor (L : PolyForm K) (s : K) (h : ℕ) :
    (hankelMat (L ∘ₗ Polynomial.taylor s) h).det = (hankelMat L h).det := by
  have := hankelMat_eq_U L (-s) h
  rw [neg_neg] at this
  have hd := congrArg Matrix.det this
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_Umat'] at hd
  simpa using hd.symm

/-- **Lemma G-b(2), reflection** `y ↦ −y`: the Hankel determinant of `ℒ ∘ (X ↦ −X)` equals that of `ℒ`. -/
theorem hankel_det_reflect (L : PolyForm K) (h : ℕ) :
    (hankelMat (L ∘ₗ (Polynomial.aeval (Polynomial.C (-1 : K) * Polynomial.X)).toLinearMap) h).det =
      (hankelMat L h).det := by
  set D : Matrix (Fin h) (Fin h) K := Matrix.diagonal fun r : Fin h => ((-1 : K) ^ (r : ℕ)) with hD
  have hmat : hankelMat (L ∘ₗ (Polynomial.aeval (Polynomial.C (-1 : K) * Polynomial.X)).toLinearMap) h =
      D * hankelMat L h * D := by
    ext r s
    simp only [hankelMat, Matrix.of_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hD,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    have : (Polynomial.aeval (Polynomial.C (-1 : K) * Polynomial.X)) ((Polynomial.X : Polynomial K) ^
        ((r : ℕ) + (s : ℕ))) = Polynomial.C ((-1 : K) ^ ((r : ℕ) + (s : ℕ))) *
          (Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)) := by
      rw [map_pow, Polynomial.aeval_X, mul_pow, ← Polynomial.C_pow]
    rw [this, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, pow_add]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, hD, Matrix.det_diagonal]
  have : (∏ r : Fin h, ((-1 : K) ^ (r : ℕ))) * (∏ r : Fin h, ((-1 : K) ^ (r : ℕ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [← mul_pow]; simp
  calc _ = ((∏ r : Fin h, ((-1 : K) ^ (r : ℕ))) * (∏ r : Fin h, ((-1 : K) ^ (r : ℕ)))) *
        (hankelMat L h).det := by ring
    _ = _ := by rw [this, one_mul]

/-- **Lemma G-b(3), coset splitting mod `q`**: `Σ_{t < qN} f t = Σ_{c < q} Σ_{y < N} f (c + q y)`, exact. -/
theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q N : ℕ) :
    ∑ t ∈ range (q * N), f t = ∑ c ∈ range q, ∑ y ∈ range N, f (c + q * y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [add_comm]

/-! #### The shift at the level of the construction form (reuse of `UR/Shift`) -/

/-- **Lemma G-b(1) at the level of the construction form (general case)**: the Hankel determinant of the
form with start `k₀` equals that of the translated form (`r_g = 1`; `UR/Shift.fullForm_infForm_shift`
followed by `hankel_det_taylor`). -/
theorem hankel_det_fullForm_shift (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (kind : InfKind K)
    (k₀ : ℤ) (h : ℕ) :
    (hankelMat (fullForm conf J Ω c (infForm kind J k₀ conf)) h).det =
      (hankelMat (fullForm (conf.shift k₀) J (Omega.shift Ω k₀) (coefShift c k₀)
        (kind.shiftScale k₀ • infForm (kind.shift k₀) J 0 (conf.shift k₀))) h).det := by
  have hL : fullForm conf J Ω c (infForm kind J k₀ conf) =
      fullForm (conf.shift k₀) J (Omega.shift Ω k₀) (coefShift c k₀)
        (kind.shiftScale k₀ • infForm (kind.shift k₀) J 0 (conf.shift k₀)) ∘ₗ
          Polynomial.taylor (k₀ : K) :=
    LinearMap.ext fun g => fullForm_infForm_shift conf J Ω c kind k₀ g
  rw [hL, hankel_det_taylor]

/-- **Lemma G-b(1), twisted families (audit R4)**: for `c (a + k₀) = z^{k₀} c a` the shift multiplies the
form by `z^{k₀}`, so the Hankel determinant scalar is `r_g = (z^{k₀})^h`, equal to `1` only for `z^{k₀}` a
unit; `k₀ ∈ ℤ`. -/
theorem hankel_det_fullForm_twist_shift (conf : Conf) (J : ℕ) (Λ : ℕ → K) (c : ℤ → K) (z : K) (k₀ : ℤ)
    (hc : ∀ a, c (a + k₀) = z ^ k₀ * c a) (h : ℕ) :
    (hankelMat (fullForm conf J (Omega.twist c Λ) c (infForm (InfKind.twisted z) J k₀ conf)) h).det =
      (z ^ k₀) ^ h * (hankelMat (fullForm (conf.shift k₀) J (Omega.twist c Λ) c
        (infForm (InfKind.twisted z) J 0 (conf.shift k₀))) h).det := by
  have hL : fullForm conf J (Omega.twist c Λ) c (infForm (InfKind.twisted z) J k₀ conf) =
      (z ^ k₀) • (fullForm (conf.shift k₀) J (Omega.twist c Λ) c
        (infForm (InfKind.twisted z) J 0 (conf.shift k₀)) ∘ₗ Polynomial.taylor (k₀ : K)) :=
    LinearMap.ext fun g => by
      simpa using fullForm_twist_shift conf J Λ c z k₀ hc g
  rw [hL, hankel_det_smul, hankel_det_taylor]

end Rearrange

/-! ### G-c: sub-quantities -/

section SubQuantities

/-- The candidate family: the subsets `U` of the local block types (constant subbundles, tower layers,
pictures of `∞`) has at most `2^{#types}` members. -/
theorem card_candidates {τ : Type*} (types : Finset τ) : (types.powerset).card = 2 ^ types.card :=
  Finset.card_powerset types

/-- The value of the sub-certificate `U` at `x`: `Σ_{t ∈ U} w_t ρ_t(x)`, `ρ_t` the type measures. -/
def subValue {τ : Type*} (w : τ → ℚ) (ρ : τ → ℚ → ℚ) (U : Finset τ) (x : ℚ) : ℚ :=
  ∑ t ∈ U, w t * ρ t x

/-- Each candidate is an affine function of `x` when the measures are (closed rational conditions). -/
theorem subValue_affine {τ : Type*} (w : τ → ℚ) (ρ : τ → ℚ → ℚ)
    (hρ : ∀ t, ∃ a b : ℚ, ∀ x, ρ t x = a * x + b) (U : Finset τ) :
    ∃ a b : ℚ, ∀ x, subValue w ρ U x = a * x + b := by
  choose α β hαβ using hρ
  refine ⟨∑ t ∈ U, w t * α t, ∑ t ∈ U, w t * β t, fun x => ?_⟩
  calc subValue w ρ U x = ∑ t ∈ U, (w t * α t * x + w t * β t) :=
        Finset.sum_congr rfl fun t _ => by rw [hαβ]; ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]

/-- The best member exists, and is decided by comparing the (finitely many) values. -/
theorem exists_best {τ : Type*} [DecidableEq τ] (types : Finset τ) (val : Finset τ → ℚ) :
    ∃ U ∈ types.powerset, ∀ V ∈ types.powerset, val V ≤ val U :=
  Finset.exists_max_image types.powerset val ⟨∅, Finset.empty_mem_powerset _⟩

/-- A finite family of representations: at every `x` some member attains the maximum. -/
theorem exists_argmax {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (φ : ι → ℚ → ℚ) (x : ℚ) :
    ∃ g ∈ s, ∀ g' ∈ s, φ g' x ≤ φ g x :=
  Finset.exists_max_image s (fun g => φ g x) hs

end SubQuantities

end

end CatalanCore.Uniform.Content.Generic.UR
