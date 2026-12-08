module

public import CatalanCore.Uniform.Content.Generic.TheoremD.ExistenceD

@[expose] public section

/-!
# Theorem D existence: the level-1 functional `Level1Fun` (Proposition E(I), `r = 0`)

`Level1Fun.build` constructs the contiguity functional `Λ'` on `ℚ_p(Y)` for any `v` with `1 - v` a unit,
any finite set `Σ` of near poles and any constants `Z` satisfying the chain relation. `jet`, `lamTilde`
and `lamTilde_formula` ([DNJ] (1.4)) are proved here; `cont_far` is in `ExistenceFar`.
-/

open Polynomial
namespace CatalanCore.Uniform.Content.Generic.TheoremD.Existence

section Level1
variable {p : ℕ} [hp : Fact p.Prime]

open Classical in
/-- the pole positions `-σ` of the near-pole set `Σ`. -/
noncomputable def polePos (Sigma : Finset ℤ_[p]) : Finset ℤ_[p] := Sigma.image (fun σ => -σ)

open Classical in
lemma mem_polePos {Sigma : Finset ℤ_[p]} {a : ℤ_[p]} : a ∈ polePos Sigma ↔ -a ∈ Sigma := by
  simp only [polePos, Finset.mem_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩; simpa using hσ
  · intro h; exact ⟨-a, h, neg_neg a⟩

/-- the chain relation of the free constants: `Z(σ-1) j = v Z σ j + (σ-1)^{-(j+1)} · 1`
(constants `Z σ j = Λ'((Y+σ)^{-(j+1)})`, contiguity along the lattice `σ, σ-1, …`). -/
def Chain (v : ℤ_[p]) (Sigma : Finset ℤ_[p]) {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (Z : ℤ_[p] → ℕ → V) (vone : V) : Prop :=
  ∀ σ ∈ Sigma, σ - 1 ∈ Sigma → (σ : ℚ_[p]) ≠ 1 → ∀ j,
    Z (σ - 1) j = (v : ℚ_[p]) • Z σ j + (((σ : ℚ_[p]) - 1) ^ (j + 1))⁻¹ • vone

/-- **The level-1 contiguity functional** `Λ'` of Proposition E, case (I), `r = 0`: a `ℚ_p`-linear map
on all of `ℚ_p(Y)`, equal to the twisted measure `μ_v` on functions without pole on `ℤ_p`, taking the
free constants `Z σ j` on the principal parts `(Y+σ)^{-(j+1)}` (`σ ∈ Σ`), and contiguous on its domain. -/
structure Level1Fun (p : ℕ) [Fact p.Prime] (v : ℤ_[p]) (hv : IsUnit (1 - v)) (Sigma : Finset ℤ_[p])
    (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] (Z : ℤ_[p] → ℕ → V) (vone : V) where
  toLin : RatFunc ℚ_[p] →ₗ[ℚ_[p]] V
  on_reg : ∀ (f : RatFunc ℚ_[p]) (hf : f ∈ RegZ p), toLin f = muReg v hv ⟨f, hf⟩ • vone
  on_pp : ∀ σ ∈ Sigma, ∀ j, toLin (pp (-(σ : ℚ_[p])) j) = Z σ j
  contig : ∀ h ∈ DomS (polePos Sigma), Tp (v : ℚ_[p]) h ∈ DomS (polePos Sigma) →
    (∃ φ : PowerSeries ℚ_[p], coeA (RatFunc.laurent (-1) h) = (φ : LaurentSeries ℚ_[p])) →
    toLin (Tp (v : ℚ_[p]) h) = ccn (-1) 0 h • vone
  chain : Chain v Sigma Z vone

variable {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]} {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] {Z : ℤ_[p] → ℕ → V} {vone : V}

/-- **Existence** (Proposition E(I), `r = 0`): for every `v` with `1 - v` a unit, every finite set of near
poles and every family of constants satisfying the chain relation, `Λ'` exists. -/
noncomputable def Level1Fun.build (hchain : Chain v Sigma Z vone) : Level1Fun p v hv Sigma V Z vone :=
  let A := polePos Sigma
  let Zp : ℤ_[p] → ℕ → V := fun a j => Z (-a) j
  let hex := exists_ext v hv A Zp vone
  let T := Classical.choose hex
  let hT := Classical.choose_spec hex
  { toLin := T
    on_reg := fun f hf => by
      rw [hT f (regZ_mem_DomS hf), lam0_reg v hv A Zp vone hf]
    on_pp := fun σ hσ j => by
      have hm : -σ ∈ A := mem_polePos.2 (by simpa using hσ)
      have e : pp (-(σ : ℚ_[p])) j = pp (((-σ : ℤ_[p]) : ℚ_[p])) j := by push_cast; rfl
      rw [e, hT _ (pp_mem_DomS hm j), lam0_pp v hv A Zp vone hm]
      show Z (-(-σ)) j = _
      rw [neg_neg]
    contig := fun h hh hTh hreg => by
      refine contig_core v hv A Zp vone T hT ?_ h hh hTh hreg
      intro a ha ha1 hne j
      have hσ : -a ∈ Sigma := mem_polePos.1 ha
      have hσ1 : -a - 1 ∈ Sigma := by
        have := mem_polePos.1 ha1
        have e : -(a + 1) = -a - 1 := by ring
        rwa [e] at this
      have hne' : ((-a : ℤ_[p]) : ℚ_[p]) ≠ 1 := by
        intro h1; apply hne
        have : -(a : ℚ_[p]) = 1 := by simpa using h1
        linear_combination -this
      have := hchain (-a) hσ hσ1 hne' j
      have e1 : -(a + 1) = -a - 1 := by ring
      show Z (-(a + 1)) j = (v : ℚ_[p]) • Z (-a) j + _
      rw [e1, this]
      congr 3
      push_cast
      ring
    chain := hchain }

end Level1

section General3
variable {K : Type*} [Field K]

/-- `D^J` as a `K`-linear map. -/
noncomputable def ratDJ (K : Type*) [Field K] (J : ℕ) : RatFunc K →ₗ[K] RatFunc K := ratDL ^ J

lemma ratDJ_apply (J : ℕ) (f : RatFunc K) : ratDJ K J f = ratD^[J] f := by
  unfold ratDJ
  rw [pow_apply_eq_iterate]
  rfl

lemma regAt_of_expansion {a : K} {f : RatFunc K} {φ : PowerSeries K}
    (h : coeA (RatFunc.laurent a f) = (φ : LaurentSeries K)) : RegAt a f := by
  obtain ⟨N, c, hr⟩ := exists_pole a f
  have hcc : ∀ j, cc a j f = 0 := fun j => cc_of_expansion φ h j
  have hc : ∀ j, j < N → c j = 0 := fun j hj => by
    have := cc_eq_of_reg a f N c hr j
    rw [hcc j, if_pos hj] at this
    exact this.symm
  have : ∑ j ∈ Finset.range N, c j • pp a j = 0 :=
    Finset.sum_eq_zero (fun j hj => by rw [hc j (Finset.mem_range.1 hj), zero_smul])
  rw [this, sub_zero] at hr
  exact hr

lemma Tp_ratD (v : K) (f : RatFunc K) : ratD (Tp v f) = Tp v (ratD f) := by
  simp only [Tp_apply, ratD_add, ratD_laurent, ratD_mul, ratD_C]
  ring

lemma Tp_iter (v : K) (J : ℕ) (f : RatFunc K) : ratD^[J] (Tp v f) = Tp v (ratD^[J] f) := by
  induction J generalizing f with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tp_ratD, ih]


lemma pp0_mul_Xpow (a : K) (n : ℕ) :
    pp a 0 * RatFunc.X ^ n = algebraMap K[X] (RatFunc K) ((X ^ n - Polynomial.C (a ^ n)) /ₘ (X - Polynomial.C a)) +
      RatFunc.C (a ^ n) * pp a 0 := by
  have hroot : (X ^ n - Polynomial.C (a ^ n)).IsRoot a := by simp
  have h := congrArg (algebraMap K[X] (RatFunc K))
    ((Polynomial.mul_divByMonic_eq_iff_isRoot).2 hroot)
  simp only [map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at h
  have hu := XsubC_ne (K := K) a
  unfold pp
  rw [pow_one]
  simp only [map_pow]
  field_simp
  linear_combination -h

lemma ratDJ_algebraMap (J : ℕ) (P : K[X]) :
    ratDJ K J (algebraMap K[X] (RatFunc K) P) = algebraMap K[X] (RatFunc K) (derivative^[J] P) := by
  rw [ratDJ_apply]
  induction J generalizing P with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ratD_algebraMap, ih]

lemma ratDJ_pp0 (J : ℕ) (a : K) :
    ratDJ K J (pp a 0) = (((-1 : K) ^ J * (J.factorial : K))) • pp a J := by
  rw [ratDJ_apply, ratD_iter_pp0]

end General3

section Level1b
variable {p : ℕ} [hp : Fact p.Prime]
variable {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]} {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] {Z : ℤ_[p] → ℕ → V} {vone : V}

lemma DomS_ratD {A : Finset ℤ_[p]} {f : RatFunc ℚ_[p]} (hf : f ∈ DomS A) : ratD f ∈ DomS A :=
  fun x hx => ratD_regAt (hf x hx)

lemma DomS_iter {A : Finset ℤ_[p]} {f : RatFunc ℚ_[p]} (hf : f ∈ DomS A) (J : ℕ) :
    ratD^[J] f ∈ DomS A := by
  induction J with
  | zero => simpa using hf
  | succ J ih => rw [Function.iterate_succ_apply']; exact DomS_ratD ih

lemma X_mem_RegZ : (RatFunc.X : RatFunc ℚ_[p]) ∈ RegZ p := by
  intro x h
  rw [← RatFunc.algebraMap_X, RatFunc.denom_algebraMap] at h
  simp at h

namespace Level1Fun
variable (L : Level1Fun p v hv Sigma V Z vone)

/-- the jet functional `f ↦ Λ'(D^J f)` (`D^J` without `1/J!`). -/
noncomputable def jet (J : ℕ) : RatFunc ℚ_[p] →ₗ[ℚ_[p]] V := L.toLin.comp (ratDJ ℚ_[p] J)

lemma jet_apply (J : ℕ) (f : RatFunc ℚ_[p]) : L.jet J f = L.toLin (ratD^[J] f) := by
  simp [jet, ratDJ_apply]

/-- `λ̃_n = Λ'(D^J (S Y^n))` of [DNJ] (1.4). -/
noncomputable def lamTilde (J : ℕ) (S : RatFunc ℚ_[p]) (n : ℕ) : V := L.jet J (S * RatFunc.X ^ n)

theorem on_poly (d : ℕ) : L.toLin (RatFunc.X ^ d) = eulerE v hv d • vone := by
  have hm : (RatFunc.X ^ d : RatFunc ℚ_[p]) ∈ RegZ p := (RegZ p).pow_mem X_mem_RegZ d
  rw [L.on_reg _ hm]
  congr 1
  have hm' : DenOK (RatFunc.X ^ d : RatFunc ℚ_[p]) := hm
  show twMu v hv (regFun _ hm') = twMu v hv (pwc 0 d)
  refine congrArg (twMu v hv) (ContinuousMap.ext fun x => ?_)
  show regFun _ hm' x = pwc 0 d x
  rw [regFun_apply _ hm']
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.eval_algebraMap]
  simp [pwc]

theorem toLin_algebraMap (P : ℚ_[p][X]) :
    L.toLin (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) P) =
      (P.sum fun d c => c * eulerE v hv d) • vone := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, ← add_smul, Polynomial.sum_add_index P Q (fun d c => c * eulerE v hv d) (by simp)
      (fun _ _ _ => by ring)]
  | monomial d c =>
    rw [Polynomial.sum_monomial_index _ _ (by simp)]
    have : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Polynomial.monomial d c) =
        c • (RatFunc.X ^ d : RatFunc ℚ_[p]) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.smul_eq_C_mul]
    rw [this, map_smul, L.on_poly d, smul_smul]

/-- the contiguity relation for the `J`-th jet. -/
theorem jet_contig (J : ℕ) (h : RatFunc ℚ_[p]) (hh : h ∈ DomS (polePos Sigma))
    (hTh : Tp (v : ℚ_[p]) h ∈ DomS (polePos Sigma))
    (hreg : ∃ φ : PowerSeries ℚ_[p], coeA (RatFunc.laurent (-1) h) = (φ : LaurentSeries ℚ_[p])) :
    L.jet J (Tp (v : ℚ_[p]) h) = ((J.factorial : ℚ_[p]) * ccn (-1) (J : ℤ) h) • vone := by
  obtain ⟨φ, hφ⟩ := hreg
  have hr : RegAt (-1 : ℚ_[p]) h := regAt_of_expansion hφ
  have hreg' : ∃ ψ : PowerSeries ℚ_[p],
      coeA (RatFunc.laurent (-1) (ratD^[J] h)) = (ψ : LaurentSeries ℚ_[p]) := by
    obtain ⟨ψ, hψ, _⟩ := regular_expansion (-1 : ℚ_[p]) _ (regAt_iter hr J)
    exact ⟨ψ, hψ⟩
  rw [jet_apply, Tp_iter, L.contig _ (DomS_iter hh J) (by rw [← Tp_iter]; exact DomS_iter hTh J) hreg',
    ccn_iter_zero J hr]


end Level1Fun

/-- the far factors: `U = N/D` with `N, D ∈ ℤ_p[X]` and `D(0)` a unit (so `U(pY)` has unit denominators
on `ℤ_p`, and `coeA U = Σ υ_l X^l` with `υ_l ∈ ℤ_p`). -/
def FarFactor (U : RatFunc ℚ_[p]) : Prop :=
  ∃ Nu Dn : Polynomial ℤ_[p], IsUnit (Dn.coeff 0) ∧
    U = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Nu.map (algebraMap ℤ_[p] ℚ_[p])) /
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Dn.map (algebraMap ℤ_[p] ℚ_[p]))

lemma p_ne_zero' (p : ℕ) [hp : Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

/-- `U(pY)`. -/
noncomputable def farSub (p : ℕ) [Fact p.Prime] (U : RatFunc ℚ_[p]) : RatFunc ℚ_[p] :=
  subAlg 0 (p : ℚ_[p]) (p_ne_zero' p) U

/-- the Taylor coefficients `υ_l` of `U` at `0`. -/
noncomputable def farCoeff (U : RatFunc ℚ_[p]) (l : ℕ) : ℚ_[p] := (coeA U).coeff (l : ℤ)

namespace Level1Fun
variable (L : Level1Fun p v hv Sigma V Z vone)

/-- **`lamTilde_formula`** ([DNJ] (1.4), simple poles): if `S = Q + Σ_k R_k (Y+σ_k)^{-1}` with
`σ_k ∈ Σ`, then `λ̃_n = η_n + Σ_k (-1)^J J! R_k (-σ_k)^n Z σ_k J`, where `η_n` is the value of `Λ'` on
the polynomial part (the Eulerian values `ℰ_d(v)`); `D^J` carries no `1/J!`. -/
theorem lamTilde_formula (J : ℕ) {ι : Type*} (s : Finset ι) (σ : ι → ℤ_[p])
    (hσ : ∀ k ∈ s, σ k ∈ Sigma) (R : ι → ℚ_[p]) (Q : ℚ_[p][X]) {S : RatFunc ℚ_[p]}
    (hS : S = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) Q +
      ∑ k ∈ s, R k • pp (-(σ k : ℚ_[p])) 0) (n : ℕ) :
    L.lamTilde J S n =
      (((derivative^[J]) (Q * X ^ n + ∑ k ∈ s, Polynomial.C (R k) *
          ((X ^ n - Polynomial.C ((-(σ k : ℚ_[p])) ^ n)) /ₘ (X - Polynomial.C (-(σ k : ℚ_[p])))))).sum
        fun d c => c * eulerE v hv d) • vone +
      ∑ k ∈ s, (((-1 : ℚ_[p]) ^ J * (J.factorial : ℚ_[p]) * R k * (-(σ k : ℚ_[p])) ^ n)) •
        Z (σ k) J := by
  classical
  set a : ι → ℚ_[p] := fun k => -(σ k : ℚ_[p]) with ha
  set P : ℚ_[p][X] := Q * X ^ n + ∑ k ∈ s, Polynomial.C (R k) *
      ((X ^ n - Polynomial.C ((a k) ^ n)) /ₘ (X - Polynomial.C (a k))) with hP
  have hSn : S * RatFunc.X ^ n = algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) P +
      ∑ k ∈ s, (R k * (a k) ^ n) • pp (a k) 0 := by
    rw [hS, add_mul, Finset.sum_mul, hP, map_add, map_mul, map_pow, RatFunc.algebraMap_X, map_sum]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_mul_assoc, pp0_mul_Xpow, map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul,
      RatFunc.smul_eq_C_mul, mul_add, map_mul]
    ring
  have key : L.jet J (S * RatFunc.X ^ n) = L.toLin (ratDJ ℚ_[p] J
      (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) P + ∑ k ∈ s, (R k * (a k) ^ n) • pp (a k) 0)) := by
    rw [hSn]; rfl
  unfold lamTilde
  rw [key, map_add, map_sum, ratDJ_algebraMap, map_add, map_sum, L.toLin_algebraMap]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [map_smul, ratDJ_pp0, map_smul, map_smul, L.on_pp (σ k) (hσ k hk) J, smul_smul]
  congr 1
  simp only [ha]
  ring


end Level1Fun

end Level1b

end CatalanCore.Uniform.Content.Generic.TheoremD.Existence
