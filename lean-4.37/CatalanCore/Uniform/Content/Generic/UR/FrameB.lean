module

public import CatalanCore.Uniform.Content.Generic.TheoremD.ExistenceFar
public import CatalanCore.Uniform.Content.Generic.UR.LocalForm

@[expose] public section

/-!
# The frame-B (distribution frame) class form `ℒ_{k₀}` (spec C4, [D] Thm D, [DNJ] (1.1)-(1.4))

`distClassFormQ p k₀ z J R_k L` is `g ↦ p^{-J} z^{k₀} Λ'(D^J(R_k(Y) g(k₀ + pY)))` on `ℚ_p[X]` for the level-1
contiguity functional `Λ' = L.toLin` of `TheoremD.Existence.Level1Fun` (Proposition E(I), `r = 0`);
`distClassForm` is its `K`-linear extension to the Gauss field `K` (a `PolyForm K`, `V = K`, `vone = 1`).
`distClassForm_entry` is the exact entry formula `h_m = p^{e+m} z^{k₀} Σ_l υ_l p^l λ̃_{m+l}` (as a limit of
partial sums); `distClassForm_sum` says the sum over `k₀ < p` satisfies the global contiguity relation
`Λ(Tg) = β(g)` (`identity_of_model_lt`, `rankZeroModel`). `D^J` carries no `1/J!`.
-/

open Polynomial
namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.TheoremD
open CatalanCore.Uniform.Content.Generic.TheoremD.Existence (Level1Fun DomS polePos p_ne_zero' farSub farCoeff FarFactor Tp Tp_apply)

section FrameB
variable (p : ℕ) [hp : Fact p.Prime] {v : ℤ_[p]} {hv : IsUnit (1 - v)} {Sigma : Finset ℤ_[p]}
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] {Z : ℤ_[p] → ℕ → V} {vone : V}

/-- the class substitution `g ↦ g(k₀ + pY)` on rational functions. -/
noncomputable def classSub (k0 : ℕ) : RatFunc ℚ_[p] →ₐ[ℚ_[p]] RatFunc ℚ_[p] :=
  subAlg (k0 : ℚ_[p]) (p : ℚ_[p]) (p_ne_zero' p)

/-- **The frame-B class form on polynomial test functions over `ℚ_p`** (spec C4):
`g ↦ p^{-J} z^{k₀} Λ'(D^J(R_k(Y) g(k₀ + pY)))`, with `R_k = R(k₀ + pY)` (`D^J` without `1/J!`). -/
noncomputable def distClassFormQ (k0 : ℕ) (z : ℚ_[p]) (J : ℕ)
    (Rk : RatFunc ℚ_[p]) (L : Level1Fun p v hv Sigma V Z vone) : Polynomial ℚ_[p] →ₗ[ℚ_[p]] V where
  toFun g := (((p : ℚ_[p]) ^ J)⁻¹ * z ^ k0) •
    L.jet J (Rk * classSub p k0 (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) g))
  map_add' g h := by
    rw [map_add, map_add, mul_add, map_add, smul_add]
  map_smul' c g := by
    have h1 : algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (c • g) = c • algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) g := by
      rw [Polynomial.smul_eq_C_mul, map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
    have h2 : ∀ y : RatFunc ℚ_[p], classSub p k0 (c • y) = c • classSub p k0 y := by
      intro y
      unfold classSub
      rw [RatFunc.smul_eq_C_mul, map_mul, subAlg_C, RatFunc.smul_eq_C_mul]
    rw [h1, h2, mul_smul_comm, map_smul, RingHom.id_apply, smul_comm]

variable {p}

lemma distClassFormQ_apply (k0 : ℕ) (z : ℚ_[p]) (J : ℕ) (Rk : RatFunc ℚ_[p])
    (L : Level1Fun p v hv Sigma V Z vone) (g : Polynomial ℚ_[p]) :
    distClassFormQ p k0 z J Rk L g = (((p : ℚ_[p]) ^ J)⁻¹ * z ^ k0) •
      L.jet J (Rk * classSub p k0 (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) g)) := rfl

section Gauss
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] {Z : ℤ_[p] → ℕ → K}

variable (p) in
/-- **The frame-B class form** `ℒ_{k₀}` on polynomial test functions over the Gauss field `K` (any field
over `ℚ_p`; `V = K`, `vone = 1`): the `K`-linear extension of `distClassFormQ`. -/
noncomputable def distClassForm (k0 : ℕ) (z : ℚ_[p]) (J : ℕ)
    (Rk : RatFunc ℚ_[p]) (L : Level1Fun p v hv Sigma K Z 1) : PolyForm K :=
  Polynomial.lsum (fun d => LinearMap.toSpanSingleton K K (distClassFormQ p k0 z J Rk L (X ^ d)))

lemma distClassForm_map (k0 : ℕ) (z : ℚ_[p]) (J : ℕ) (Rk : RatFunc ℚ_[p])
    (L : Level1Fun p v hv Sigma K Z 1) (g : Polynomial ℚ_[p]) :
    distClassForm p k0 z J Rk L (g.map (algebraMap ℚ_[p] K)) = distClassFormQ p k0 z J Rk L g := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.map_add, map_add, hf, hg, map_add]
  | monomial d c =>
    rw [Polynomial.map_monomial, distClassForm, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
    simp only [LinearMap.toSpanSingleton_apply]
    have : (Polynomial.monomial d c : ℚ_[p][X]) = c • (X ^ d : ℚ_[p][X]) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [this, map_smul, Algebra.smul_def]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact (Algebra.smul_def c _).symm


/-- **The exact entry formula** ([DNJ] (1.2)–(1.4), spec C4). With `R_k = C(p^n) · S · U(pY)` (`S` with poles
only in the near set `-Σ`, `U` a far factor, `n` the total order of `R`), `e = n - J`, the entry of the class
form in the basis `(x - k₀)^m` is the limit of the partial sums
`p^{e+m} z^{k₀} Σ_{l<N} υ_l p^l λ̃_{m+l}`, `λ̃_n = Λ'(D^J(S Y^n))` (`Level1Fun.lamTilde`). -/
theorem distClassForm_entry [TopologicalSpace K] [IsTopologicalAddGroup K] [ContinuousSMul ℚ_[p] K]
    (k0 : ℕ) (z : ℚ_[p]) (J m : ℕ) (n : ℤ) {S : RatFunc ℚ_[p]} (hS : S ∈ DomS (polePos Sigma))
    {U : RatFunc ℚ_[p]} (hU : FarFactor U) (L : Level1Fun p v hv Sigma K Z 1) :
    Filter.Tendsto (fun N => ((p : ℚ_[p]) ^ (n - (J : ℤ) + (m : ℤ)) * z ^ k0) •
        ∑ l ∈ Finset.range N, (farCoeff U l * (p : ℚ_[p]) ^ l) • L.lamTilde J S (m + l))
      Filter.atTop
      (nhds (distClassForm p k0 z J (RatFunc.C ((p : ℚ_[p]) ^ n) * S * farSub p U) L
        ((X - Polynomial.C (k0 : K)) ^ m))) := by
  have hpoly : ((X - Polynomial.C (k0 : K)) ^ m : K[X]) =
      ((X - Polynomial.C (k0 : ℚ_[p])) ^ m : ℚ_[p][X]).map (algebraMap ℚ_[p] K) := by
    simp
  rw [hpoly, distClassForm_map, distClassFormQ_apply]
  have hsub : classSub p k0 (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((X - Polynomial.C (k0 : ℚ_[p])) ^ m)) =
      (RatFunc.C (p : ℚ_[p]) * RatFunc.X) ^ m := by
    unfold classSub
    simp only [map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, subAlg_X, subAlg_C]
    congr 1; ring
  have hp0 : (p : ℚ_[p]) ≠ 0 := Existence.p_ne_zero' p
  have hRk : RatFunc.C ((p : ℚ_[p]) ^ n) * S * farSub p U * (RatFunc.C (p : ℚ_[p]) * RatFunc.X) ^ m =
      ((p : ℚ_[p]) ^ (n + m)) • (S * RatFunc.X ^ m * farSub p U) := by
    rw [RatFunc.smul_eq_C_mul, zpow_add₀ hp0, zpow_natCast, map_mul, map_pow]
    ring
  rw [hsub, hRk, map_smul, smul_smul]
  have hsc : ((p : ℚ_[p]) ^ J)⁻¹ * z ^ k0 * (p : ℚ_[p]) ^ (n + (m : ℤ)) =
      (p : ℚ_[p]) ^ (n - (J : ℤ) + (m : ℤ)) * z ^ k0 := by
    rw [show n - (J : ℤ) + (m : ℤ) = (n + m) - J by ring, zpow_sub₀ hp0, zpow_natCast]
    field_simp
  rw [hsc]
  exact (L.cont_far J m hS hU).const_smul _

end Gauss
section Sum
variable (p) in
/-- the frame-B class functional on all rational functions: `f ↦ p^{-J} z^{k₀} Λ'(D^J f(k₀ + pY))`
(`distClassFormQ` is `g ↦ distClassFormR (R_k · g)` after substituting `R_k = R(k₀ + pY)`). -/
noncomputable def distClassFormR (k0 : ℕ) (z : ℚ_[p]) (J : ℕ) (L : Level1Fun p v hv Sigma V Z vone) :
    RatFunc ℚ_[p] →ₗ[ℚ_[p]] V where
  toFun f := (((p : ℚ_[p]) ^ J)⁻¹ * z ^ k0) • L.jet J (classSub p k0 f)
  map_add' f g := by rw [map_add, map_add, smul_add]
  map_smul' c f := by
    have h2 : classSub p k0 (c • f) = c • classSub p k0 f := by
      unfold classSub
      rw [RatFunc.smul_eq_C_mul, map_mul, subAlg_C, RatFunc.smul_eq_C_mul]
    rw [h2, map_smul, RingHom.id_apply, smul_comm]

lemma distClassFormQ_eq_R (k0 : ℕ) (z : ℚ_[p]) (J : ℕ) (R : RatFunc ℚ_[p])
    (L : Level1Fun p v hv Sigma V Z vone) (g : Polynomial ℚ_[p]) :
    distClassFormQ p k0 z J (classSub p k0 R) L g =
      distClassFormR p k0 z J L (R * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) g) := by
  rw [distClassFormQ_apply]
  show _ = (((p : ℚ_[p]) ^ J)⁻¹ * z ^ k0) • L.jet J (classSub p k0 (R * _))
  rw [show classSub p k0 (R * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) g) = classSub p k0 R *
    classSub p k0 (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) g) from map_mul _ _ _]

/-- the level-0 datum of `identity_of_model` for a rank-0 class form: `(z; ; ; J)` at the prime `p`. -/
noncomputable def classDData (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) (J : ℕ) : DData ℚ_[p] where
  p := p
  hp := Existence.p_ne_zero' p
  r := 0
  z := z
  a := fun j => j.elim0
  b := fun j => j.elim0
  a' := fun j => j.elim0
  b' := fun j => j.elim0
  da := fun j => j.elim0
  db := fun j => j.elim0
  i := J
  da_lt := fun j => j.elim0
  db_lt := fun j => j.elim0
  ha := fun j => j.elim0
  hb := fun j => j.elim0


instance classDData_isEmpty (z : ℚ_[p]) (J : ℕ) : IsEmpty (Fin (classDData p z J).r) :=
  ⟨fun j => by have := j.2; simp [classDData] at this⟩

lemma laurentEquiv_symm (f : RatFunc ℚ_[p]) :
    (laurentEquiv (K := ℚ_[p])).symm f = RatFunc.laurent (-1) f := by
  simp [laurentEquiv]

lemma classDData_W (z : ℚ_[p]) (J k : ℕ) :
    (classDData p z J).W (rankZeroModel (classDData p z J) rfl).ι (rankZeroModel (classDData p z J) rfl).u k =
      algebraMap ℚ_[p] (RatFunc ℚ_[p]) (z ^ k) := by
  unfold DData.W
  have h1 : ∀ f : Fin (classDData p z J).r → RatFunc ℚ_[p], ∏ j, f j = 1 := fun f => Fintype.prod_empty f
  simp only [h1]
  simp [rankZeroModel, classDData]

/-- `identity_of_model` with the regularity hypothesis `hev` only for the class residues `n < p`
(the proof of `identity_of_model` uses `hev` only at `k < p`; this is that proof verbatim). -/
theorem identity_of_model_lt {K : Type*} [Field K] {D : DData K} {F : Type*} [Field F] [Algebra K F]
    (M : Model D F) (Dp : Subalgebra K F) (R : Subalgebra K (RatFunc K))
    {V : Type*} [AddCommGroup V] [Module K V] (Λ : F →ₗ[K] V) (vone : V)
    (hX : (RatFunc.X : RatFunc K) ∈ R)
    (hW : ∀ k < D.p, D.W M.ι M.u k ∈ Dp) (hτu : M.τ (M.u 0) ∈ Dp)
    (hBinv : (M.ι D.B1)⁻¹ ∈ Dp)
    (hev : ∀ g ∈ R, ∀ n : ℕ, n < D.p → D.ev M.ι n g ∈ Dp)
    (hΛ : ∀ h ∈ Dp, RegL (M.J (M.ι D.B1 * h)) → D.T1 M.ι M.τ h ∈ Dp →
        Λ (D.T1 M.ι M.τ h) = D.beta1 M.J M.ι h • vone)
    (g : RatFunc K) (hg : g ∈ R) (hreg : RegL (jet0 (D.B0 * g))) (hT : D.T0 g ∈ R) :
    ∑ k ∈ Finset.range D.p, Λ (D.W M.ι M.u k * D.ev M.ι k (D.T0 g)) =
      ((D.p : K) ^ D.i * D.beta0 g) • vone := by
  have hB0 : D.B0 ∈ R := by
    unfold DData.B0
    exact Subalgebra.prod_mem _ (fun j _ => R.add_mem hX
      (by rw [← RatFunc.algebraMap_eq_C]; exact R.algebraMap_mem _))
  have hBg : D.B0 * g ∈ R := R.mul_mem hB0 hg
  have hterm : ∀ k, D.W M.ι M.u k * D.ev M.ι k (D.T0 g) =
      D.W M.ι M.u k * D.ev M.ι k (RatFunc.laurent (-1) (D.B0 * g)) -
        algebraMap K F D.z * D.W M.ι M.u k * (D.ev M.ι k D.A0 * D.ev M.ι k g) := by
    intro k
    have h1 : D.ev M.ι k (RatFunc.C D.z * D.A0 * g) =
        algebraMap K F D.z * (D.ev M.ι k D.A0 * D.ev M.ι k g) := by
      rw [mul_assoc, map_mul, ev_C, map_mul]
    rw [DData.T0, map_sub, h1]; ring
  have hfs : ∀ m, m + 1 < D.p →
      D.W M.ι M.u (m + 1) * D.ev M.ι (m + 1) (RatFunc.laurent (-1) (D.B0 * g)) =
        algebraMap K F D.z * D.W M.ι M.u m * (D.ev M.ι m D.A0 * D.ev M.ι m g) := by
    intro m hm
    rw [ev_laurent_succ, map_mul]
    calc D.W M.ι M.u (m + 1) * (D.ev M.ι m D.B0 * D.ev M.ι m g)
        = (D.W M.ι M.u (m + 1) * D.ev M.ι m D.B0) * D.ev M.ι m g := by ring
      _ = _ := by rw [rel2 M m hm]; ring
  have hsum : ∑ k ∈ Finset.range D.p, D.W M.ι M.u k * D.ev M.ι k (D.T0 g) =
      D.W M.ι M.u 0 * D.ev M.ι 0 (RatFunc.laurent (-1) (D.B0 * g)) -
        algebraMap K F D.z * D.W M.ι M.u (D.p - 1) *
          (D.ev M.ι (D.p - 1) D.A0 * D.ev M.ι (D.p - 1) g) := by
    simp_rw [hterm]
    exact tele_sum _ _ D.p D.p_pos hfs
  set E := D.ev M.ι (D.p - 1) (D.B0 * g) with hE
  have hB1ne : M.ι D.B1 ≠ 0 := by
    apply (_root_.map_ne_zero M.ι).2
    unfold DData.B1
    exact Finset.prod_ne_zero_iff.2 fun j _ => XaddC_ne _
  set h := M.τ (M.u 0) * E * (M.ι D.B1)⁻¹ with hh
  have hBh : M.ι D.B1 * h = M.τ (M.u 0) * E := by
    rw [mul_comm, hh, inv_mul_cancel_right₀ hB1ne]
  have hT1 : D.T1 M.ι M.τ h = ∑ k ∈ Finset.range D.p, D.W M.ι M.u k * D.ev M.ι k (D.T0 g) := by
    rw [hsum, DData.T1, hBh, map_mul, AlgEquiv.symm_apply_apply, ev_zero_laurent, W_zero]
    congr 1
    have h3 := rel3 M
    have hmul : D.ev M.ι (D.p - 1) (D.B0 * g) = D.ev M.ι (D.p - 1) D.B0 * D.ev M.ι (D.p - 1) g :=
      map_mul _ _ _
    rw [hh, hE, hmul]
    field_simp
    linear_combination (D.ev M.ι (D.p - 1) g) * h3
  have hmemT1 : D.T1 M.ι M.τ h ∈ Dp := by
    rw [hT1]
    exact Subalgebra.sum_mem _ (fun k hk => Subalgebra.mul_mem _
      (hW k (Finset.mem_range.1 hk)) (hev _ hT k (Finset.mem_range.1 hk)))
  have hmemh : h ∈ Dp := Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hτu
    (hev _ hBg _ (by have := D.p_pos; omega))) hBinv
  obtain ⟨υ, hυ, hυ0⟩ := M.hU0
  obtain ⟨φ, hφ⟩ := hreg
  have hJ : M.J (M.ι D.B1 * h) =
      ((υ * PowerSeries.rescale (D.p : K) φ : PowerSeries K) : LaurentSeries K) := by
    rw [hBh, map_mul, hυ, hE, J_ev, hφ, dil_coe, PowerSeries.coe_mul]
  have hregh : RegL (M.J (M.ι D.B1 * h)) := ⟨_, hJ⟩
  have hbeta : D.beta1 M.J M.ι h = (D.p : K) ^ D.i * D.beta0 g := by
    unfold DData.beta1 DData.beta0
    rw [hJ, hφ, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      coeff_mul_of_one υ _ D.i hυ0, PowerSeries.coeff_rescale]
    ring
  rw [Finset.sum_congr rfl (fun k _ => rfl), ← map_sum, ← hT1, hΛ h hmemh hregh hmemT1, hbeta]

/-- **The sum of the class forms satisfies the global contiguity relation** (Theorem D(2), `r = 0`,
via `identity_of_model` on `rankZeroModel`): for the frame-B functional `Λ'` and every rational `g` with the
hypotheses of the identity, `Σ_{k₀ < p} p^{-J} z^{k₀} Λ'(D^J (Tg)(k₀ + pY)) = β(g)`, where `Tg` is the
contiguity operator of the datum `(z; ; ; J)`, `β(g) = D^J (B g)(-1)`. -/
theorem distClassForm_sum_contig (L : Level1Fun p v hv Sigma V Z vone) (z : ℚ_[p]) (J : ℕ)
    (hvz : (v : ℚ_[p]) = z ^ p) (R : Subalgebra ℚ_[p] (RatFunc ℚ_[p]))
    (hX : (RatFunc.X : RatFunc ℚ_[p]) ∈ R)
    (hev : ∀ g ∈ R, ∀ n : ℕ, n < p → classSub p n g ∈ DomS (polePos Sigma))
    (g : RatFunc ℚ_[p]) (hg : g ∈ R)
    (hreg : RegL (jet0 ((classDData p z J).B0 * g))) (hT : (classDData p z J).T0 g ∈ R) :
    ∑ k ∈ Finset.range p, distClassFormR p k z J L ((classDData p z J).T0 g) =
      (classDData p z J).beta0 g • vone := by
  set D := classDData p z J with hD
  set M := rankZeroModel D rfl with hM
  have hB1 : D.B1 = 1 := by simp [DData.B1, hD, classDData]
  have hA1 : D.A1 = 1 := by simp [DData.A1, hD, classDData]
  have key := identity_of_model_lt M (DomS (polePos Sigma)) R (L.jet J) vone hX
    (fun k _ => by rw [classDData_W]; exact (DomS (polePos Sigma)).algebraMap_mem _)
    (by simp [hM, rankZeroModel])
    (by simp [hM, rankZeroModel, hB1])
    (fun g hg n hn => hev g hg n hn)
    (fun h hh hreg' hTh => by
      have hT1 : D.T1 M.ι M.τ h = Tp (v : ℚ_[p]) h := by
        simp only [DData.T1, hB1, hA1, hM, rankZeroModel, Tp_apply, hvz, map_one, one_mul, mul_one]
        rw [laurentEquiv_symm, hD]
        simp only [classDData, sub_eq_add_neg, map_neg, RatFunc.algebraMap_eq_C, neg_mul]
      have hreg2 : ∃ φ : PowerSeries ℚ_[p], coeA (RatFunc.laurent (-1) h) = (φ : LaurentSeries ℚ_[p]) := by
        obtain ⟨φ, hφ⟩ := hreg'
        exact ⟨φ, by simpa [hM, rankZeroModel, hB1] using hφ⟩
      rw [hT1] at hTh ⊢
      have := L.jet_contig J h hh hTh hreg2
      rw [this]
      have hb : D.beta1 M.J M.ι h = (J.factorial : ℚ_[p]) * Existence.ccn (-1) (J : ℤ) h := by
        simp only [DData.beta1, hB1, hM, rankZeroModel]
        simp [Existence.ccn, hD, classDData]
      rw [hb]) g hg hreg hT
  have hev2 : ∀ k : ℕ, D.ev M.ι k = classSub p k := fun k => rfl
  have hp0 : ((p : ℚ_[p]) ^ J) ≠ 0 := pow_ne_zero _ (Existence.p_ne_zero' p)
  have hsum : ∑ k ∈ Finset.range p, distClassFormR p k z J L (D.T0 g) =
      (((p : ℚ_[p]) ^ J)⁻¹) • ∑ k ∈ Finset.range D.p, (L.jet J) (D.W M.ι M.u k * D.ev M.ι k (D.T0 g)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show (((p : ℚ_[p]) ^ J)⁻¹ * z ^ k) • L.jet J (classSub p k (D.T0 g)) = _
    rw [classDData_W, hev2, ← Algebra.smul_def, map_smul, smul_smul]
  rw [hsum, key, smul_smul]
  show (((p : ℚ_[p]) ^ J)⁻¹ * ((p : ℚ_[p]) ^ J * D.beta0 g)) • vone = _
  rw [inv_mul_cancel_left₀ hp0]

end Sum

end FrameB

end CatalanCore.Uniform.Content.Generic.UR
