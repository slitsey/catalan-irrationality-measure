module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedData
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussPencil
public import CatalanCore.Uniform.Content.Generic.UR.GaussFieldInt
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerPrime
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied

open GaussField

theorem translatedLownerDeletion (P : CauchyRankParams) (k : ℕ) :
    ∀ t ∈ (P.geometryAt k).deleted, t < (P.geometryAt k).commonRank := by
  intro t ht
  unfold CauchyRankParams.geometryAt at ht ⊢
  dsimp only at ht ⊢
  split at ht <;> rename_i h
  · simp only [if_pos h]
    exact List.mem_range.mp (List.mem_filter.mp ht).1
  · exact (List.not_mem_nil ht).elim

theorem translatedLownerGauss_univariate (p : ℕ) [Fact p.Prime] (Q : Polynomial ℚ_[p])
    (w : WithTop ℤ) :
    w ≤ gaussVal p Unit (Q.eval₂ (algebraMap ℚ_[p] (GaussK p Unit)) (betaGaussX p)) ↔
      ∀ n, w ≤ Padic.addValuation (Q.coeff n) := by
  let A := MvPolynomial Unit ℚ_[p]
  let f := algebraMap A (GaussK p Unit)
  let e := MvPolynomial.uniqueAlgEquiv ℚ_[p] Unit
  have hEval : Q.eval₂ (algebraMap ℚ_[p] (GaussK p Unit)) (betaGaussX p) =
      f (e.symm Q) := by
    change _ = f (Q.eval₂ MvPolynomial.C (MvPolynomial.X ()))
    rw [Polynomial.hom_eval₂]
    congr 1
  rw [hEval]
  have hgv : gaussVal p Unit (f (e.symm Q)) = gv (e.symm Q) :=
    Valuation.extendToLocalization_apply_map_apply (gaussValA p Unit) (gaussValA_supp p Unit)
      (GaussK p Unit) (e.symm Q)
  rw [hgv]
  rw [le_gv_iff]
  simp only [e, MvPolynomial.coeff_uniqueAlgEquiv_symm]
  exact ⟨fun h n => by simpa using h (Finsupp.single () n), fun h m => h (m ())⟩

/-- Scaling the Gauss indeterminate by an inverse prime power can only lower
the coefficientwise minimum. -/
theorem translatedLownerGaussProbe_beta (p : ℕ) [hp : Fact p.Prime] :
    TranslatedLownerGaussProbe (gaussVal p Unit) p (betaGaussX p) := by
  refine ⟨betaGaussX_nonneg p, ?_⟩
  intro Q b
  let K := GaussK p Unit
  let f := algebraMap ℚ_[p] K
  let Qp := Q.map (algebraMap ℚ ℚ_[p])
  let d := ((p : ℚ_[p]) ^ b)⁻¹
  let adjusted := Qp.comp (Polynomial.C d * Polynomial.X)
  have hScalar : f.comp (algebraMap ℚ ℚ_[p]) = algebraMap ℚ K := by
    ext q
    exact (IsScalarTower.algebraMap_apply ℚ ℚ_[p] K q).symm
  have hEval (z : K) : (Q.map (algebraMap ℚ K)).eval z = Qp.eval₂ f z := by
    rw [Polynomial.eval_map, Polynomial.eval₂_map, hScalar]
  have hAdj : adjusted.eval₂ f (betaGaussX p) =
      Qp.eval₂ f (betaGaussX p / (p : K) ^ b) := by
    simp only [adjusted, Polynomial.eval₂_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, d, map_inv₀, map_pow, map_natCast, div_eq_mul_inv]
    rw [mul_comm]
  rw [hEval, hEval, ← hAdj]
  let w := gaussVal p Unit (adjusted.eval₂ f (betaGaussX p))
  apply (translatedLownerGauss_univariate p Qp w).mpr
  have hbound := (translatedLownerGauss_univariate p adjusted w).mp (le_refl w)
  have hprime : Padic.addValuation (p : ℚ_[p]) = 1 := by
    rw [← gaussVal_algebraMap p Unit, map_natCast]
    simpa only [map_natCast] using
      (lownerPrime_val (R := GaussInt p Unit) hp.out (gaussVal_padicVal p Unit))
  have hpow (n : ℕ) : Padic.addValuation (d ^ n) ≤ 0 := by
    rw [show d ^ n = (((p : ℚ_[p]) ^ b) ^ n)⁻¹ by exact inv_pow _ _]
    rw [AddValuation.map_inv, AddValuation.map_pow, AddValuation.map_pow, hprime]
    change (((-(n • (b • (1 : ℤ)))) : ℤ) : WithTop ℤ) ≤ 0
    exact WithTop.coe_le_coe.mpr (neg_nonpos.mpr (nsmul_nonneg (nsmul_nonneg zero_le_one _) _))
  intro n
  apply (hbound n).trans
  rw [show adjusted.coeff n = Qp.coeff n * d ^ n from Polynomial.comp_C_mul_X_coeff,
    AddValuation.map_mul]
  exact add_le_of_nonpos_right (hpow n)

end CatalanCore.Uniform.Content.Generic.UR
