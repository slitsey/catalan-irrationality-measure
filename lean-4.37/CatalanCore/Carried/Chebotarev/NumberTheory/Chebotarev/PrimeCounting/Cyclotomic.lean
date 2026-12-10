/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Nonvanishing
public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.PrimeCounting.VonMangoldt
import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.GaloisCharacter.Nonvanishing
import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.PrimeCounting.CharacterExpansion
import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.PrimeCounting.Partition
import CatalanCore.Carried.Chebotarev.NumberTheory.LSeries.WienerIkehara.SharpCutoff

set_option autoImplicit true

public section

open Asymptotics Complex Filter IsDedekindDomain NumberField TauCeti
open scoped Topology

namespace NumberField.Chebotarev

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [IsGalois K F]

variable (K F) in
/-- **Weighted Chebotarev for cyclotomic extensions.** For `F = K(μ_m)` and `σ ∈ Gal(F/K)`, the
Frobenius `ψ` function of `σ` satisfies `ψ_σ(x) = x / #Gal(F/K) + o(x)`. -/
theorem frobeniusPsi_asymptotic_of_isCyclotomicExtension (m : ℕ)
    [IsCyclotomicExtension {m} K F] (σ : F ≃ₐ[K] F) :
    (fun x : ℝ ↦ frobeniusPsi K F (ConjClasses.mk σ) x -
      (1 / Nat.card (F ≃ₐ[K] F) : ℝ) * x) =o[atTop] fun x : ℝ ↦ x := by
  classical
  have := IsCyclotomicExtension.isMulCommutative {m} K F
  obtain ⟨G₁, hG₁, hG₁L⟩ := exists_continuousOn_eq_neg_logDeriv_galoisCharacterWeight_one_sub K F
  -- The boundary function of the character `χ`: the regularized one for `χ = 1`, and the negative
  -- logarithmic derivative of the continued series otherwise.
  let Φ : ((F ≃ₐ[K] F) →* ℂˣ) → ℂ → ℂ := fun χ ↦
    if χ = 1 then G₁ else fun s ↦ -logDeriv (cyclotomicCharacterSeriesC K F χ) s
  have hΦ (χ : (F ≃ₐ[K] F) →* ℂˣ) : ContinuousOn (Φ χ) {s | 1 ≤ s.re} := by
    by_cases hχ : χ = 1
    · simpa [Φ, hχ] using hG₁
    · simp only [Φ, hχ, ↓reduceIte]
      exact (continuousOn_logDeriv_cyclotomicCharacterSeriesC K F m χ hχ).neg
  have hΦL (χ : (F ≃ₐ[K] F) →* ℂˣ) {s : ℂ} (hs : 1 < s.re) : Φ χ s =
      -logDeriv (LSeries (normCoeff K χ.galoisCharacterWeight.toIdealArithmeticFunction)) s -
        if χ = 1 then 1 / (s - 1) else 0 := by
    by_cases hχ : χ = 1
    · subst hχ
      simp [Φ, hG₁L s hs]
    · simp [Φ, hχ, logDeriv_cyclotomicCharacterSeriesC K F χ hs]
  have hmain := LSeries.wienerIkehara (a := frobeniusVonMangoldtCoeff K F (ConjClasses.mk σ))
    (κ := 1 / Nat.card (F ≃ₐ[K] F))
    (G := fun s ↦ (Nat.card (F ≃ₐ[K] F) : ℂ)⁻¹ * ∑ χ, (((χ σ)⁻¹ : ℂˣ) : ℂ) * Φ χ s)
    (frobeniusVonMangoldtCoeff_nonneg _)
    (fun s hs ↦ (LSeriesSummable_frobeniusVonMangoldtCoeff _ hs).LSeriesHasSum)
    (continuousOn_const.mul (continuousOn_finsetSum _ fun χ _ ↦ continuousOn_const.mul (hΦ χ)))
    fun s hs ↦ by
      -- Only the trivial character contributes to the pole, with coefficient `1 / #G`.
      simp only [LSeries_frobeniusVonMangoldtCoeff_eq_sum_logDeriv σ hs, hΦL _ hs, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        MonoidHom.one_apply, inv_one, Units.val_one, one_mul]
      push_cast
      ring
  refine (isLittleO_iff_tendsto' ((eventually_ne_atTop (0 : ℝ)).mono fun _ hx hzero ↦
    (hx hzero).elim)).2 ?_
  have h := hmain.sub_const (1 / Nat.card (F ≃ₐ[K] F) : ℝ)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  rw [frobeniusPsi_eq_sum_Icc]
  field_simp

end NumberField.Chebotarev
