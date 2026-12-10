module

public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Ideal.IntegersRat
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace CatalanCore.Uniform

open Filter IsDedekindDomain NumberField NumberField.Chebotarev TauCeti
open scoped NumberField Topology

/-- A rational prime has the given Frobenius class when its prime ideal in
the rational integers belongs to the carried unramified class set. -/
def HasFrobeniusClass (L : Type*) [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]
    (p : ℕ) (C : ConjClasses (L ≃ₐ[ℚ] L)) : Prop :=
  ∃ P : HeightOneSpectrum (𝓞 ℚ), P ∈ frobeniusPrimeSet ℚ L C ∧ Ideal.absNorm P.asIdeal = p

/-- The limit at a positive multiple of the height, normalized by the height itself. -/
private theorem tendsto_scaledTheta {L : Type*} [Field L] [NumberField L] [Algebra ℚ L]
    [IsGalois ℚ L] (C : ConjClasses (L ≃ₐ[ℚ] L)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun H : ℝ => frobeniusTheta ℚ L C (r * H) / H) atTop
      (𝓝 (r * ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[ℚ] L)))) := by
  have hs : Tendsto (fun H : ℝ => r * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id
  have h := ((tendsto_frobeniusTheta ℚ L C).comp hs).const_mul r
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  change r * (frobeniusTheta ℚ L C (r * H) / (r * H)) = frobeniusTheta ℚ L C (r * H) / H
  field_simp [hr.ne', hH.ne']

private theorem class_density_pos {L : Type*} [Field L] [NumberField L] [Algebra ℚ L]
    [IsGalois ℚ L] (C : ConjClasses (L ≃ₐ[ℚ] L)) :
    0 < ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[ℚ] L)) := by
  obtain ⟨σ, rfl⟩ := C.exists_rep
  letI : Nonempty (ConjClasses.mk σ).carrier := ⟨⟨σ, ConjClasses.mem_carrier_mk⟩⟩
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

/-- Every fixed positive relative interval eventually contains a rational
prime of a prescribed Frobenius class outside any fixed finite set. -/
theorem frobenius_primes_in_relative_window {L : Type*} [Field L] [NumberField L]
    [Algebra ℚ L] [IsGalois ℚ L] (C : ConjClasses (L ≃ₐ[ℚ] L)) (bad : Finset ℕ)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ H : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ p ∉ bad ∧
      u * H < (p : ℝ) ∧ (p : ℝ) ≤ v * H ∧ HasFrobeniusClass L p C := by
  classical
  let δ : ℝ := (Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[ℚ] L)
  have hδ : 0 < δ := class_density_pos C
  have hdelta : 0 < v * δ - u * δ := sub_pos.mpr (mul_lt_mul_of_pos_right huv hδ)
  have hv : 0 < v := hu.trans huv
  have hlim := (tendsto_scaledTheta C hv).sub (tendsto_scaledTheta C hu)
  have hpositive := hlim.eventually (Ioi_mem_nhds hdelta)
  have hsu : Tendsto (fun H : ℝ => u * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hu).mpr tendsto_id
  have hlarge := hsu.eventually (eventually_gt_atTop ((bad.sup id : ℕ) : ℝ))
  filter_upwards [hpositive, hlarge, eventually_gt_atTop (0 : ℝ)] with H hpos hbad Hpos
  change 0 < frobeniusTheta ℚ L C (v * H) / H - frobeniusTheta ℚ L C (u * H) / H at hpos
  have hΘ : frobeniusTheta ℚ L C (u * H) < frobeniusTheta ℚ L C (v * H) :=
    (div_lt_div_iff_of_pos_right Hpos).mp (sub_pos.mp hpos)
  by_contra hnone
  let w := (frobeniusPrimeSet ℚ L C).indicator
    (fun P : HeightOneSpectrum (𝓞 ℚ) => Real.log (Ideal.absNorm P.asIdeal : ℝ))
  have hsubset : primesLE ℚ (u * H) ⊆ primesLE ℚ (v * H) := fun P hP =>
    (mem_normLE _).mpr (((mem_normLE _).mp hP).trans (mul_le_mul_of_nonneg_right huv.le Hpos.le))
  have hzero (P : HeightOneSpectrum (𝓞 ℚ)) (hP : P ∈ primesLE ℚ (v * H))
      (hnot : P ∉ primesLE ℚ (u * H)) : w P = 0 := by
    have hnC : P ∉ frobeniusPrimeSet ℚ L C := by
      intro hC
      apply hnone
      let p := Ideal.absNorm P.asIdeal
      have hlo : u * H < (p : ℝ) := lt_of_not_ge fun hi => hnot ((mem_normLE _).mpr hi)
      have hpb : p ∉ bad := by
        intro hp
        have hle : p ≤ bad.sup id := Finset.le_sup (f := id) hp
        have hleR : (p : ℝ) ≤ ((bad.sup id : ℕ) : ℝ) := by exact_mod_cast hle
        exact (hleR.trans_lt hbad).not_gt hlo
      exact ⟨p, Rat.HeightOneSpectrum.prime_absNorm_asIdeal P, hpb, hlo,
        (mem_normLE _).mp hP, P, hC, rfl⟩
    simp [w, hnC]
  have hsum : (∑ P ∈ primesLE ℚ (u * H), w P) = ∑ P ∈ primesLE ℚ (v * H), w P :=
    Finset.sum_subset hsubset hzero
  apply hΘ.ne
  rw [frobeniusTheta_apply, frobeniusTheta_apply]
  exact hsum

#print axioms frobenius_primes_in_relative_window

end CatalanCore.Uniform
