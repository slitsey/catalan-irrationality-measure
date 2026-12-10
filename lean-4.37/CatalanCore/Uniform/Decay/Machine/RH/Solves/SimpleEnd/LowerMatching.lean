module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerMatchingAlgebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator Classical

theorem EndDisc.lower_matching {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (j : ℕ) {t : ℂ} (ht : t ≠ 0) (χ : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0)
    (hfirst : firstLensRegion D k z)
    (hinactive : ∀ i : Fin 3, openingIndex k ≠ some i → star z ∉ closure (openingSet D i))
    (hcb : k = 1 → -1 < z.re ∧ z.re < 1 ∧ intervalSq 2 (star z) = Beta.sq (star z)) :
    expectedLowerRaw E j t χ o z*lensMatrix P D j t χ o z*(outer C j z)⁻¹ =
      place (sheetPlacement k)
        (scaledLowerOpeningCore D k E.f j z*lowerGauge k (gapPhase C j)
          (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
          (endpointD k P o 0 z) (endpointD k P o 1 z)) (spectatorLower (gapPhase C j) k) := by
  have hf := B.lower_normalization_factor hD j t χ o hz him hfirst hinactive
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have hs := B.scalars z hz
  have hb := (endpoint_gauge_nonzero k hκ (hs.actual_weight o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ ht).2
    (hs.offset_weight o 0).2 (hs.offset_weight o 1).2).2.2.2
  have hleft : (starRingEnd ℂ) z ∈ D.left ↔ z ∈ D.left := (hD.symmetric_left z).symm
  by_cases hk : k = 1
  · subst k
    obtain ⟨hm,hp,hroot⟩ := hcb rfl
    by_cases hl : z ∈ D.left
    · simp only [lowerResidualOpening, ite_true, hl] at hf
      simp only [activeFirst, activeSecond, Matrix.cons_val_one, Matrix.cons_val_zero] at hf
      rw [B.lower_conjugated_opening_cb hP j o hz him hm hp hroot] at hf
      have hf' := lower_opening_factor 1 (rowDilation j) ((airyScale j : ℂ)*E.f z)
        (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (gapPhase C j) 1
        (endpointD 1 P o 0 z) (endpointD 1 P o 1 z)
        (by simpa [physicalBandWeight] using hb)
      simp only [physicalBandWeight, Matrix.cons_val_one, Matrix.cons_val_zero] at hf
      simp only [bandRight, Matrix.cons_val_one, Matrix.cons_val_zero, ite_true, one_mul] at hf'
      simp only [bandRight, Matrix.cons_val_one, Matrix.cons_val_zero] at hf
      rw [hf'] at hf
      simpa [scaledLowerOpeningCore, airyOpening, hleft, hl, lowerSector, bandRight, scaledCore, expPair, physicalBandWeight] using hf
    · simp only [lowerResidualOpening, ite_true, hl, ite_false, mul_zero, zero_mul, lowerShear_zero, Matrix.mul_one] at hf
      rw [lowerOpened_lens] at hf
      simpa [scaledLowerOpeningCore, airyOpening, hleft, hl, lowerSector, bandRight, scaledCore, expPair, physicalBandWeight] using hf
  · by_cases hl : star z ∈ bandOpening D k
    · have hl' : (starRingEnd ℂ) z ∈ bandOpening D k := hl
      simp only [lowerResidualOpening, hk, ite_false, hl, ite_true, mul_zero, zero_mul, lowerShear_zero, Matrix.mul_one] at hf
      rw [lowerOpened_lens] at hf
      simpa [scaledLowerOpeningCore, airyOpening, hk, hl, hl', scaledCore, expPair] using hf
    · have hl' : (starRingEnd ℂ) z ∉ bandOpening D k := hl
      simp only [lowerResidualOpening, hk, ite_false, hl] at hf
      rw [B.lower_conjugated_opening_noncb hP hk j ht o hz him,
        lower_opening_factor k (rowDilation j) _ _ _ _ _ _ hb] at hf
      simpa [scaledLowerOpeningCore, airyOpening, hk, hl, hl', scaledCore, expPair] using hf

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd


