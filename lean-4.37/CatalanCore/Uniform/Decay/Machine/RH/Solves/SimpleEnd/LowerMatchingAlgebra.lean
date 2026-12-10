module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerMatchingOpening
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerMatchingLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.AiryApproximation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperNormalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem lowerOpened_lens (k : Fin 6) (f : ℂ) :
    openedMatrix (bandRight k) false (AiryProof.upper f) (AiryProof.lower f) =
      sectorAiry (lowerSector k true) f := by
  cases hr : bandRight k <;> simp [openedMatrix, lowerSector, hr, sectorAiry]

theorem lowerOpened_plain (k : Fin 6) (f : ℂ) :
    openedMatrix (bandRight k) false (AiryProof.upper f) (AiryProof.lower f) * airyLens (bandRight k) =
      sectorAiry (lowerSector k false) f := by
  cases hr : bandRight k <;> simp only [openedMatrix, hr, Bool.false_eq_true, ite_true, ite_false,
    airyLens, lowerSector, sectorAiry]
  all_goals change (_ * lowerShear _) * lowerShear _ = _
  all_goals rw [Matrix.mul_assoc, lowerShear_mul]
  all_goals norm_num [lowerShear_zero]

theorem lower_opening_factor (k : Fin 6) (T : Mat2) (f φ κ w d₀ d₁ : ℂ)
    (hb : (lowerCoefficients κ w d₀ d₁ k).2 ≠ 0) :
    T*openedMatrix (bandRight k) false (AiryProof.upper f) (AiryProof.lower f)*expPair φ (-φ)*lowerGauge k κ w d₀ d₁*
      lowerShear ((if bandRight k then 1 else -1)*Complex.exp (2*φ)*
        (lowerCoefficients κ w d₀ d₁ k).1/(lowerCoefficients κ w d₀ d₁ k).2) =
      T*sectorAiry (lowerSector k false) f*expPair φ (-φ)*lowerGauge k κ w d₀ d₁ := by
  have he := exponential_opening (bandRight k) φ
    (lowerCoefficients κ w d₀ d₁ k).1 (lowerCoefficients κ w d₀ d₁ k).2 hb
  change expPair φ (-φ)*lowerGauge k κ w d₀ d₁*
    lowerShear ((if bandRight k then 1 else -1)*Complex.exp (2*φ)*
      (lowerCoefficients κ w d₀ d₁ k).1/(lowerCoefficients κ w d₀ d₁ k).2) =
    airyLens (bandRight k)*expPair φ (-φ)*lowerGauge k κ w d₀ d₁ at he
  have hh := congrArg (fun M : Mat2 => T*openedMatrix (bandRight k) false (AiryProof.upper f) (AiryProof.lower f)*M) he
  calc
    _ = T*(openedMatrix (bandRight k) false (AiryProof.upper f) (AiryProof.lower f)*airyLens (bandRight k))*
      expPair φ (-φ)*lowerGauge k κ w d₀ d₁ := by simpa only [Matrix.mul_assoc] using hh
    _ = _ := by rw [lowerOpened_plain]

theorem EndDisc.lower_normalization_factor {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (j : ℕ) (t χ : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0)
    (hfirst : firstLensRegion D k z)
    (hinactive : ∀ i : Fin 3, openingIndex k ≠ some i → star z ∉ closure (openingSet D i)) :
    expectedLowerRaw E j t χ o z*lensMatrix P D j t χ o z*(outer C j z)⁻¹ =
      place (sheetPlacement k)
        ((rowDilation j*openedMatrix (bandRight k) false
          (AiryProof.upper ((airyScale j : ℂ)*E.f z)) (AiryProof.lower ((airyScale j : ℂ)*E.f z))*
          expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
          lowerGauge k (gapPhase C j)
            (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
            (endpointD k P o 0 z) (endpointD k P o 1 z))*
          lowerShear (outer C j z (activeFirst k) (activeFirst k)*lowerResidualOpening P D k j t o z*
            (outer C j z (activeSecond k) (activeSecond k))⁻¹))
        (spectatorLower (gapPhase C j) k) := by
  unfold expectedLowerRaw
  rw [insert_outer_factor _ _ _ _ (outer_unit C j z),
    lower_frozen_lens_cancel hD k j t χ o him hfirst hinactive,
    ContourProof.outer_elementary_conjugation, B.openedLower_normalized j t o hz him,
    ← placed_active_opening, place_mul, Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
