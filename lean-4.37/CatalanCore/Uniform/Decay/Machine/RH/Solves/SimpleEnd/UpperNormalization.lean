module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CbOpeningCoefficient
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.AiryApproximation
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem insert_outer_factor (H R L O : Mat) (hO : IsUnit O) :
    (H*R)*L*O⁻¹ = (H*O⁻¹)*(O*(R*L)*O⁻¹) := by
  have hi := Matrix.nonsing_inv_mul O ((Matrix.isUnit_iff_isUnit_det _).mp hO)
  calc
    _ = H*(R*L)*O⁻¹ := by simp only [Matrix.mul_assoc]
    _ = H*(O⁻¹*O)*(R*L)*O⁻¹ := by rw [hi,Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem EndDisc.upper_normalization_factor {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (j : ℕ) (t χ : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im)
    (hfirst : firstLensRegion D k z)
    (hinactive : ∀ i : Fin 3, openingIndex k ≠ some i → z ∉ closure (openingSet D i)) :
    finiteCorrectedUpper E j t χ o z*lensMatrix P D j t χ o z*(outer C j z)⁻¹ =
      place (sheetPlacement k)
        ((rowDilation j*baseAiry k ((airyScale j : ℂ)*E.f z)*
          expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
          upperGauge k (gapPhase C j)
            (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
            (endpointD k P o 0 z) (endpointD k P o 1 z))*
          lowerShear (outer C j z (activeFirst k) (activeFirst k)*rawActiveOpening P D k j t o z*
            (outer C j z (activeSecond k) (activeSecond k))⁻¹))
        (spectatorUpper (gapPhase C j) k) := by
  unfold finiteCorrectedUpper
  rw [insert_outer_factor _ _ _ _ (outer_unit C j z),
    firstCorrection_lens hD k j t χ o him hfirst hinactive,
    ContourProof.outer_elementary_conjugation,B.finiteUpper_normalized j t o hz him,
    ← placed_active_opening,place_mul,Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
