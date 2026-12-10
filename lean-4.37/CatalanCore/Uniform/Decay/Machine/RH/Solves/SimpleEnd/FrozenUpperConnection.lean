module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpenedUpperFactor
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenUpperLens
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.frozenUpper_connection {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {t : ℂ} (ht : t ≠ 0) (χ : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    finiteCorrectedUpper E j t χ o z*frozenUpperLens P k j t χ o z = finiteOpenedUpper E j t o z := by
  have hf := B.frozenUpper_normalization_factor j t χ o hz him
  have hs := B.scalars z hz
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have hb := (endpoint_gauge_nonzero k hκ
    (hs.actual_weight o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ ht).2
    (hs.offset_weight o 0).2 (hs.offset_weight o 1).2).2.1
  have hf' : finiteCorrectedUpper E j t χ o z*frozenUpperLens P k j t χ o z*(outer C j z)⁻¹ =
      place (sheetPlacement k)
        (rowDilation j*openedMatrix (bandRight k) true
          (AiryProof.upper ((airyScale j : ℂ)*E.f z)) (AiryProof.lower ((airyScale j : ℂ)*E.f z))*
          expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
          upperGauge k (gapPhase C j) (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
            (endpointD k P o 0 z) (endpointD k P o 1 z)) (spectatorUpper (gapPhase C j) k) := by
    by_cases hk : k = 1
    · subst k
      simpa [lowerShear_zero,baseAiry,openedMatrix,bandRight] using hf
    · simp only [hk,ite_false] at hf
      rw [B.conjugated_opening_noncb hP hk j ht o hz him,upper_opening_factor k (rowDilation j) _ _ _ _ _ _ hb] at hf
      have ho : sectorAiry (upperSector k true) ((airyScale j : ℂ)*E.f z) =
          openedMatrix (bandRight k) true (AiryProof.upper ((airyScale j : ℂ)*E.f z))
            (AiryProof.lower ((airyScale j : ℂ)*E.f z)) := by
        cases hr : bandRight k <;> simp [upperSector,openedMatrix,hr,sectorAiry]
      simpa only [hk,ite_false,ho] using hf
  rw [B.openedUpper_factor_upper j t o hz him]
  have hi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (outer_unit C j z))
  calc
    _ = (finiteCorrectedUpper E j t χ o z*frozenUpperLens P k j t χ o z*(outer C j z)⁻¹)*outer C j z := by
      rw [Matrix.mul_assoc,hi,Matrix.mul_one]
    _ = _ := by rw [hf']

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
