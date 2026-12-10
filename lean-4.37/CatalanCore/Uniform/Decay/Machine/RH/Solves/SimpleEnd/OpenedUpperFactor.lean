module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpenedUpper
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteNormalization
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.openedUpper_factor_upper {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) (t : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    finiteOpenedUpper E j t o z =
      place (sheetPlacement k)
        (rowDilation j*openedMatrix (bandRight k) true
          (AiryProof.upper ((airyScale j : ℂ)*E.f z)) (AiryProof.lower ((airyScale j : ℂ)*E.f z))*
          expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
          upperGauge k (gapPhase C j) (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
            (endpointD k P o 0 z) (endpointD k P o 1 z)) (spectatorUpper (gapPhase C j) k)*outer C j z := by
  have hp := B.phases z hz
  rw [outer_placed_upper C k j him.le,place_mul]
  unfold finiteOpenedUpper
  apply congrArg₂ (place (sheetPlacement k))
  · exact openedActive_factor k true j _ _ _ _ _ _ _ _ z _ _ _
      (by simpa only [add_comm] using (hp.sum_eq him.le).symm) (B.scaled_phase j hz him)
  · unfold openedSpectators
    rw [← hp.passive_eq 0 him.le,← hp.passive_eq 1 him.le]
    exact Matrix.mul_assoc _ _ _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
