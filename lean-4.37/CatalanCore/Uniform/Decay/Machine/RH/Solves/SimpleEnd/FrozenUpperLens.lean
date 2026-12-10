module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenLowerLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperNormalization
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def frozenUpperLens (P : Parameters) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  (firstCorrection P k j χ o z)⁻¹*(frozenLowerBand P k j t o z)⁻¹

theorem frozenUpperLens_unit (P : Parameters) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) (z : ℂ) :
    IsUnit (frozenUpperLens P k j t χ o z) := by
  apply (matrix_inverse_unit (firstCorrection_unit P k j χ o z)).mul
  apply matrix_inverse_unit
  apply unit_elementary
  fin_cases k <;> norm_num [activeFirst,activeSecond]

theorem firstCorrection_frozenUpperLens (P : Parameters) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) (z : ℂ) :
    firstCorrection P k j χ o z*frozenUpperLens P k j t χ o z =
      1+Matrix.single (activeFirst k) (activeSecond k) (if k = 1 then 0 else -(rawOpeningWeight P k j t o z)⁻¹) := by
  have hi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (firstCorrection_unit P k j χ o z))
  unfold frozenUpperLens
  rw [← Matrix.mul_assoc,hi,Matrix.one_mul]
  unfold frozenLowerBand
  rw [Seams.elementary_inverse]
  · by_cases hk : k = 1 <;> simp [hk]
  · fin_cases k <;> norm_num [activeFirst,activeSecond]

theorem EndDisc.frozenUpper_normalization_factor {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) (t χ : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    finiteCorrectedUpper E j t χ o z*frozenUpperLens P k j t χ o z*(outer C j z)⁻¹ =
      place (sheetPlacement k)
        ((rowDilation j*baseAiry k ((airyScale j : ℂ)*E.f z)*
          expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
          upperGauge k (gapPhase C j)
            (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
            (endpointD k P o 0 z) (endpointD k P o 1 z))*
          lowerShear (outer C j z (activeFirst k) (activeFirst k)*
            (if k = 1 then 0 else -(rawOpeningWeight P k j t o z)⁻¹)*
            (outer C j z (activeSecond k) (activeSecond k))⁻¹))
        (spectatorUpper (gapPhase C j) k) := by
  unfold finiteCorrectedUpper
  rw [insert_outer_factor _ _ _ _ (outer_unit C j z),firstCorrection_frozenUpperLens,
    ContourProof.outer_elementary_conjugation,B.finiteUpper_normalized j t o hz him,
    ← placed_active_opening,place_mul,Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
