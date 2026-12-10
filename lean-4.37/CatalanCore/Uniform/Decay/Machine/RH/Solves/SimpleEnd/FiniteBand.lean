module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.AiryConnection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ExponentialGauges
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Placement

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem bandSwap_expPair (right : Bool) (φ : ℂ) :
    bandSwap right * expPair φ (-φ) = expPair (-φ) φ * bandSwap right := by
  cases right <;> ext r a <;> fin_cases r <;> fin_cases a <;>
    simp [bandSwap,expPair,Matrix.mul_apply,Fin.sum_univ_two]

theorem opened_exponential_connection (right : Bool) (T A B L U J : Mat2) (φ : ℂ)
    (hAB : A = B*!![1,1;0,1]) (hLU : L*J = bandSwap right*U) :
    T*openedMatrix right true A B*expPair φ (-φ)*U =
      T*openedMatrix right false A B*expPair (-φ) φ*L*J := by
  rw [openedMatrix_jump hAB right]
  calc
    _ = T*openedMatrix right false A B*(bandSwap right*expPair φ (-φ))*U := by noncomm_ring
    _ = T*openedMatrix right false A B*(expPair (-φ) φ*bandSwap right)*U := by rw [bandSwap_expPair]
    _ = T*openedMatrix right false A B*expPair (-φ) φ*(bandSwap right*U) := by noncomm_ring
    _ = _ := by rw [← hLU]; noncomm_ring

theorem finite_band_connection (P : Parameters) (o : Offset P) (parity : Fin 2)
    (k : Fin 6) {κ : ℂ} (hκ : κ ≠ 0) (t z f φ : ℂ) (T : Mat2)
    (hw : physicalBandWeight P o parity t z k ≠ 0)
    (h₀ : endpointD k P o 0 z ≠ 0) (h₁ : endpointD k P o 1 z ≠ 0) :
    place (sheetPlacement k)
      (T*openedMatrix (bandRight k) true (AiryProof.upper f) (AiryProof.lower f)*expPair φ (-φ)*
        upperGauge k κ (physicalBandWeight P o parity t z k) (endpointD k P o 0 z) (endpointD k P o 1 z))
      (spectatorUpper κ k) =
    place (sheetPlacement k)
      (T*openedMatrix (bandRight k) false (AiryProof.upper f) (AiryProof.lower f)*expPair (-φ) φ*
        lowerGauge k κ (physicalBandWeight P o parity t z k) (endpointD k P o 0 z) (endpointD k P o 1 z))
      (spectatorLower κ k) *
      place (sheetPlacement k) (activeBandMatrix κ (physicalBandWeight P o parity t z k) k) (spectatorJump κ k) := by
  apply place_jump
  · exact opened_exponential_connection (bandRight k) T (AiryProof.upper f) (AiryProof.lower f)
      _ _ _ φ (AiryProof.jump f) (endpoint_band_factor k hκ hw h₀ h₁)
  · exact spectator_relation k hκ

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

