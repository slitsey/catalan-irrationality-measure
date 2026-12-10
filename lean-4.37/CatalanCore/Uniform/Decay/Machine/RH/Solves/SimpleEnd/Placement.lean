module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Embedding
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndpointGauges
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelRows

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def sheetPlacement : Fin 6 → (Fin 4 ≃ (Fin 2 ⊕ Fin 2)) :=
  ![(Equiv.swap 1 2).trans (finSumFinEquiv (m := 2) (n := 2)).symm,
    (finSumFinEquiv (m := 2) (n := 2)).symm,
    (finSumFinEquiv (m := 2) (n := 2)).symm.trans (Equiv.sumComm _ _),
    (finSumFinEquiv (m := 2) (n := 2)).symm.trans (Equiv.sumComm _ _),
    (Equiv.swap 1 2).trans (finSumFinEquiv (m := 2) (n := 2)).symm,
    (Equiv.swap 1 2).trans (finSumFinEquiv (m := 2) (n := 2)).symm]

def bandInterval : Fin 6 → Fin 9 := ![1,3,4,4,7,7]
def gapInterval : Fin 6 → Fin 9 := ![0,2,3,5,6,8]

def spectatorJump (κ : ℂ) : Fin 6 → Mat2 :=
  ![1, !![κ^2,0; 0,1], !![0,1; κ⁻¹^2,0], !![0,1; κ⁻¹^2,0], 1, 1]

def spectatorUpper (κ : ℂ) : Fin 6 → Mat2 :=
  ![1, !![κ,0; 0,1], 1, 1, 1, 1]

def spectatorLower (κ : ℂ) : Fin 6 → Mat2 :=
  ![1, !![κ⁻¹,0; 0,1], !![0,κ^2; 1,0], !![0,κ^2; 1,0], 1, 1]

theorem spectator_unit (k : Fin 6) {κ : ℂ} (hκ : κ ≠ 0) :
    IsUnit (spectatorUpper κ k) ∧ IsUnit (spectatorLower κ k) := by
  constructor <;> apply (Matrix.isUnit_iff_isUnit_det _).mpr <;>
    fin_cases k <;> simp [spectatorUpper, spectatorLower, Matrix.det_fin_two, hκ]

theorem spectator_relation (k : Fin 6) {κ : ℂ} (hκ : κ ≠ 0) :
    spectatorUpper κ k = spectatorLower κ k * spectatorJump κ k := by
  fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [spectatorUpper, spectatorLower, spectatorJump, Matrix.mul_apply, Fin.sum_univ_two, hκ]
    <;> field_simp <;> ring

def physicalBandWeight (P : Parameters) (o : Offset P) (parity : Fin 2) (t z : ℂ) : Fin 6 → ℂ :=
  ![offsetRow P o 0 z * leftWeight P o parity z, 1, offsetColumn P o z, offsetColumn P o z,
    offsetRow P o 0 z * rightWeight t z, offsetRow P o 0 z * rightWeight t z]

set_option maxHeartbeats 1200000 in
theorem placed_band_jump (P : Parameters) (o : Offset P) (parity : Fin 2) (κ t z : ℂ) (k : Fin 6) :
    place (sheetPlacement k) (activeBandMatrix κ (physicalBandWeight P o parity t z k) k)
      (spectatorJump κ k) = monomial (weights P o parity κ t) (bandInterval k) z := by
  ext r a
  change (Matrix.fromBlocks _ 0 0 _) (sheetPlacement k r) (sheetPlacement k a) =
    (if r = Ends.sheet (bandInterval k) a then weights P o parity κ t (bandInterval k) a z else 0)
  fin_cases k <;> fin_cases r <;> fin_cases a <;>
    norm_num [sheetPlacement, activeBandMatrix, physicalBandWeight, spectatorJump, bandInterval,
      Ends.sheet, weights, Equiv.swap_apply_def, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks]

set_option maxHeartbeats 1200000 in
theorem placed_gap_jump (P : Parameters) (o : Offset P) (parity : Fin 2) (κ t z : ℂ) (k : Fin 6) :
    place (sheetPlacement k)
      (activeGapMatrix κ (intervalOffsetRow P o 2 0 z) (intervalOffsetRow P o 2 1 z) k)
      (spectatorJump κ k) = monomial (weights P o parity κ t) (gapInterval k) z := by
  ext r a
  change (Matrix.fromBlocks _ 0 0 _) (sheetPlacement k r) (sheetPlacement k a) =
    (if r = Ends.sheet (gapInterval k) a then weights P o parity κ t (gapInterval k) a z else 0)
  fin_cases k <;> fin_cases r <;> fin_cases a <;>
    norm_num [sheetPlacement, activeGapMatrix, spectatorJump, gapInterval,
      Ends.sheet, weights, Equiv.swap_apply_def, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
