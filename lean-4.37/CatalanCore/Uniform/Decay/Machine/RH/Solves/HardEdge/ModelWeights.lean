module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelBoundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Weight
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelRows
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Nonzero

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem intervalSq_two (z : ℂ) : intervalSq 2 z = contourRoot false z := by
  simp [intervalSq, contourRoot, Beta.cutSq, Complex.sqrt, add_comm, one_div]

/-- The physical offset ratios on the first gap are powers of its continued root. -/
theorem gap_offset_ratios (P : Parameters) (o : Offset P) {z : ℂ}
    (hz : z ≠ 0) (hz1 : z ≠ 1) :
    intervalOffsetRow P o 2 1 z / intervalOffsetRow P o 2 0 z =
      (z + contourRoot false z) ^ (2 * (offset P o).g) ∧
    intervalOffsetRow P o 2 0 z / intervalOffsetRow P o 2 1 z =
      (z + contourRoot false z) ^ (-(2 * (offset P o).g)) := by
  let q := z + contourRoot false z
  let T := (1 - 1 / z) ^ (offset P o).h * z ^ (-(offset P o).C)
  have hq : q ≠ 0 := contourRoot_sum_ne false z
  have hT : T ≠ 0 := mul_ne_zero (zpow_ne_zero _ (Weights.one_sub_inv_ne_zero hz hz1)) (zpow_ne_zero _ hz)
  have h0 : intervalOffsetRow P o 2 0 z = q ^ (-(offset P o).g) * T := by
    simp [intervalOffsetRow, intervalSq_two, q, T, mul_assoc]
  have h1 : intervalOffsetRow P o 2 1 z = q ^ (offset P o).g * T := by
    simp only [intervalOffsetRow, show (1 : Fin 2) ≠ 0 by decide, ite_false, intervalSq_two]
    rw [contourRoot_reciprocal false z]
    simp [q, T, _root_.inv_zpow, _root_.zpow_neg, mul_assoc]
  have hpow := zpow_ne_zero (offset P o).g hq
  have htwo : q ^ (2 * (offset P o).g) = (q ^ (offset P o).g) ^ 2 := by
    rw [mul_comm (2 : ℤ), _root_.zpow_mul, zpow_ofNat]
  rw [h0, h1]
  change _ = q ^ (2 * (offset P o).g) ∧ _ = q ^ (-(2 * (offset P o).g))
  simp only [_root_.zpow_neg, htwo]
  constructor <;> field_simp <;> ring

theorem modelJump_gap_weights (P : Parameters) (o : Offset P) (parity : Fin 2)
    (κ t w d : ℂ) {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    modelJump false (offset P o) (sign P o parity) κ w d (z + contourRoot false z) =
      monomial (weights P o parity κ t) 2 z := by
  obtain ⟨h0, h1⟩ := gap_offset_ratios P o hz hz1
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [modelJump, monomial, Ends.sheet, weights, Matrix.diagonal_apply, mul_div_assoc, h0, h1]
  all_goals simpa only [neg_div, h1, _root_.zpow_neg]

/-- The continued band coefficient is exactly the fixed physical left-band weight. -/
theorem modelJump_band_weights (P : Parameters) (o : Offset P) (parity : Fin 2)
    (κ t : ℂ) {H : ℂ → ℂ} {z : ℂ} (him : z.im < 0)
    (hW : contourPhaseRoot true H z ≠ 0) (hR : rootCoefficient z ≠ 0) :
    modelJump true (offset P o) (sign P o parity) κ (contourPhaseRoot true H z)
      (rowCoefficient (offset P o) H rootCoefficient z) (z + contourRoot true z) =
      monomial (weights P o parity κ t) 1 z := by
  have hsz : Beta.sq z = contourRoot true z := (contourRoot_faces true z).2 him
  have hqz : Beta.z₂ z = z + contourRoot true z := by simp only [Beta.z₂, hsz]
  have hrel : contourPhaseRoot true H z * rootCoefficient z = Beta.sq z * H z / 4 := by
    rw [hsz]
    dsimp [contourPhaseRoot]
    field_simp [hR] <;> ring
  have hmatch := rowCoefficient_matches (offset P o) H rootCoefficient (t := t)
    hW hR (Beta.sq_ne_zero_offReal (ne_of_lt him)) hrel
  rw [hqz] at hmatch
  have hell : 2 * sign P o parity * rowCoefficient (offset P o) H rootCoefficient z /
      (contourPhaseRoot true H z * (z + contourRoot true z) ^ (offset P o).g) =
      offsetRow P o 0 z * leftWeight P o parity z := by
    calc
      _ = sign P o parity * (2 * rowCoefficient (offset P o) H rootCoefficient z /
          (contourPhaseRoot true H z * (z + contourRoot true z) ^ (offset P o).g)) := by ring
      _ = sign P o parity * rawRowWeight (offset P o) t false z := by rw [hmatch]
      _ = _ := by simp [rawRowWeight, offsetRow, leftWeight, div_eq_mul_inv]; ring
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [modelJump, hell, monomial, Ends.sheet, Equiv.swap_apply_def, weights, Seams.rowSwap]
end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
