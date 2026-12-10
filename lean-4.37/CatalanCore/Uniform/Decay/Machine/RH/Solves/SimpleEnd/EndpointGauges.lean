module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ModelGauges
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.SixEnds

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix
open scoped Matrix.Norms.Operator

def upperCoefficients (κ w d₀ d₁ : ℂ) : Fin 6 → ℂ × ℂ :=
  ![(1,-w), (κ⁻¹*d₁,-κ*d₀), (κ,-w), (κ,w), (κ⁻¹,-κ*w), (1,w)]

def lowerCoefficients (κ w d₀ d₁ : ℂ) : Fin 6 → ℂ × ℂ :=
  ![(1,-w), (κ*d₀,κ*d₁), (κ⁻¹,-w), (κ⁻¹,w), (κ,-κ⁻¹*w), (1,w)]

def upperGauge (k : Fin 6) (κ w d₀ d₁ : ℂ) : Mat2 :=
  !![(upperCoefficients κ w d₀ d₁ k).1, 0; 0, (upperCoefficients κ w d₀ d₁ k).2]

def lowerGauge (k : Fin 6) (κ w d₀ d₁ : ℂ) : Mat2 :=
  !![(lowerCoefficients κ w d₀ d₁ k).1, 0; 0, (lowerCoefficients κ w d₀ d₁ k).2]

def activeBandMatrix (κ w : ℂ) : Fin 6 → Mat2 :=
  ![!![0,w; -w⁻¹,0], !![0,1; κ⁻¹^2,0], !![0,κ*w; -κ/w,0],
    !![0,κ*w; -κ/w,0], !![0,w; -w⁻¹,0], !![0,w; -w⁻¹,0]]

def activeGapMatrix (κ d₀ d₁ : ℂ) : Fin 6 → Mat2 :=
  ![1, !![κ⁻¹^2*d₁/d₀,0; 0,-d₀/d₁], !![κ^2,0; 0,1],
    !![κ^2,0; 0,1], !![κ⁻¹^2,0; 0,κ^2], 1]

theorem endpoint_gauge_nonzero (k : Fin 6) {κ w d₀ d₁ : ℂ}
    (hκ : κ ≠ 0) (hw : w ≠ 0) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    (upperCoefficients κ w d₀ d₁ k).1 ≠ 0 ∧ (upperCoefficients κ w d₀ d₁ k).2 ≠ 0 ∧
      (lowerCoefficients κ w d₀ d₁ k).1 ≠ 0 ∧ (lowerCoefficients κ w d₀ d₁ k).2 ≠ 0 := by
  fin_cases k <;> simp [upperCoefficients, lowerCoefficients, hκ, hw, h₀, h₁]

theorem endpoint_gauge_unit (k : Fin 6) {κ w d₀ d₁ : ℂ}
    (hκ : κ ≠ 0) (hw : w ≠ 0) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    IsUnit (upperGauge k κ w d₀ d₁) ∧ IsUnit (lowerGauge k κ w d₀ d₁) := by
  obtain ⟨hu₀, hu₁, hl₀, hl₁⟩ := endpoint_gauge_nonzero k hκ hw h₀ h₁
  exact ⟨diagonal_unit hu₀ hu₁, diagonal_unit hl₀ hl₁⟩

set_option maxHeartbeats 600000 in
theorem endpoint_band_transition (k : Fin 6) {κ w d₀ d₁ : ℂ}
    (hκ : κ ≠ 0) (hw : w ≠ 0) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    (lowerGauge k κ w d₀ d₁)⁻¹ * bandSwap (bandRight k) * upperGauge k κ w d₀ d₁ =
      activeBandMatrix κ w k := by
  obtain ⟨_, _, hl₀, hl₁⟩ := endpoint_gauge_nonzero k hκ hw h₀ h₁
  unfold lowerGauge upperGauge
  rw [dressed_band_transition (bandRight k) hl₀ hl₁]
  fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [lowerCoefficients, upperCoefficients, activeBandMatrix, bandRight, hκ, hw, h₀, h₁]
    <;> field_simp <;> ring

set_option maxHeartbeats 600000 in
theorem endpoint_gap_transition (k : Fin 6) {κ w d₀ d₁ : ℂ}
    (hκ : κ ≠ 0) (hw : w ≠ 0) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    (lowerGauge k κ w d₀ d₁)⁻¹ * upperGauge k κ w d₀ d₁ = activeGapMatrix κ d₀ d₁ k := by
  obtain ⟨_, _, hl₀, hl₁⟩ := endpoint_gauge_nonzero k hκ hw h₀ h₁
  unfold lowerGauge upperGauge
  rw [dressed_gap_transition hl₀ hl₁]
  fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [lowerCoefficients, upperCoefficients, activeGapMatrix, hκ, hw, h₀, h₁]
    <;> field_simp <;> ring

theorem endpoint_band_factor (k : Fin 6) {κ w d₀ d₁ : ℂ}
    (hκ : κ ≠ 0) (hw : w ≠ 0) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    lowerGauge k κ w d₀ d₁ * activeBandMatrix κ w k =
      bandSwap (bandRight k) * upperGauge k κ w d₀ d₁ := by
  rw [← endpoint_band_transition k hκ hw h₀ h₁]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (endpoint_gauge_unit k hκ hw h₀ h₁).2)]
  simp

theorem endpoint_gap_factor (k : Fin 6) {κ w d₀ d₁ : ℂ}
    (hκ : κ ≠ 0) (hw : w ≠ 0) (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    lowerGauge k κ w d₀ d₁ * activeGapMatrix κ d₀ d₁ k = upperGauge k κ w d₀ d₁ := by
  rw [← endpoint_gap_transition k hκ hw h₀ h₁, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (endpoint_gauge_unit k hκ hw h₀ h₁).2)]
  simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
