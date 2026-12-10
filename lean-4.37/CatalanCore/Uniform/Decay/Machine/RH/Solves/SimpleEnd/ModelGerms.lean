module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.WeightedModel

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem modelAt_gap_germ (k : Fin 6) {κ : ℂ} {f w d₀ d₁ : ℂ → ℂ} {x : ℝ}
    (hκ : κ ≠ 0) (hf : AnalyticAt ℂ f (x : ℂ)) (hfx : 0 < (f x).re)
    (hw : AnalyticAt ℂ w (x : ℂ)) (h₀ : AnalyticAt ℂ d₀ (x : ℂ)) (h₁ : AnalyticAt ℂ d₁ (x : ℂ))
    (hw0 : w x ≠ 0) (h₀0 : d₀ x ≠ 0) (h₁0 : d₁ x ≠ 0) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → modelAt k κ f w d₀ d₁ z = G z) ∧
      (z.im < 0 → modelAt k κ f w d₀ d₁ z *
        place (sheetPlacement k) (activeGapMatrix κ (d₀ z) (d₁ z) k) (spectatorJump κ k) = G z) := by
  let G : ℂ → Mat := fun z => place (sheetPlacement k)
    (modelCore (f z) * upperGauge k κ (w z) (d₀ z) (d₁ z)) (spectatorUpper κ k)
  have hgu := (endpoint_gauge_analytic k κ hw h₀ h₁).1
  have hc := modelCore_analytic hf (Or.inl hfx)
  refine ⟨G, place_analytic _ (hc.mul hgu) analyticAt_const, ?_⟩
  filter_upwards [hw.continuousAt.eventually_ne hw0, h₀.continuousAt.eventually_ne h₀0,
    h₁.continuousAt.eventually_ne h₁0] with z hzw hz₀ hz₁
  constructor
  · intro him
    simp only [modelAt, him.le, ite_true, G]
  · intro him
    simp only [modelAt, not_le.mpr him, ite_false]
    rw [place_mul, Matrix.mul_assoc, endpoint_gap_factor k hκ hzw hz₀ hz₁,
      ← spectator_relation k hκ]

set_option maxHeartbeats 600000 in
theorem modelAt_band_germ (k : Fin 6) {κ : ℂ} {f w d₀ d₁ : ℂ → ℂ} {x : ℝ}
    (hκ : κ ≠ 0) (hf : AnalyticAt ℂ f (x : ℂ)) (hfx : (f x).re < 0)
    (hw : AnalyticAt ℂ w (x : ℂ)) (h₀ : AnalyticAt ℂ d₀ (x : ℂ)) (h₁ : AnalyticAt ℂ d₁ (x : ℂ))
    (hw0 : w x ≠ 0) (h₀0 : d₀ x ≠ 0) (h₁0 : d₁ x ≠ 0)
    (hup : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im →
      if bandRight k then (f z).im < 0 else 0 < (f z).im)
    (hlo : ∀ᶠ z in 𝓝 (x : ℂ), z.im < 0 →
      if bandRight k then 0 < (f z).im else (f z).im < 0) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → modelAt k κ f w d₀ d₁ z = G z) ∧
      (z.im < 0 → modelAt k κ f w d₀ d₁ z *
        place (sheetPlacement k) (activeBandMatrix κ (w z) k) (spectatorJump κ k) = G z) := by
  let q : ℂ → Mat2 := fun z => quarterGauge (-f z)
  let G : ℂ → Mat := fun z => place (sheetPlacement k)
    (q z * branchHalf (bandRight k) * AiryProof.normalization *
      upperGauge k κ (w z) (d₀ z) (d₁ z)) (spectatorUpper κ k)
  have hneg : -f x ∈ Complex.slitPlane := Or.inl (by simpa using neg_pos.mpr hfx)
  have hq : AnalyticAt ℂ q x := quarterGauge_analytic hf.neg hneg
  have hgu := (endpoint_gauge_analytic k κ hw h₀ h₁).1
  refine ⟨G, place_analytic _ (((hq.mul analyticAt_const).mul analyticAt_const).mul hgu)
    analyticAt_const, ?_⟩
  filter_upwards [hw.continuousAt.eventually_ne hw0, h₀.continuousAt.eventually_ne h₀0,
    h₁.continuousAt.eventually_ne h₁0, hup, hlo] with z hzw hz₀ hz₁ hzu hzl
  constructor
  · intro him
    simp only [modelAt, him.le, ite_true, modelCore]
    rw [quarterGauge_via_neg (bandRight k) (hzu him)]
  · intro him
    have hs : if !bandRight k then (f z).im < 0 else 0 < (f z).im := by
      cases hr : bandRight k <;> simpa [hr] using hzl him
    simp only [modelAt, not_le.mpr him, ite_false, modelCore]
    rw [quarterGauge_via_neg (!bandRight k) hs, place_mul, ← spectator_relation k hκ]
    change place _ (((q z * branchHalf (!bandRight k)) * AiryProof.normalization *
      lowerGauge k κ (w z) (d₀ z) (d₁ z)) * activeBandMatrix κ (w z) k) _ = G z
    congr 1
    change ((q z * branchHalf (!bandRight k)) * AiryProof.normalization *
      lowerGauge k κ (w z) (d₀ z) (d₁ z)) * activeBandMatrix κ (w z) k =
      q z * branchHalf (bandRight k) * AiryProof.normalization * upperGauge k κ (w z) (d₀ z) (d₁ z)
    calc
      _ = q z * branchHalf (!bandRight k) * AiryProof.normalization *
          (lowerGauge k κ (w z) (d₀ z) (d₁ z) * activeBandMatrix κ (w z) k) := by noncomm_ring
      _ = q z * branchHalf (!bandRight k) * AiryProof.normalization *
          (bandSwap (bandRight k) * upperGauge k κ (w z) (d₀ z) (d₁ z)) := by
            rw [endpoint_band_factor k hκ hzw hz₀ hz₁]
      _ = q z * branchHalf (!bandRight k) *
          (AiryProof.normalization * bandSwap (bandRight k)) * upperGauge k κ (w z) (d₀ z) (d₁ z) := by noncomm_ring
      _ = q z * branchHalf (!bandRight k) *
          (quarterTurn (bandRight k) * AiryProof.normalization) * upperGauge k κ (w z) (d₀ z) (d₁ z) := by
            rw [quarterTurn_connection]
      _ = q z * (branchHalf (!bandRight k) * quarterTurn (bandRight k)) *
          AiryProof.normalization * upperGauge k κ (w z) (d₀ z) (d₁ z) := by noncomm_ring
      _ = _ := by rw [← branchHalf_connection]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
