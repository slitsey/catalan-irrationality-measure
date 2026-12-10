module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.GaugeAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.AiryFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.QuarterBranch

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def modelAt (k : Fin 6) (κ : ℂ) (f w d₀ d₁ : ℂ → ℂ) (z : ℂ) : Mat :=
  if 0 ≤ z.im then
    place (sheetPlacement k) (modelCore (f z) * upperGauge k κ (w z) (d₀ z) (d₁ z)) (spectatorUpper κ k)
  else
    place (sheetPlacement k) (modelCore (f z) * lowerGauge k κ (w z) (d₀ z) (d₁ z)) (spectatorLower κ k)

theorem modelAt_unit (k : Fin 6) {κ : ℂ} {f w d₀ d₁ : ℂ → ℂ} {z : ℂ}
    (hκ : κ ≠ 0) (hf : f z ≠ 0) (hw : w z ≠ 0) (h₀ : d₀ z ≠ 0) (h₁ : d₁ z ≠ 0) :
    IsUnit (modelAt k κ f w d₀ d₁ z) := by
  obtain ⟨hu, hl⟩ := endpoint_gauge_unit k hκ hw h₀ h₁
  obtain ⟨hbu, hbl⟩ := spectator_unit k hκ
  unfold modelAt
  split_ifs
  · exact place_unit _ ((modelCore_unit hf).mul hu) hbu
  · exact place_unit _ ((modelCore_unit hf).mul hl) hbl

theorem modelAt_analytic (k : Fin 6) (κ : ℂ) {f w d₀ d₁ : ℂ → ℂ} {z : ℂ}
    (hz : z.im ≠ 0) (hf : AnalyticAt ℂ f z) (hs : f z ∈ Complex.slitPlane)
    (hw : AnalyticAt ℂ w z) (h₀ : AnalyticAt ℂ d₀ z) (h₁ : AnalyticAt ℂ d₁ z) :
    AnalyticAt ℂ (modelAt k κ f w d₀ d₁) z := by
  obtain ⟨hu, hl⟩ := endpoint_gauge_analytic k κ hw h₀ h₁
  have hc := modelCore_analytic hf hs
  rcases lt_or_gt_of_ne hz with hn | hp
  · have he : (fun x => place (sheetPlacement k)
        (modelCore (f x) * lowerGauge k κ (w x) (d₀ x) (d₁ x)) (spectatorLower κ k)) =ᶠ[𝓝 z]
        modelAt k κ f w d₀ d₁ := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hn] with x hx
      simp [modelAt, not_le.mpr hx]
    exact (place_analytic _ (hc.mul hl) analyticAt_const).congr he
  · have he : (fun x => place (sheetPlacement k)
        (modelCore (f x) * upperGauge k κ (w x) (d₀ x) (d₁ x)) (spectatorUpper κ k)) =ᶠ[𝓝 z]
        modelAt k κ f w d₀ d₁ := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp] with x hx
      simp [modelAt, hx.le]
    exact (place_analytic _ (hc.mul hu) analyticAt_const).congr he

def physicalModel (P : Parameters) (k : Fin 6) (f : ℂ → ℂ)
    (κ t : ℂ) (o : Offset P) (parity : Fin 2) : ℂ → Mat :=
  modelAt k κ f (fun z => physicalBandWeight P o parity t z k)
    (endpointD k P o 0) (endpointD k P o 1)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
