module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Identify
public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric

theorem phase_of_meet_witness {a b y y' φ : ℂ → ℂ} {e : ℝ}
    (hb : AnalyticAt ℂ b (e : ℂ))
    (hmeet : ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im →
      y z = a z + b z * (z - e) ^ (1 / 2 : ℂ) ∧
      y' z = a z - b z * (z - e) ^ (1 / 2 : ℂ))
    (hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (e : ℂ))
    (hφ0 : φ e = 0)
    (hφd : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt φ (y z - y' z) z) :
    ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → φ z = localPhase b e z := by
  have hmeet' : ∀ᶠ z in 𝓝 (e : ℂ), z ≠ (e : ℂ) → 0 ≤ z.im →
      y z = a z + b z * (z - e) ^ (1 / 2 : ℂ) ∧
      y' z = a z - b z * (z - e) ^ (1 / 2 : ℂ) := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hmeet
  obtain ⟨r, hr, hbr⟩ := hb.exists_ball_analyticOnNhd
  have hball : ∀ᶠ z in 𝓝 (e : ℂ), z ∈ ball (e : ℂ) r := ball_mem_nhds (e : ℂ) hr
  have hn := hball.and (hmeet'.and hφd)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hn
  have hbd : AnalyticOnNhd ℂ b (ball (e : ℂ) δ) := fun z hz => hbr z (hδsub hz).1
  have hder : ∀ z ∈ ball (e : ℂ) δ ∩ {z : ℂ | 0 < z.im},
      HasDerivAt φ (2 * b z * (z - e) ^ (1 / 2 : ℂ)) z := by
    intro z hz
    have hzne : z ≠ (e : ℂ) := by
      intro h
      have hh := hz.2
      simp [h] at hh
    have hp := (hδsub hz.1).2.1 hzne hz.2.le
    have heq : y z - y' z = 2 * b z * (z - e) ^ (1 / 2 : ℂ) := by
      rw [hp.1, hp.2]
      ring
    simpa only [heq] using (hδsub hz.1).2.2 hz.2
  have hident := phase_eq_localPhase hδ hbd hφc hφ0 hder
  filter_upwards [ball_mem_nhds (e : ℂ) hδ] with z hz
  intro hzim
  exact hident ⟨hz, hzim⟩

theorem coordinate_of_meet {y y' φ : ℂ → ℂ} {e : ℝ}
    (hm : MeetAt (1 / 2) e y y')
    (hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (e : ℂ))
    (hφ0 : φ e = 0)
    (hφd : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt φ (y z - y' z) z) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → (4 / 9 : ℂ) * f z ^ 3 = φ z ^ 2 := by
  rcases hm with ⟨a, b, ha, hb, hb0, hmeet⟩
  have hident := phase_of_meet_witness hb hmeet hφc hφ0 hφd
  obtain ⟨f, hf, hfe, hdf, hcoord⟩ := exists_localPhase_cubic_coordinate hb hb0
  refine ⟨f, hf, hfe, hdf, ?_⟩
  filter_upwards [hcoord, hident] with z hz hident
  intro hzim
  rw [hident hzim]
  exact hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
