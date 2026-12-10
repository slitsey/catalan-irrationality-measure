module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ConeDomain
public import CatalanCore.Uniform.Decay.Class.ClassDCarrier
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class Filter Set
open scoped Topology

theorem moment_differentiable_off_axis (D : ClassDRationalDesign) (a b : ℕ)
    {z : ℂ} (hz : z.im ≠ 0) : DifferentiableAt ℂ (D.periodicMoment a b) z := by
  have hnat (k : ℕ) : z ≠ (k : ℂ) := fun h => hz (by simpa using congrArg Complex.im h)
  exact D.periodicMoment_differentiableAt a b (D.periodic_sin_ne_of_im hz) (hnat a) (hnat b)

theorem moment_coneDomain (D : ClassDRationalDesign) (a b : ℕ) {x : ℝ} (hx : x < 0)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    ∃ δ > (0 : ℝ), ∀ B σ : ℝ, DifferentiableOn ℂ (D.periodicMoment a b) (coneTube x B δ σ) := by
  have hsin (j : Fin D.poleCount) : ∀ᶠ z : ℂ in 𝓝 (x : ℂ),
      Complex.sin ((Real.pi : ℂ) * (z + ((D.pole j).offset : ℝ))) ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) *
      (z + ((D.pole j).offset : ℝ)))) (x : ℂ) from by fun_prop).eventually_ne
        (D.periodic_sin_ne_at_crossing hclear j)
  have hnat (k : ℕ) : (x : ℂ) ≠ (k : ℂ) := by
    intro h
    have he : x = (k : ℝ) := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnear : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), DifferentiableAt ℂ (D.periodicMoment a b) z := by
    filter_upwards [Filter.eventually_all.2 hsin,
      continuous_id.continuousAt.eventually_ne (hnat a),
      continuous_id.continuousAt.eventually_ne (hnat b)] with z hs ha hb
    exact D.periodicMoment_differentiableAt a b hs ha hb
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ, hδ, fun B σ => differentiableOn_coneTube (fun z hz => moment_differentiable_off_axis D a b hz) ?_⟩
  exact fun z hz => (hball hz).differentiableWithinAt

end CatalanCore.Uniform.Decay.Machine.Lowner
