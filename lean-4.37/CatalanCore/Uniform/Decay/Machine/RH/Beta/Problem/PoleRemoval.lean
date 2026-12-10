module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.OffRealExtension

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set

theorem analytic_germ_of_offReal_pole_vanish {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | z.im ≠ 0}) {c : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hc : (c : ℂ) ∈ U)
    (hboundary : ∀ x : ℝ, (x : ℂ) ∈ U → x ≠ c → ∃ F : ℂ → ℂ,
      AnalyticAt ℂ F (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → f z = F z)
    (hzero : Tendsto (fun z : ℂ => (z - (c : ℂ)) * f z)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (c : ℂ) ∧
      ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → f z = F z := by
  let g : ℂ → ℂ := fun z => (z - (c : ℂ)) * f z
  let G : ℂ → ℂ := extendFrom {z : ℂ | z.im ≠ 0} g
  have hg : DifferentiableOn ℂ g {z | z.im ≠ 0} := (differentiableOn_id.sub_const _).mul hf
  have hG : DifferentiableOn ℂ G U := by
    apply differentiableOn_offReal_extension_of_limits hg hU
    intro x hx
    by_cases hxc : x = c
    · subst x
      exact ⟨0, hzero⟩
    · obtain ⟨F, hF, hrel⟩ := hboundary x hx hxc
      have hprod : AnalyticAt ℂ (fun z : ℂ => (z - (c : ℂ)) * F z) (x : ℂ) :=
        (analyticAt_id.sub analyticAt_const).mul hF
      refine ⟨((x : ℂ) - c) * F (x : ℂ), tendsto_offReal_of_analytic_germ hprod ?_⟩
      filter_upwards [hrel] with z hz
      intro hi
      dsimp only [g]
      rw [hz hi]
  have hG0 : G (c : ℂ) = 0 := extendFrom_eq (dense_offReal (c : ℂ)) hzero
  have hGa : AnalyticAt ℂ G (c : ℂ) := hG.analyticAt (hU.mem_nhds hc)
  refine ⟨dslope G (c : ℂ), hGa.dslope _, Eventually.of_forall (fun z hz => ?_)⟩
  have hzc : z ≠ (c : ℂ) := by intro he; apply hz; simp [he]
  rw [dslope_of_ne G hzc, slope_def_field, hG0, sub_zero]
  rw [show G z = g z from extendFrom_offReal_eq hg hz]
  dsimp only [g]
  field_simp [sub_ne_zero.mpr hzc]

#print axioms analytic_germ_of_offReal_pole_vanish

end CatalanCore.Uniform.Decay.Machine.RH.Beta
