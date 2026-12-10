module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameGerms

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem row_quotient_boundary_germ {F G J : ℂ → Mat} {v w : ℂ → Fin 4 → ℂ} {x : ℂ}
    (hG : AnalyticAt ℂ G x) (hGu : IsUnit (G x)) (hw : AnalyticAt ℂ w x)
    (hFu : ∀ᶠ z in 𝓝 x, z.im ≠ 0 → IsUnit (F z))
    (hF : ∀ᶠ z in 𝓝 x, (0 < z.im → F z = G z) ∧
      (z.im < 0 → F z * J z = G z))
    (hv : ∀ᶠ z in 𝓝 x, (0 < z.im → v z = w z) ∧
      (z.im < 0 → v z ᵥ* J z = w z)) :
    ∃ q : ℂ → Fin 4 → ℂ, AnalyticAt ℂ q x ∧
      ∀ᶠ z in 𝓝 x, z.im ≠ 0 → v z ᵥ* (F z)⁻¹ = q z := by
  have hnear : ∀ᶠ z in 𝓝 x, IsUnit (G z) :=
    hG.continuousAt.eventually (Units.isOpen.mem_nhds hGu)
  refine ⟨fun z => w z ᵥ* (G z)⁻¹,
    frame_row_product_analytic hw (analyticAt_matrix_inv hG hGu), ?_⟩
  filter_upwards [hnear, hFu, hF, hv] with z hGu hFu hF hv
  intro him
  rcases lt_or_gt_of_ne him with hneg | hpos
  · exact frame_row_cancel (hFu him) hGu (hF.2 hneg) (hv.2 hneg)
  · rw [hF.1 hpos, hv.1 hpos]

theorem off_real_germ_extension {U : Set ℂ} {f : ℂ → Fin 4 → ℂ}
    (hg : ∀ x ∈ U, ∃ g : ℂ → Fin 4 → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, z.im ≠ 0 → f z = g z) :
    ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h U ∧
      ∀ x ∈ U, x.im ≠ 0 → h x = f x := by
  let h : ℂ → Fin 4 → ℂ := fun z a => extendFrom {w : ℂ | w.im ≠ 0} (fun w => f w a) z
  have ha : ∀ a, ∀ x ∈ U, AnalyticAt ℂ (fun z => h z a) x := by
    intro a
    apply analytic_extend_off_real
    intro x hx
    obtain ⟨g, hga, he⟩ := hg x hx
    refine ⟨fun z => g z a, analyticAt_pi_iff.mp hga a, ?_⟩
    filter_upwards [he] with z hz
    intro him
    exact congrFun (hz him) a
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    exact (AnalyticAt.pi (fun a => ha a x hx)).differentiableAt.differentiableWithinAt
  · intro x hx him
    obtain ⟨g, hga, he⟩ := hg x hx
    have he0 : f x = g x := he.self_of_nhds him
    ext a
    apply extendFrom_eq (dense_nonreal x)
    have ht := (analyticAt_pi_iff.mp hga a).continuousAt.continuousWithinAt
      (s := {w : ℂ | w.im ≠ 0})
    rw [he0]
    apply Filter.Tendsto.congr' _ ht
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz himz
    exact (congrFun (hz himz) a).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
