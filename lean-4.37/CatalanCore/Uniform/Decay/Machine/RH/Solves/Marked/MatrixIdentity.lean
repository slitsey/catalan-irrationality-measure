module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Reflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameGerms

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology
open scoped Matrix.Norms.Operator

theorem analytic_matrix_germs_eq_of_real {f g : ℂ → Mat} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) (hg : AnalyticAt ℂ g (x : ℂ))
    (he : ∀ᶠ y : ℝ in 𝓝 x, f (y : ℂ) = g (y : ℂ)) : f =ᶠ[𝓝 (x : ℂ)] g := by
  have hall : ∀ r a : Fin 4, ∀ᶠ z in 𝓝 (x : ℂ), f z r a = g z r a := by
    intro r a
    apply analytic_germs_eq_of_real (SimpleEnd.frame_entry_analytic hf r a)
      (SimpleEnd.frame_entry_analytic hg r a)
    filter_upwards [he] with y hy
    exact congrArg (fun A : Mat => A r a) hy
  have h : ∀ᶠ z in 𝓝 (x : ℂ), ∀ r a : Fin 4, f z r a = g z r a := by
    rw [Filter.eventually_all]
    intro r
    rw [Filter.eventually_all]
    exact hall r
  filter_upwards [h] with z hz
  ext r a
  exact hz r a

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
