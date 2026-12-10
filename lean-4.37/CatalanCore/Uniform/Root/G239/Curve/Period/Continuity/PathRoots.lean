module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.RootCovering
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial

/-- A family of individually continuous root paths is jointly continuous once its initial
root is continuous. The simple-root covering prevents the labels from changing. -/
theorem continuous_root_paths {T : Type*} [TopologicalSpace T]
    (F : T × unitInterval → ℂ[X])
    (hcoeff : ∀ i < 5, Continuous (fun q => (F q).coeff i))
    (hdeg : ∀ q, (F q).natDegree = 4) (hsep : ∀ q, (F q).Separable)
    (r : unitInterval × T → ℂ) (hroot : ∀ q, (F (q.2,q.1)).eval (r q) = 0)
    (hstart : Continuous (fun t => r (0,t)))
    (hpaths : ∀ t, Continuous (fun s => r (s,t))) : Continuous r := by
  let E := {q : (T × unitInterval) × ℂ // (F q.1).eval q.2 = 0}
  let p : E → T × unitInterval := fun q => q.val.1
  have hp : IsCoveringMap p := quartic_family_root_covering F hcoeff hdeg hsep
  let g : unitInterval × T → E := fun q => ⟨((q.2,q.1),r q),hroot q⟩
  have h0 : Continuous (fun t => g (0,t)) :=
    ((continuous_id.prodMk continuous_const).prodMk hstart).subtype_mk _
  have hpaths' (t : T) : Continuous (fun s => g (s,t)) :=
    ((continuous_const.prodMk continuous_id).prodMk (hpaths t)).subtype_mk _
  have hg : Continuous g := hp.isLocalHomeomorph.continuous_lift hp.isSeparatedMap
    ⟨Prod.swap,continuous_swap⟩ (g := g) rfl h0 hpaths'
  exact continuous_snd.comp (continuous_subtypeVal.comp hg)
end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity

