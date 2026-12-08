module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.TipLocal
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Filter Topology
 theorem square_jet {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0=0) (c : ℂ) :
    let f : ℂ → ℂ := fun ζ => c+(u ζ)^2
    AnalyticAt ℂ f 0 ∧ deriv f 0=0 ∧
      HasDerivAt (deriv f) (2*(deriv u 0)^2) 0 := by
  let f : ℂ → ℂ := fun ζ => c+(u ζ)^2
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.fun_add (hu.fun_pow 2)
  have he : deriv f =ᶠ[𝓝 (0:ℂ)] (fun ζ => 2*u ζ*deriv u ζ) := by
    filter_upwards [hu.eventually_analyticAt] with ζ hζ
    have hd := (hζ.differentiableAt.hasDerivAt.fun_pow 2).const_add c
    simpa only [f, show (2:ℕ)-1=1 from rfl, pow_one, Nat.cast_ofNat] using hd.deriv
  have hzero : deriv f 0=0 := by rw [he.eq_of_nhds,hu0,mul_zero,zero_mul]
  have hd := ((hu.differentiableAt.hasDerivAt.const_mul 2).fun_mul hu.deriv.differentiableAt.hasDerivAt)
  have hd' : HasDerivAt (fun ζ => 2*u ζ*deriv u ζ) (2*(deriv u 0)^2) 0 := by
    convert hd using 1
    rw [hu0]
    ring
  exact ⟨hf,hzero,hd'.congr_of_eventuallyEq he⟩
#print axioms square_jet
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc

