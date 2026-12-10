module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Normed.Group.Continuity

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set

theorem continuous_root_identification {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {U f g : X → ℂ} {P : X → ℂ → Prop} {r : ℝ}
    (hU : Continuous U) (hf : Continuous f) (hg : Continuous g)
    (hstrict : ∀ x,‖g x-U x‖<r)
    (hunique : ∀ x y,‖y-U x‖≤r → P x y → y=g x)
    (hroot : ∀ x,P x (f x)) (x₀ : X) (hstart : f x₀=g x₀) : f=g := by
  let E := {x | f x=g x}
  have he : E={x | ‖f x-U x‖<r} := by
    ext x
    constructor
    · intro hx
      change f x=g x at hx
      change ‖f x-U x‖<r
      rw [hx]
      exact hstrict x
    · intro hx
      exact hunique x (f x) hx.le (hroot x)
  have hcl : IsClopen E := ⟨isClosed_eq hf hg,by
    rw [he]
    exact isOpen_lt (hf.sub hU).norm continuous_const⟩
  have hall : E=univ := hcl.eq_univ ⟨x₀,hstart⟩
  funext x
  have hx : x∈E := by rw [hall]; trivial
  exact hx

#print axioms continuous_root_identification
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
