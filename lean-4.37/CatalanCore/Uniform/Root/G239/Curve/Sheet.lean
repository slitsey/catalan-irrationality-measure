module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-- A root isolated in a moving disc agrees with a continuous sheet
everywhere on a connected parameter space once it agrees at one point. -/
theorem sheet_eq_of_one_point
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (Q : T → ℂ → ℂ) (v u y : T → ℂ) (r : ℝ) (t0 : T)
    (hv : Continuous v) (hu : Continuous u) (hy : Continuous y)
    (hinterior : ∀ t, ‖u t - v t‖ < r)
    (hroot : ∀ t, Q t (y t) = 0)
    (hunique : ∀ t z, Q t z = 0 → ‖z - v t‖ ≤ r → z = u t)
    (h0 : y t0 = u t0) : ∀ t, y t = u t := by
  have heq : {t | y t = u t} = {t | ‖y t - v t‖ < r} := by
    ext t
    constructor
    · intro ht
      change y t = u t at ht
      change ‖y t - v t‖ < r
      rw [ht]
      exact hinterior t
    · intro ht
      exact hunique t (y t) (hroot t) ht.le
  have hopen : IsOpen {t | y t = u t} := by
    rw [heq]
    exact isOpen_lt (hy.sub hv).norm continuous_const
  have hclosed : IsClosed {t | y t = u t} := isClosed_eq hy hu
  have hall : {t | y t = u t} = Set.univ :=
    (show IsClopen {t | y t = u t} from ⟨hclosed, hopen⟩).eq_univ ⟨t0, h0⟩
  intro t
  have ht : t ∈ {t | y t = u t} := hall ▸ Set.mem_univ t
  exact ht

#print axioms sheet_eq_of_one_point

end CatalanCore.Uniform.Root.G239.Curve
