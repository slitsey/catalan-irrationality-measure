module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PhaseBoundary
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Metric CatalanMeasure.Parametric

def boundaryPhase {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k)
    (j : ℕ) (x : ℝ) : ℂ :=
  ((P.n0*j : ℝ) : ℂ)/2*(C.g (activeFirst k) x-C.g (activeSecond k) x-E.A x)

theorem EndDisc.boundaryPhase_re {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius)
    (hband : x ∈ C.interval (bandInterval k)) : (boundaryPhase E j x).re = 0 := by
  have he : boundaryPhase E j x = (j : ℂ)*
      ((P.n0 : ℂ)/2*(C.g (activeFirst k) x-C.g (activeSecond k) x-E.A x)) := by
    unfold boundaryPhase
    push_cast
    ring
  rw [he,Complex.mul_re,B.band_phase_real_zero hx hband]
  simp

theorem EndDisc.boundaryPhase_star {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius)
    (hband : x ∈ C.interval (bandInterval k)) : star (boundaryPhase E j x) = -boundaryPhase E j x := by
  apply Complex.ext <;> simp [Complex.star_def,B.boundaryPhase_re j hx hband]

theorem reflected_boundaryPhase {P : Parameters} {C : Curve P} {k : Fin 6}
    (E : EndpointPhases C k) (j : ℕ) (x : ℝ) :
    ((P.n0*j : ℝ) : ℂ)/2*(star (C.g (activeFirst k) x)-star (C.g (activeSecond k) x)-star (E.A x)) =
      star (boundaryPhase E j x) := by
  simp [boundaryPhase,Complex.star_def]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
