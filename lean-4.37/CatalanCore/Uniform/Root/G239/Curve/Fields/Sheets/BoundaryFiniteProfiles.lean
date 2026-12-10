module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryProfiles
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.ResidueOrder

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_zero_profiles {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) (k : Fin 4) :
    Tendsto (fun x : ℝ => (x : ℂ)*boundaryValue (y k) x)
      (𝓝[e.interval 3 ∩ {x : ℝ | x ≠ 0}] (0 : ℝ))
      (𝓝 ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) k : ℂ)) := by
  apply boundary_profile_limit (r := y k) (A := fun z => z) (p := 0)
  · simpa only [Complex.ofReal_zero] using hy.mark_zero k
  · intro x hx
    exact exists_upper_boundary_germ h 3 hx.1 hx.2 (y k) (hy.analytic k) (hy.quartic k)
  · intro x _
    exact continuousAt_id

theorem boundary_one_left_profiles {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) (k : Fin 4) :
    Tendsto (fun x : ℝ => ((x-1 : ℝ) : ℂ)*boundaryValue (y k) x) (𝓝[e.interval 5] (1 : ℝ))
      (𝓝 ((![P.h0/P.n0,P.h0/P.n0,0,-AlgebraicData.b2 P] : Fin 4 → ℝ) k : ℂ)) := by
  have hg (x : ℝ) (hx : x ∈ e.interval 5) : HasUpperGerm (y k) x := by
    have hx' : e.s₂<x ∧ x<1 := hx
    have hx0 : x ≠ 0 := by
      rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
      intro he; linarith
    exact exists_upper_boundary_germ h 5 hx hx0 (y k) (hy.analytic k) (hy.quartic k)
  have hh := boundary_profile_limit (r := y k) (A := fun z => z-1) (p := 1) (S := e.interval 5)
    (by simpa only [Complex.ofReal_one] using hy.mark_one k) hg
    (fun x _ => continuousAt_id.sub continuousAt_const)
  simpa only [Complex.ofReal_sub,Complex.ofReal_one] using hh

#print axioms boundary_zero_profiles
#print axioms boundary_one_left_profiles

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
