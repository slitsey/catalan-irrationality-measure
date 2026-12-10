module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Charges
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PhaseTrace
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Geometry

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def rawLift (d : Data) (x : ℝ) : ℝ := Primitive.w d.ξ d.η x
noncomputable def rawTrace (d : Data) (W : ℂ → ℂ) (x : ℝ) : ℝ := realTrace W (rawLift d x)
noncomputable def rawPhase (d : Data) (Θ : ℂ → ℂ) (x : ℝ) : ℂ := boundaryTrace Θ (rawLift d x)

theorem rawLift_pos (d : Data) (hη : 0 < d.η) (x : ℝ) : 0 < rawLift d x :=
  Primitive.w_positive d.ξ d.η x hη

theorem rawLift_projection (d : Data) (hη : 0 < d.η) (x : ℝ) :
    d.realProjection (rawLift d x) = x := by
  change d.ξ+(d.η/2)*(Primitive.w d.ξ d.η x-(Primitive.w d.ξ d.η x)⁻¹) = x
  rw [Primitive.w_sub_inv d.ξ d.η x hη]
  field_simp
  <;> ring

theorem rawLift_speed (d : Data) (hη : 0 < d.η) (x : ℝ) :
    (d.η/2*(1+(rawLift d x)⁻¹^2))*(rawLift d x/Primitive.R d.ξ d.η x) = 1 := by
  have hw := ne_of_gt (rawLift_pos d hη x)
  have hR := ne_of_gt (Primitive.R_positive d.ξ d.η x hη)
  calc
    _ = (d.η/2*(rawLift d x+(rawLift d x)⁻¹))/Primitive.R d.ξ d.η x := by
      field_simp
      <;> ring
    _ = 1 := by
      change (d.η/2*(Primitive.w d.ξ d.η x+(Primitive.w d.ξ d.η x)⁻¹))/Primitive.R d.ξ d.η x = 1
      rw [Primitive.w_add_inv d.ξ d.η x hη]
      field_simp

theorem rawTrace_continuous (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ W : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w) : Continuous (rawTrace d W) := by
  have hc := (finite_boundaryTrace_continuous d h hu hΘ hW hexp hder).comp
    (Primitive.w_continuous d.ξ d.η).continuousOn
    (fun x (_ : x ∈ (univ : Set ℝ)) => ne_of_gt (rawLift_pos d h.η_pos x))
  exact continuousOn_univ.mp (Complex.continuous_re.comp_continuousOn hc)

theorem rawTrace_hasDerivAt (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {x : ℝ} (hp : CoverAux.eval d.P (x : ℂ) ≠ 0) (h1 : x ≠ 1) (he : x ≠ d.e)
    (hr : ∀ r ∈ d.roots, x ≠ r) : HasDerivAt (rawTrace d W) (rawPhase d Θ x).re x := by
  let j := rawLift d x
  have hj : j ≠ 0 := ne_of_gt (rawLift_pos d h.η_pos x)
  have hjx : d.realProjection j = x := rawLift_projection d h.η_pos x
  obtain ⟨θ,v,hθ,hv,heθ,hev⟩ := regular_boundary_extension d h hΘ hW hexp hder hj
    (by simpa only [hjx] using hp) (by simpa only [hjx] using h1)
    (by simpa only [hjx] using he) (by simpa only [hjx] using hr)
  have hh := (realTrace_hasDerivAt hv hev).comp x (Primitive.w_hasDerivAt d.ξ d.η x h.η_pos)
  have hθj := (boundaryTrace_eq_analytic_germ hθ heθ).eq_of_nhds
  have hz : zPrime d.η (j : ℂ) = ((d.η/2*(1+j⁻¹^2) : ℝ) : ℂ) := by simp [zPrime]
  rw [boundary_derivative hv hθ hj hev heθ hder,hz] at hh
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hh
  have hrate := rawLift_speed d h.η_pos x
  change (d.η/2*(1+j⁻¹^2))*(j/Primitive.R d.ξ d.η x) = 1 at hrate
  change HasDerivAt (rawTrace d W)
    ((θ j).re*(d.η/2*(1+j⁻¹^2))*(j/Primitive.R d.ξ d.η x)) x at hh
  have hcoef : (θ j).re*(d.η/2*(1+j⁻¹^2))*(j/Primitive.R d.ξ d.η x) = (rawPhase d Θ x).re := by
    rw [mul_assoc,hrate,mul_one]
    exact congrArg Complex.re hθj.symm
  rw [hcoef] at hh
  exact hh

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
