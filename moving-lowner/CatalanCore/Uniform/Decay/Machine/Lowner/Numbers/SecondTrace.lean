module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Signs
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAux
open Set Filter Topology

/-- Continuous finite exceptional points are removable when the proposed
real derivative is continuous. The exceptional set is a finite catalogue. -/
theorem derivative_of_finite_exceptions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (s : Finset ℝ) (x : ℝ)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hd : ∀ x, x ∉ s → HasDerivAt f (g x) x) : HasDerivAt f (g x) x := by
  classical
  have he : ∀ᶠ y in 𝓝[≠] x, y ∉ s := by
    have hn : (↑(s.erase x) : Set ℝ)ᶜ ∈ 𝓝 x :=
      (s.erase x).isClosed.isOpen_compl.mem_nhds (by simp)
    have hn' : ∀ᶠ y in 𝓝 x, y ∉ s.erase x := hn
    filter_upwards [hn'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hyx
    intro hys
    exact hy (Finset.mem_erase.mpr ⟨hyx,hys⟩)
  have hdif : DifferentiableOn ℝ f (↑s : Set ℝ)ᶜ :=
    fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
  have hr : ∀ᶠ y in 𝓝[>] x, y ∉ s :=
    he.filter_mono (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  have hl : ∀ᶠ y in 𝓝[<] x, y ∉ s :=
    he.filter_mono (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
  have Ar : HasDerivWithinAt f (g x) (Ici x) x := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv hdif (hf.continuousWithinAt) hr
    apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hr] with y hy
    exact (hd y hy).deriv.symm
  have Al : HasDerivWithinAt f (g x) (Iic x) x := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv hdif (hf.continuousWithinAt) hl
    apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hl] with y hy
    exact (hd y hy).deriv.symm
  simpa using Al.union Ar
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAux

namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra
open Complex Set Filter Topology Polynomial CoverAux Band Integrals
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : NumbersAlgebra D)

 theorem V_continuous : Continuous n.V := by
  have hc : ContinuousOn (boundaryTrace (coverSecond n.data n.phase)) ({0}ᶜ : Set ℝ) := by
    apply boundaryTrace_continuousOn
    intro j hj
    exact coverSecond_boundary_limit n.data n.admissible n.endpoints_uncharged
      n.phase_spec.1 n.phase_spec.2.1 hj
  have hh := hc.comp (Primitive.w_continuous n.data.ξ n.data.η).continuousOn
    (fun x (_ : x ∈ (univ : Set ℝ)) => ne_of_gt (rawLift_pos n.data n.admissible.η_pos x))
  exact continuousOn_univ.mp (Complex.continuous_re.comp_continuousOn hh)

 theorem V_derivative_regular (x : ℝ) (hx : x ∉ realTracePoints n.data) :
    HasDerivAt n.V (n.U x) x := by
  obtain ⟨hp,h1,he,hH,hr,hN⟩ := realTracePoints_regular n.data n.admissible hx
  let j := rawLift n.data x
  have hj : j ≠ 0 := ne_of_gt (rawLift_pos n.data n.admissible.η_pos x)
  have hjx : n.data.realProjection j=x := rawLift_projection n.data n.admissible.η_pos x
  obtain ⟨θ,v,hθ,hv,heθ,hev⟩ := regular_boundary_extension n.data n.admissible
    n.phase_spec.1 n.potential_differentiable n.phase_spec.2.1 n.potential_derivative hj
    (by simpa only [hjx] using hp) (by simpa only [hjx] using h1)
    (by simpa only [hjx] using he) (by simpa only [hjx] using hr)
  have hS : DifferentiableOn ℂ (coverSecond n.data n.phase) upper :=
    fun w hw => (coverSecond_hasDerivAt n.data n.phase_spec.1 hw).differentiableAt.differentiableWithinAt
  have hder : ∀ w ∈ upper, deriv (coverSecond n.data n.phase) w = n.potential w*zPrime n.data.η w :=
    fun w hw => (coverSecond_hasDerivAt n.data n.phase_spec.1 hw).deriv
  obtain ⟨K,hK,heK⟩ := extend_primitive_across_real j hS (hv.mul (zPrime_analytic_real n.data.η hj)) (by
    filter_upwards [hev,self_mem_nhdsWithin] with w hw hwu
    rw [hder w hwu]
    change n.potential w*zPrime n.data.η w=v w*zPrime n.data.η w
    rw [hw])
  have hh := (realTrace_hasDerivAt hK heK).comp x
    (Primitive.w_hasDerivAt n.data.ξ n.data.η x n.admissible.η_pos)
  have hz : zPrime n.data.η (j : ℂ) = ((n.data.η/2*(1+j⁻¹^2) : ℝ) : ℂ) := by simp [zPrime]
  rw [boundary_derivative hK hv hj heK hev hder,hz] at hh
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hh
  have hrate := rawLift_speed n.data n.admissible.η_pos x
  change (n.data.η/2*(1+j⁻¹^2))*(j/Primitive.R n.data.ξ n.data.η x)=1 at hrate
  change HasDerivAt n.V ((v j).re*(n.data.η/2*(1+j⁻¹^2))*(j/Primitive.R n.data.ξ n.data.η x)) x at hh
  have hvj := (boundaryTrace_eq_analytic_germ hv hev).eq_of_nhds
  have hc : (v j).re*(n.data.η/2*(1+j⁻¹^2))*(j/Primitive.R n.data.ξ n.data.η x)=n.U x := by
    rw [mul_assoc,hrate,mul_one]
    change (v j).re=(boundaryTrace n.potential j).re
    rw [hvj]
  exact hc ▸ hh

 theorem V_derivative (x : ℝ) : HasDerivAt n.V (n.U x) x :=
  NumbersAux.derivative_of_finite_exceptions (realTracePoints n.data) x
    n.V_continuous.continuousAt n.U_continuous.continuousAt n.V_derivative_regular

#print axioms V_derivative
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra
