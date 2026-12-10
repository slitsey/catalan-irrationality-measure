module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Defs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Assembly

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Complex Set Filter Topology Polynomial CoverAux Band MeasureTheory
open CatalanCore.Uniform.Decay.Class
namespace NumbersAlgebra
variable {D : ClassDRationalDesign} (n : NumbersAlgebra D)

theorem potential_differentiable : DifferentiableOn ℂ n.potential upper :=
  fun w hw => (n.data.potential_hasDerivAt n.phase_spec.1 hw).differentiableAt.differentiableWithinAt

theorem potential_derivative : ∀ w ∈ upper, deriv n.potential w = n.phase w*zPrime n.data.η w :=
  fun w hw => (n.data.potential_hasDerivAt n.phase_spec.1 hw).deriv

theorem U_continuous : Continuous n.U :=
  rawTrace_continuous n.data n.admissible n.endpoints_uncharged n.phase_spec.1
    n.potential_differentiable n.phase_spec.2.1 n.potential_derivative

theorem J_cases : n.J=n.old.1 ∨ n.J=n.old.2 :=
  (mul_eq_zero.mp n.J_end).imp sub_eq_zero.mp sub_eq_zero.mp

theorem J_negative : n.J < 0 := by
  rcases n.J_cases with h | h
  · rw [h]; exact n.old_order.trans_lt n.old_negative
  · rw [h]; exact n.old_negative

theorem interval_cases {iv : ℝ × ℝ} (hiv : iv ∈ n.intervals) : iv=n.old ∨ iv=n.probe := by
  rw [n.interval_layout] at hiv
  rcases List.mem_append.mp hiv with hl | hr
  · left
    by_cases hb : n.oldBand=true
    · simpa only [hb,ite_true,List.mem_singleton] using hl
    · simp [hb] at hl
  · right
    by_cases hb : n.openedProbe=true
    · simpa only [hb,ite_true,List.mem_singleton] using hr
    · simp [hb] at hr

theorem J_outside : ∀ iv ∈ n.intervals, n.J ≤ iv.1 ∨ iv.2 ≤ n.J := by
  intro iv hiv
  rcases n.interval_cases hiv with hi | hi
  · subst iv
    rcases n.J_cases with h | h
    · exact Or.inl h.le
    · exact Or.inr h.ge
  · subst iv
    exact Or.inl (n.J_negative.le.trans n.probe_order.1.le)

theorem old_interval : n.old.1=n.old.2 ∨ n.old ∈ n.certificate.bands := by
  by_cases hb : n.oldBand=true
  · right
    change n.old ∈ n.intervals
    rw [n.interval_layout]
    simp [hb]
  · left
    have hf : n.oldBand=false := Bool.eq_false_iff.mpr hb
    exact (n.old_point hf).1.trans (n.old_point hf).2.symm
end NumbersAlgebra

namespace Numbers
variable {D : ClassDRationalDesign} (n : Numbers D)

theorem density_nonnegative : ∀ x : ℝ, 0 ≤ prospectiveDensity n.data n.toNumbersAlgebra.phase n.J x :=
  prospectiveDensity_nonnegative_from_finite n.data n.toNumbersAlgebra.certificate
    n.admissible n.endpoints_uncharged n.toNumbersAlgebra.phase_spec.1
    n.toNumbersAlgebra.phase_spec.2.1 n.J n.toNumbersAlgebra.J_outside
    n.density_endpoints n.density_band_ends n.density_critical n.density_gaps

theorem probe_bound : ∀ x ∈ Icc (0 : ℝ) 1, 2*n.toNumbersAlgebra.U x ≤ n.rho :=
  probe_bound_from_finite n.data n.toNumbersAlgebra.certificate n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.potential_differentiable
    n.toNumbersAlgebra.phase_spec.2.1 n.toNumbersAlgebra.potential_derivative
    n.width n.probe_level n.complementarity n.probe_zero n.probe_one n.probe_critical n.probe_bands

/-- C21 supplies only the two infinity limits pending the common Cover
asymptotic adapter. Every interval sign follows from the finite Numbers checks. -/
theorem real_signs_of_limits
    (hleft : Tendsto n.toNumbersAlgebra.U atBot (𝓝 (-n.L)))
    (hright : Tendsto n.toNumbersAlgebra.U atTop (𝓝 n.L)) :
    (∀ x < n.old.1, n.toNumbersAlgebra.U x < 0) ∧
    (∀ x ∈ Icc n.old.1 n.old.2, n.toNumbersAlgebra.U x=0) ∧
    (∀ x, n.old.2 < x → 0 < n.toNumbersAlgebra.U x) :=
  real_signs_from_finite n.data n.toNumbersAlgebra.certificate n.admissible n.endpoints_uncharged
    n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.potential_differentiable
    n.toNumbersAlgebra.phase_spec.2.1 n.toNumbersAlgebra.potential_derivative
    n.old_order n.level_pos hleft hright n.toNumbersAlgebra.old_interval n.old_zero
    n.trace_points n.trace_bands

#print axioms density_nonnegative
#print axioms probe_bound
#print axioms real_signs_of_limits
end Numbers
end CatalanCore.Uniform.Decay.Machine.Lowner
