module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.SecondTrace
public import Mathlib.Topology.Piecewise

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : Numbers D)

 theorem old_zero_interval : ∀ x ∈ Icc n.old.1 n.old.2, n.toNumbersAlgebra.U x=0 := by
  rcases n.toNumbersAlgebra.old_interval with heq | hi
  · intro x hx
    have he : x=n.old.1 := by linarith [hx.1,hx.2]
    simpa only [he] using n.old_zero
  · intro x hx
    exact (n.toNumbersAlgebra.certificate.rawTrace_constant n.admissible n.endpoints_uncharged
      n.toNumbersAlgebra.phase_spec.1 n.toNumbersAlgebra.potential_differentiable
      n.toNumbersAlgebra.phase_spec.2.1 n.toNumbersAlgebra.potential_derivative hi x hx).trans n.old_zero

 theorem U_J_zero : n.toNumbersAlgebra.U n.J=0 := by
  apply n.old_zero_interval
  rcases n.toNumbersAlgebra.J_cases with h | h
  · rw [h]; exact left_mem_Icc.mpr n.old_order
  · rw [h]; exact right_mem_Icc.mpr n.old_order

noncomputable def physicalU (x : ℝ) : ℝ := if x<n.J then -n.toNumbersAlgebra.U x else n.toNumbersAlgebra.U x
noncomputable def physicalV (x : ℝ) : ℝ :=
  if x<n.J then -n.toNumbersAlgebra.V x+2*n.toNumbersAlgebra.V n.J else n.toNumbersAlgebra.V x

 theorem physicalU_continuous : Continuous n.physicalU := by
  change Continuous (Set.piecewise (Iio n.J) (fun x=>-n.toNumbersAlgebra.U x) n.toNumbersAlgebra.U)
  apply Continuous.piecewise
  · intro x hx
    have he : x=n.J := by simpa only [frontier_Iio,mem_singleton_iff] using hx
    subst x
    rw [n.U_J_zero,neg_zero]
  · exact n.toNumbersAlgebra.U_continuous.neg
  · exact n.toNumbersAlgebra.U_continuous

 theorem physicalV_continuous : Continuous n.physicalV := by
  change Continuous (Set.piecewise (Iio n.J)
    (fun x=>-n.toNumbersAlgebra.V x+2*n.toNumbersAlgebra.V n.J) n.toNumbersAlgebra.V)
  apply Continuous.piecewise
  · intro x hx
    have he : x=n.J := by simpa only [frontier_Iio,mem_singleton_iff] using hx
    subst x
    ring
  · exact n.toNumbersAlgebra.V_continuous.neg.add continuous_const
  · exact n.toNumbersAlgebra.V_continuous

 theorem physicalV_derivative (x : ℝ) : HasDerivAt n.physicalV (n.physicalU x) x := by
  apply NumbersAux.derivative_of_finite_exceptions {n.J} x
    n.physicalV_continuous.continuousAt n.physicalU_continuous.continuousAt
  intro y hy
  have hne : y≠n.J := by simpa only [Finset.mem_singleton] using hy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [physicalU,if_pos hlt]
    apply ((n.toNumbersAlgebra.V_derivative y).neg.add_const (2*n.toNumbersAlgebra.V n.J)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hlt] with z hz
    have hz' : z<n.J := hz
    simp [physicalV,hz']
  · simp only [physicalU,if_neg (not_lt.mpr hgt.le)]
    apply (n.toNumbersAlgebra.V_derivative y).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hgt] with z hz
    simp only [physicalV,if_neg (not_lt.mpr hz.le)]

 theorem physicalV_J : n.physicalV n.J=n.toNumbersAlgebra.V n.J := by simp [physicalV]

/-- The sign switch for phase representatives lies in a complementary gap,
so each occupied closed band has its interior-bank phase at both ends. -/
noncomputable def bankCut : ℝ := by
  classical
  exact if n.oldBand=true ∧ n.J=n.old.2 then n.old.2/2 else n.old.1-1

noncomputable def physicalPhase (x : ℝ) : ℝ :=
  if x<n.bankCut then -(rawPhase n.data n.toNumbersAlgebra.phase x).im/Real.pi
  else (rawPhase n.data n.toNumbersAlgebra.phase x).im/Real.pi
noncomputable def phasePrimitive (x : ℝ) : ℝ :=
  if x<n.bankCut then -(rawPhase n.data n.toNumbersAlgebra.potential x).im/Real.pi
  else (rawPhase n.data n.toNumbersAlgebra.potential x).im/Real.pi

#print axioms physicalV_derivative
#print axioms U_J_zero
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
