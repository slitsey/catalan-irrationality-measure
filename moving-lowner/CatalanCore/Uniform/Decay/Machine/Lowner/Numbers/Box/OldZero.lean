module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open CoverAux Band Set
open CatalanCore.Uniform.Decay.Class

/-- A solver may normalize at either selected old endpoint. On an occupied
old band U is constant; at a point crossing the endpoints equal J. -/
theorem old_zero_of_junction_zero {D : ClassDRationalDesign} (a : NumbersAlgebra D)
    (hzero : a.U a.J=0) : a.U a.old.1=0 := by
  by_cases hb : a.oldBand=true
  · have hi : a.old∈a.intervals := by rw [a.interval_layout]; simp [hb]
    have hj : a.J∈Icc a.old.1 a.old.2 := by
      rcases mul_eq_zero.mp a.J_end with h | h
      · rw [sub_eq_zero.mp h]
        exact left_mem_Icc.mpr a.old_order
      · rw [sub_eq_zero.mp h]
        exact right_mem_Icc.mpr a.old_order
    have hc := a.certificate.rawTrace_constant a.admissible a.endpoints_uncharged
      a.phase_spec.1 a.potential_differentiable a.phase_spec.2.1 a.potential_derivative hi a.J hj
    change a.U a.J=a.U a.old.1 at hc
    exact hc.symm.trans hzero
  · have hf : a.oldBand=false := by cases h : a.oldBand <;> simp_all
    rw [(a.old_point hf).1]
    exact hzero

#print axioms old_zero_of_junction_zero
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
