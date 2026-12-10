module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Height

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology

theorem upper_segment_ordinary {e : ℝ} {z : ℂ} (hz : 0 < z.im)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hem : e ≠ -1) :
    ∀ s ∈ Icc (0 : ℝ) 1, let w := (e : ℂ) + s * (z - e)
      0 ≤ w.im ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ≠ -1 := by
  intro s hs
  dsimp
  have him : ((e : ℂ) + s * (z - e)).im = s * z.im := by simp [Complex.mul_im]
  by_cases hs0 : s = 0
  · subst s
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_im, Complex.zero_im, zero_add]
    exact ⟨le_rfl, by exact_mod_cast he0, by exact_mod_cast he1, by exact_mod_cast hem⟩
  · have hp : 0 < ((e : ℂ) + s * (z - e)).im := by
      rw [him]
      exact mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hz
    refine ⟨hp.le, ?_, ?_, ?_⟩ <;> intro hh <;> simpa [hh] using hp

/-- Compose a boundary-continuous function with an upper segment avoiding the fixed singularities. -/
theorem continuousOn_upper_segment {F : ℂ → ℝ} {e : ℝ} {z : ℂ} (hz : 0 < z.im)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hem : e ≠ -1)
    (hF : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → w ≠ 1 → w ≠ -1 →
      ContinuousWithinAt F upperDomain w) :
    ContinuousOn (fun s : ℝ => F ((e : ℂ) + s * (z - e))) (Icc (0 : ℝ) 1) := by
  let v : ℝ → ℂ := fun s => (e : ℂ) + s * (z - e)
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hord := upper_segment_ordinary hz he0 he1 hem
  intro s hs
  have hsord := hord s hs
  exact (hF (v s) hsord.1 hsord.2.1 hsord.2.2.1 hsord.2.2.2).comp
    hv.continuousAt.continuousWithinAt (fun t ht => (hord t ht).1)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

