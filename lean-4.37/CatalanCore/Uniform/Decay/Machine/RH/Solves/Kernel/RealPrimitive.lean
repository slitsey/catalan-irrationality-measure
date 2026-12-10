module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology MeasureTheory

/-- A real primitive computes the real part of a line integral without logarithm branches. -/
theorem real_primitive_segment {F : ℂ → ℝ} {H : ℂ → ℂ} (e : ℝ) (z : ℂ)
    (hc : ContinuousOn (fun s : ℝ => F ((e : ℂ) + s * (z - e))) (Icc (0 : ℝ) 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => F ((e : ℂ) + r * (z - e)))
        ((z - e) * H ((e : ℂ) + s * (z - e))).re s)
    (hi : IntervalIntegrable (fun s : ℝ => (z - e) * H ((e : ℂ) + s * (z - e))) volume 0 1) :
    (∫ s : ℝ in (0 : ℝ)..1, (z - e) * H ((e : ℂ) + s * (z - e))).re = F z - F e := by
  have hir := Complex.reCLM.intervalIntegral_comp_comm hi
  have hi' : IntervalIntegrable (fun s : ℝ => ((z - e) * H ((e : ℂ) + s * (z - e))).re) volume 0 1 :=
    ⟨hi.1.re, hi.2.re⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1) hc hd hi'
  simpa using hir.symm.trans hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

