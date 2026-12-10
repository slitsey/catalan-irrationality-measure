module

public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set

/-- A finite set on the circle can be avoided by one closed arc of positive length. -/
theorem exists_phase_arc (S : Finset ℂ) : ∃ θ L : ℝ, 0 < L ∧
    ∀ φ ∈ Icc θ (θ + L), Complex.exp (φ * Complex.I) ∉ S := by
  let f : ℝ → ℂ := fun x => Complex.exp (x * Complex.I)
  have hf : Continuous f := by fun_prop
  have hinj : InjOn f (Ioo (-Real.pi) Real.pi) := by
    intro x hx y hy heq
    have hxy := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x := (x : ℂ) * Complex.I) (y := (y : ℂ) * Complex.I)
      (by simpa using hx.1) (by simpa using hx.2.le)
      (by simpa using hy.1) (by simpa using hy.2.le) heq
    have him := congrArg Complex.im hxy
    simpa using him
  have hi : (f '' Ioo (-Real.pi) Real.pi).Infinite :=
    (Ioo_infinite (by linarith [Real.pi_pos] : -Real.pi < Real.pi)).image hinj
  obtain ⟨z, hz, hnot⟩ := hi.exists_notMem_finset S
  obtain ⟨x, hx, rfl⟩ := hz
  have hopen : IsOpen (f ⁻¹' ((S : Set ℂ)ᶜ)) :=
    (S.finite_toSet.isClosed.isOpen_compl).preimage hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hnot)
  refine ⟨x - r / 2, r, hr, ?_⟩
  intro φ hφ
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hφ.1, hφ.2]

#print axioms exists_phase_arc

end CatalanCore.Uniform.Decay.Machine.RH
