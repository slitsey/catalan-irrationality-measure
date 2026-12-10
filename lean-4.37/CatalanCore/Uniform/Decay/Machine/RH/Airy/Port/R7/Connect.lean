module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Rep

/-!
# Connection formula `Ai(z) + ω Ai(ω z) + ω² Ai(ω² z) = 0`

This gives the oscillatory sectors `|arg z|` near `π` from the sector of the main theorem.
-/

@[expose] public section

noncomputable section

open Complex

namespace AiryPort.R7

theorem rot_prod : rot 1 * rot (-1) = 1 := by
  have hs := sqrt3_sq
  unfold rot; push_cast
  linear_combination (-I ^ 2 / 4) * hs + (-3 / 4 : ℂ) * I_sq

theorem differentiable_rotAi (ν : ℂ) : Differentiable ℂ (fun w => ν * airyAi (ν * w)) :=
  (differentiable_airyAi.comp (differentiable_id.const_mul ν)).const_mul ν

theorem airyAi_connection (z : ℂ) :
    airyAi z + rot 1 * airyAi (rot 1 * z) + rot (-1) * airyAi (rot (-1) * z) = 0 := by
  let f1 : ℂ → ℂ := fun w => rot 1 * airyAi (rot 1 * w)
  let f2 : ℂ → ℂ := fun w => rot (-1) * airyAi (rot (-1) * w)
  let F : ℂ → ℂ := fun w => airyAi w + f1 w + f2 w
  have hode0 : ∀ w, deriv^[2] airyAi w = w * airyAi w + 0 := by
    intro w; rw [airyAi_ode]; ring
  have h1 := airy_inhomogeneous_ode_rotation (ν := rot 1) hode0 (rot_cube (by norm_num))
  have h2 := airy_inhomogeneous_ode_rotation (ν := rot (-1)) hode0 (rot_cube (by norm_num))
  have hdiff : Differentiable ℂ F := by
    exact (differentiable_airyAi.add (differentiable_rotAi (rot 1))).add (differentiable_rotAi (rot (-1)))
  have hode : ∀ w, deriv^[2] F w = w * F w := by
    intro w
    have c0 : ContDiff ℂ 2 airyAi := differentiable_airyAi.contDiff
    have c1 : ContDiff ℂ 2 f1 := (differentiable_rotAi _).contDiff
    have c2 : ContDiff ℂ 2 f2 := (differentiable_rotAi _).contDiff
    have e1 := h1 w
    have e2 := h2 w
    have e0 := hode0 w
    rw [← iteratedDeriv_eq_iterate] at e1 e2 e0 ⊢
    have : F = fun w => airyAi w + f1 w + f2 w := rfl
    rw [this, iteratedDeriv_fun_add (c0.add c1).contDiffAt c2.contDiffAt,
      iteratedDeriv_fun_add c0.contDiffAt c1.contDiffAt, e0, e1, e2]
    simp only [F, f1, f2]; ring
  have hF0 : F 0 = 0 := by
    have hsum : rot 1 + rot (-1) = -1 := by unfold rot; push_cast; ring
    simp only [F, f1, f2, mul_zero]
    linear_combination (airyAi 0) * hsum + 0 * hsum
  have hsum : rot 1 + rot (-1) = -1 := by unfold rot; push_cast; ring
  have hF0' : deriv F 0 = 0 := by
    have hrot : ∀ ν : ℂ, HasDerivAt (fun w => ν * airyAi (ν * w))
        (ν * (deriv airyAi (ν * 0) * (ν * 1))) 0 := fun ν =>
      ((differentiable_airyAi (ν * 0)).hasDerivAt.comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_mul ν)).const_mul ν
    have hd : HasDerivAt F _ 0 :=
      ((differentiable_airyAi 0).hasDerivAt.add (hrot (rot 1))).add (hrot (rot (-1)))
    rw [hd.deriv]
    simp only [mul_zero, mul_one]
    linear_combination (deriv airyAi 0) * ((rot 1 + rot (-1) - 1) * hsum - 2 * rot_prod)
  have hzero := eq_of_airy_ode (f := F) (g := fun _ => 0) hdiff (differentiable_const _) hode
    (by intro w; simp) (w := 0) (by rw [hF0]) (by rw [hF0']; simp)
  exact congrFun hzero z

end AiryPort.R7
