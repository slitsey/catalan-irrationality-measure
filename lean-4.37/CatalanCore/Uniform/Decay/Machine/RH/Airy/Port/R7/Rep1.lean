module

/- This project's own Airy asymptotics with explicit error bounds, used by the Riemann–Hilbert
decay proof. It is not copied from Tau Ceti. It builds on the Tau Ceti Airy declarations carried
in Port/TauCeti (see TAU-CETI.md). -/

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Rep

/-!
# Derivative of `Ai` through the Scorer functions
-/

@[expose] public section

noncomputable section

open Complex

namespace AiryPort.R7

theorem airyAi_eq_comb : airyAi = airyComb :=
  eq_of_airy_ode differentiable_airyAi differentiable_airyComb airyAi_ode airyComb_ode (w := 0)
    airyComb_zero.symm deriv_airyComb_zero.symm

theorem hasDerivAt_airyAi_comb (z : ℂ) :
    HasDerivAt airyAi ((rot 1 * (deriv scorerHi (rot 1 * z) * (rot 1 * 1)) -
      rot (-1) * (deriv scorerHi (rot (-1) * z) * (rot (-1) * 1))) / (2 * I)) z := by
  have hrot : ∀ ν : ℂ, HasDerivAt (fun w => ν * scorerHi (ν * w))
      (ν * (deriv scorerHi (ν * z) * (ν * 1))) z := fun ν =>
    (((differentiable_scorerHi (ν * z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul ν))).const_mul ν
  rw [airyAi_eq_comb]
  exact ((hrot (rot 1)).sub (hrot (rot (-1)))).div_const (2 * I)

end AiryPort.R7
