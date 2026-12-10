module

public import CatalanCore.Uniform.Decay.Machine.RH.HardEdge

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix
open scoped Matrix.Norms.Operator

noncomputable def normalizedBlock (opened : Bool) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, s⁻¹] *
    (edge s * (if opened then !![1, 0; -(s / 2), 1] else 1)) *
    !![Complex.exp (-(2 * s)), 0; 0, s * Complex.exp (2 * s)]

noncomputable def matchingConstant : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1; 1 / 2, -1]
def matchingError : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 0]

theorem normalizedBlock_eq {s : ℂ} (hs : s ≠ 0) (opened : Bool) :
    normalizedBlock opened s = matchingConstant +
      (if opened then 0 else (Complex.exp (-(4 * s)) / 2) • matchingError) := by
  cases opened
  · have hh := (hardEdge hs).2.2.2
    simp only [normalizedBlock, Bool.false_eq_true, ite_false, Matrix.mul_one]
    rw [hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matchingConstant, matchingError] <;> ring
  · simpa [normalizedBlock, matchingConstant] using (hardEdge hs).2.2.1

theorem normalizedBlock_norm_error {s : ℂ} (hs : s ≠ 0) (opened : Bool) :
    ‖normalizedBlock opened s - matchingConstant‖ ≤
      (‖matchingError‖ / 2) * Real.exp (-4 * s.re) := by
  rw [normalizedBlock_eq hs]
  cases opened
  · norm_num [norm_smul, norm_div, Complex.norm_exp, Complex.mul_re] <;> ring_nf <;> exact le_rfl
  · simp only [ite_true, add_zero, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg _) (by norm_num)) (Real.exp_pos _).le
end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


