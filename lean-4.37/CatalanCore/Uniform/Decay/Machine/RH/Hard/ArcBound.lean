module

public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Interpolation
public import CatalanCore.Uniform.Decay.Machine.RH.Hard.Grid

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

open Finset Polynomial

/-- Extend a bound from a fixed arc to any prescribed point. -/
theorem arc_bound (θ ℓ H : ℝ) (hℓ : 0 < ℓ) (hπ : ℓ ≤ Real.pi) (hH : 0 ≤ H)
    (m : ℕ) (p : Polynomial ℂ) (hp : p.natDegree ≤ m)
    (hb : ∀ φ ∈ Set.Icc θ (θ + ℓ), ‖p.eval (Complex.exp (φ * Complex.I))‖ ≤ H)
    (x : ℂ) :
    ‖p.eval x‖ ≤ (m + 1) * H *
      ((‖x‖ + 1) * (Real.pi / (2 * ℓ)) * (m + 1)) ^ m := by
  let v : ℕ → ℂ := fun i => Complex.exp (((θ + ℓ / (m + 1) * i : ℝ) : ℂ) * Complex.I)
  have hden : (0 : ℝ) < m + 1 := by positivity
  have hη : 0 < (2 / Real.pi) * (ℓ / (m + 1)) := by positivity
  have hdeg : p.degree < ((range (m + 1)).card : ℕ) := by
    rw [card_range]
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast (show p.natDegree < m + 1 by omega)
  have hv : ∀ i ∈ range (m + 1), ‖v i‖ ≤ 1 := by
    intro i _
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hs : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1), i ≠ j →
      (2 / Real.pi) * (ℓ / (m + 1)) ≤ ‖v i - v j‖ := by
    intro i hi j hj hij
    simpa only [v, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_one] using grid_separation θ ℓ hℓ hπ m i j hi hj hij
  have hh := interpolation_bound (range (m + 1)) v _ H hη hH hv hs p hdeg
    (fun i hi => hb _ (grid_mem θ ℓ hℓ.le m i hi)) x
  have he : (‖x‖ + 1) / ((2 / Real.pi) * (ℓ / (m + 1))) =
      (‖x‖ + 1) * (Real.pi / (2 * ℓ)) * (m + 1) := by
    field_simp
    <;> ring
  simpa only [card_range, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, he] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Hard
