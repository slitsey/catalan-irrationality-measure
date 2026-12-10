module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Core
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Step

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open MeasureTheory Set

theorem toC_add (I J : ℚ × ℚ) : toC (I.1 + J.1, I.2 + J.2) = toC I + toC J := by
  apply Complex.ext <;> simp [toC]

theorem march_error {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {step : ℚ → ℚ → ℚ × ℚ → Option Step}
    (hvalid : ∀ (a b : ℚ) (w : ℚ × ℚ) (s : Step), (a : ℝ) ∈ Ioo (0 : ℝ) 1 → (b : ℝ) ∈ Ioo (0 : ℝ) 1 →
      step a b w = some s → s.Sound A lo hi p a b w)
    {x : Fin n → ℝ} {y : ℝ → ℂ} (hx : InBox lo hi x) (hy : A.IsBranch x y)
    (d : ℚ) (H : ℕ) (a : ℚ) (w I : ℚ × ℚ)
    (hpoints : ∀ j ≤ H, ((a + (j : ℚ) * d : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hw : ‖toC w - y a‖ ≤ p.ρ) (hm : march step d H a w = some I) :
    ‖(∫ t in (a : ℝ)..((a + (H : ℚ) * d : ℚ) : ℝ), A.integrand x y t) - toC I‖ ≤
      (H : ℝ) * |(d : ℝ)| * p.ε := by
  induction H generalizing a w I with
  | zero =>
    simp only [march, Option.some.injEq] at hm
    subst I
    simp [toC, Complex.ext_iff]
  | succ H ih =>
    cases hs : step a (a + d) w with
    | none => simp [march, hs] at hm
    | some s =>
      cases hr : march step d H (a + d) s.v with
      | none => simp [march, hs, hr] at hm
      | some J =>
        simp only [march, hs, hr, Option.some.injEq] at hm
        subst I
        have ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1 := by simpa using hpoints 0 (by omega)
        have hb : ((a + d : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by simpa using hpoints 1 (by omega)
        have hp := hvalid a (a + d) w s ha hb hs
        have hclose := step_end_close hp ha hb hx hy hw
        have hpoints' : ∀ j ≤ H, (((a + d) + (j : ℚ) * d : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          intro j hj
          have he : a + d + (j : ℚ) * d = a + ((j + 1 : ℕ) : ℚ) * d := by push_cast; ring
          rw [he]
          exact hpoints (j + 1) (by omega)
        have hi := ih (a + d) s.v J hpoints' hclose hr
        have hstep := step_integral_error hp ha hb hx hy hw
        have he : a + ((H + 1 : ℕ) : ℚ) * d = (a + d) + (H : ℚ) * d := by push_cast; ring
        have hc : (((a + d) + (H : ℚ) * d : ℚ) : ℝ) ∈ Ioo (0 : ℝ) 1 := hpoints' H le_rfl
        have hf₁ : IntervalIntegrable (A.integrand x y) volume (a : ℝ) ((a + d : ℚ) : ℝ) := ((CurveIntegral.integrand_continuousOn hy).mono (CurveIntegral.piece_interval_subset ha hb)).intervalIntegrable
        have hf₂ : IntervalIntegrable (A.integrand x y) volume ((a + d : ℚ) : ℝ) (((a + d) + (H : ℚ) * d : ℚ) : ℝ) := ((CurveIntegral.integrand_continuousOn hy).mono (CurveIntegral.piece_interval_subset hb hc)).intervalIntegrable
        rw [he, ← intervalIntegral.integral_add_adjacent_intervals hf₁ hf₂, toC_add]
        calc
          _ = ‖((∫ t in (a : ℝ)..((a + d : ℚ) : ℝ), A.integrand x y t) - toC s.I) +
              ((∫ t in ((a + d : ℚ) : ℝ)..(((a + d) + (H : ℚ) * d : ℚ) : ℝ), A.integrand x y t) - toC J)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
          _ ≤ |(d : ℝ)| * p.ε + (H : ℝ) * |(d : ℝ)| * p.ε := by
            apply add_le_add _ hi
            simpa using hstep
          _ = _ := by push_cast; ring

end CatalanCore.Uniform.Decay.Machine.ProgramAux
