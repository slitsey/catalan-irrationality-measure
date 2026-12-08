module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Piece

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open MeasureTheory Set

theorem step_end_close {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {a b : ℚ} {w : ℚ × ℚ} {s : Step} (hs : s.Sound A lo hi p a b w)
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (hb : (b : ℝ) ∈ Ioo (0 : ℝ) 1)
    {x : Fin n → ℝ} {y : ℝ → ℂ} (hx : InBox lo hi x) (hy : A.IsBranch x y)
    (hw : ‖toC w - y a‖ ≤ p.ρ) : ‖toC s.v - y b‖ ≤ p.ρ := by
  obtain ⟨Φ, G, r, ε, hp, hend, hlink, herr⟩ := hs
  have hstart : ‖y a - Φ a‖ ≤ r := by
    calc
      _ = ‖(y a - toC w) + (toC w - Φ a)‖ := by congr 1; abel
      _ ≤ ‖y a - toC w‖ + ‖toC w - Φ a‖ := norm_add_le _ _
      _ ≤ r := by rw [norm_sub_rev (y a) (toC w)]; linarith
  have h := hp.branch_near ha hb hx hy hstart b right_mem_uIcc
  rw [hend, norm_sub_rev] at h
  exact h

theorem step_integral_error {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {a b : ℚ} {w : ℚ × ℚ} {s : Step} (hs : s.Sound A lo hi p a b w)
    (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1) (hb : (b : ℝ) ∈ Ioo (0 : ℝ) 1)
    {x : Fin n → ℝ} {y : ℝ → ℂ} (hx : InBox lo hi x) (hy : A.IsBranch x y)
    (hw : ‖toC w - y a‖ ≤ p.ρ) :
    ‖(∫ t in (a : ℝ)..b, A.integrand x y t) - toC s.I‖ ≤ |(b : ℝ) - a| * p.ε := by
  obtain ⟨Φ, G, r, ε, hp, hend, hlink, herr⟩ := hs
  have hstart : ‖y a - Φ a‖ ≤ r := by
    calc
      _ = ‖(y a - toC w) + (toC w - Φ a)‖ := by congr 1; abel
      _ ≤ ‖y a - toC w‖ + ‖toC w - Φ a‖ := norm_add_le _ _
      _ ≤ r := by rw [norm_sub_rev (y a) (toC w)]; linarith
  have he := hp.integral_error ha hb hx hy hstart
  calc
    _ = ‖((∫ t in (a : ℝ)..b, A.integrand x y t) - ∫ t in (a : ℝ)..b, G t) +
        ((∫ t in (a : ℝ)..b, G t) - toC s.I)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

end CatalanCore.Uniform.Decay.Machine.ProgramAux
