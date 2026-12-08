module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Sound.Piece

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.CurveIntegral
open MeasureTheory Set

private theorem chain_end {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {a d c ρ I E} (h : A.Chain lo hi a c ρ d I E) (ha : a ∈ Ioo (0 : ℝ) 1) :
    d ∈ Ioo (0 : ℝ) 1 := by
  induction h with
  | nil => exact ha
  | cons hb _ _ _ ih => exact ih hb

theorem chain_sound_proof {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {x : Fin n → ℝ} {y : ℝ → ℂ} {a d c ρ I E}
    (h : A.Chain lo hi a c ρ d I E) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hx : InBox lo hi x) (hy : A.IsBranch x y) (hs : ‖y a - c‖ ≤ ρ) :
    ‖(∫ t in a..d, A.integrand x y t) - I‖ ≤ E := by
  induction h with
  | nil a c ρ => simp
  | @cons a b d c I Φ G ρ ρ' r ε E hb hp hlink h ih =>
    have hsa : ‖y a - Φ a‖ ≤ r := calc
      _ ≤ ‖y a - c‖ + ‖c - Φ a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ r := by linarith
    have hsb := hp.branch_near ha hb hx hy hsa b right_mem_uIcc
    have ht := ih hb hsb
    have hd := chain_end h hb
    have hab : IntervalIntegrable (A.integrand x y) volume a b :=
      ((integrand_continuousOn hy).mono (piece_interval_subset ha hb)).intervalIntegrable
    have hbd : IntervalIntegrable (A.integrand x y) volume b d :=
      ((integrand_continuousOn hy).mono (piece_interval_subset hb hd)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hab hbd]
    calc
      _ = ‖((∫ t in a..b, A.integrand x y t) - ∫ t in a..b, G t) +
          ((∫ t in b..d, A.integrand x y t) - I)‖ := by congr 1; abel
      _ ≤ ‖(∫ t in a..b, A.integrand x y t) - ∫ t in a..b, G t‖ +
          ‖(∫ t in b..d, A.integrand x y t) - I‖ := norm_add_le _ _
      _ ≤ |b - a| * ε + E := add_le_add (hp.integral_error ha hb hx hy hsa) ht

end CatalanCore.Uniform.Decay.Machine.CurveIntegral

