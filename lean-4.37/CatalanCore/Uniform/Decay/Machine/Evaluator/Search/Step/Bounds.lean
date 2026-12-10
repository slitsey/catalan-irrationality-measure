module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Step.Compute
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Search.StepAux

open StartAux Set

private theorem dev_cast {n : ℕ} (p : List (Term n)) (lo hi : Fin n → ℚ) (T dT W dW : ℚ) :
    (dev p lo hi T dT W dW : ℝ) =
      absVal p (fun k => |(midpoint lo hi k : ℝ)| + (halfwidth lo hi k : ℝ))
        ((T : ℝ) + dT) ((W : ℝ) + dW) -
      absVal p (fun k => |(midpoint lo hi k : ℝ)|) T W := by
  simp only [dev, Rat.cast_sub, majorant_cast, Rat.cast_add, Rat.cast_abs]

private theorem width_nonneg {n : ℕ} {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) (k : Fin n) : 0 ≤ (halfwidth lo hi k : ℝ) := by
  have hk : (lo k : ℝ) ≤ hi k := Rat.cast_le.mpr (hbox k)
  simp only [halfwidth, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
  linarith

/-- The computable majorant bounds displacement along the step at its midpoint parameters. -/
theorem constant_displacement {n : ℕ} (p : List (Term n)) {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) {a b : ℚ} (ha : 0 ≤ a) {c : Gaussian}
    {t : ℝ} (ht : t ∈ uIcc (a : ℝ) b) :
    ‖polyVal p (fun k => (midpoint lo hi k : ℝ)) t (toC c) -
      toC (eval p (midpoint lo hi) a c)‖ ≤
        (dev p lo hi a |b - a| (abs1 c) 0 : ℝ) := by
  rw [eval_toC, dev_cast]
  have hdist : |t - (a : ℝ)| ≤ |(b : ℝ) - a| := by
    rcases le_total (a : ℝ) b with hab | hba
    · rw [uIcc_of_le hab] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith [ht.2]
    · rw [uIcc_of_ge hba] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hba)]
      linarith [ht.1]
  simpa only [Pi.add_def, Rat.cast_abs, Rat.cast_sub, Rat.cast_zero, add_zero] using
    (norm_polyVal_sub_le p (x := fun k => (midpoint lo hi k : ℝ))
      (x' := fun k => (midpoint lo hi k : ℝ)) (X := fun k => |(midpoint lo hi k : ℝ)|)
      (dX := fun k => (halfwidth lo hi k : ℝ)) (t := (a : ℝ)) (t' := t)
      (T := (a : ℝ)) (dT := |(b : ℝ) - a|) (W := (abs1 c : ℝ)) (dW := 0)
      (w := toC c) (w' := toC c) (fun _ => le_rfl)
      (fun k => by simpa using width_nonneg hbox k)
      (by rw [abs_of_nonneg (Rat.cast_nonneg.mpr ha)]) hdist
      (norm_toC_le_abs1 c) (by simp))

/-- The same majorant bounds parameter displacement and a displacement of the curve value. -/
theorem box_displacement {n : ℕ} (p : List (Term n)) {lo hi : Fin n → ℚ}
    {x : Fin n → ℝ} (hx : InBox lo hi x) {t : ℝ} (ht : |t| ≤ 1)
    {c : Gaussian} {r : ℚ} {z : ℂ} (hz : ‖z - toC c‖ ≤ (r : ℝ)) :
    ‖polyVal p x t z - polyVal p (fun k => (midpoint lo hi k : ℝ)) t (toC c)‖ ≤
      (dev p lo hi 1 0 (abs1 c) r : ℝ) := by
  rw [dev_cast]
  simpa only [Pi.add_def, Rat.cast_one, Rat.cast_zero, add_zero] using
    (norm_polyVal_sub_le p (x := fun k => (midpoint lo hi k : ℝ)) (x' := x)
      (X := fun k => |(midpoint lo hi k : ℝ)|) (dX := fun k => (halfwidth lo hi k : ℝ))
      (t := t) (t' := t) (T := 1) (dT := 0) (W := (abs1 c : ℝ)) (dW := (r : ℝ))
      (w := toC c) (w' := z) (fun _ => le_rfl) (box_distance hx) ht (by simp)
      (norm_toC_le_abs1 c) hz)

end CatalanCore.Uniform.Decay.Machine.Search.StepAux

