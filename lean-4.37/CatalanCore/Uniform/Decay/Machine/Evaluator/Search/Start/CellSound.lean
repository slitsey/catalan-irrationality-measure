module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Bounds
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Grid

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

 theorem dev_cast {n : ℕ} (p : List (Term n)) (lo hi : Fin n → ℚ) (T dT W dW : ℚ) :
    (dev p lo hi T dT W dW : ℝ) =
      absVal p (fun k => |(midpoint lo hi k : ℝ)| + (halfwidth lo hi k : ℝ))
        ((T : ℝ) + dT) ((W : ℝ) + dW) -
      absVal p (fun k => |(midpoint lo hi k : ℝ)|) T W := by
  simp only [dev, Rat.cast_sub, majorant_cast, Rat.cast_add, Rat.cast_abs]

 theorem poly_movement {n : ℕ} (p : List (Term n)) {lo hi : Fin n → ℚ} {x : Fin n → ℝ}
    (hx : InBox lo hi x) (t T : ℚ) (ht : |t| ≤ T) (c : Gaussian) (σ : ℚ)
    {w : ℂ} (hw : ‖w - toC c‖ ≤ σ) :
    ‖polyVal p x t w - toC (eval p (midpoint lo hi) t c)‖ ≤
      (dev p lo hi T 0 (abs1 c) σ : ℝ) := by
  have he := norm_polyVal_sub_le p
    (x := fun k => (midpoint lo hi k : ℝ)) (x' := x)
    (X := fun k => |(midpoint lo hi k : ℝ)|)
    (dX := fun k => (halfwidth lo hi k : ℝ))
    (t := t) (t' := t) (T := T) (dT := 0)
    (w := toC c) (w' := w) (W := (abs1 c : ℝ)) (dW := σ)
    (fun k => le_rfl) (fun k => box_distance hx k) (by exact_mod_cast ht)
    (by simp) (norm_toC_le_abs1 c) hw
  have hadd : ((fun k => |(midpoint lo hi k : ℝ)|) + (fun k => (halfwidth lo hi k : ℝ))) =
      (fun k => |(midpoint lo hi k : ℝ)| + (halfwidth lo hi k : ℝ)) := by funext k; rfl
  rw [hadd] at he
  simpa only [eval_toC, dev_cast, Rat.cast_zero, add_zero] using he

 theorem cell_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {M : ℕ}
    {ρ R : ℚ} {c : Gaussian} {i j : ℕ} (hM : 0 < M) (hR : 0 < R)
    (hc : cellTest A lo hi M ρ R c i j = true)
    {x : Fin n → ℝ} (hx : InBox lo hi x) {w : ℂ}
    (hroot : polyVal A.P x (1 / 2) w = 0) (hwR : ‖w - toC A.y₀‖ ≤ R)
    (hwnode : ‖w - toC (node A.y₀ M R i j)‖ ≤ ((4 * R / M : ℚ) : ℝ)) :
    ‖w - toC c‖ ≤ 5 * (ρ : ℝ) := by
  let κ := node A.y₀ M R i j
  let σ : ℚ := 4 * R / M
  have hσ : 0 ≤ (σ : ℝ) := by dsimp [σ]; positivity
  have hRr : 0 ≤ (R : ℝ) := (by exact_mod_cast hR : 0 < (R : ℝ)).le
  have hdist : ‖toC κ - toC A.y₀‖ ≤ (σ : ℝ) + R := by
    calc ‖toC κ - toC A.y₀‖ ≤ ‖toC κ - w‖ + ‖w - toC A.y₀‖ := by simpa only [dist_eq_norm] using dist_triangle (toC κ) w (toC A.y₀)
      _ ≤ _ := add_le_add (by simpa only [norm_sub_rev] using hwnode) hwR
  simp only [cellTest, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (hout | hin) | hzero
  · have hs := sq_toC (sub κ A.y₀)
    rw [toC_sub] at hs
    have hout' : ((R : ℝ) + σ) ^ 2 < ‖toC κ - toC A.y₀‖ ^ 2 := by
      rw [← hs]
      exact_mod_cast hout
    nlinarith [norm_nonneg (toC κ - toC A.y₀)]
  · have hs := sq_toC (sub κ c)
    rw [toC_sub] at hs
    have hσr : (σ : ℝ) ≤ 5 * (ρ : ℝ) := by exact_mod_cast hin.1
    have hin' : ‖toC κ - toC c‖ ^ 2 ≤ (5 * (ρ : ℝ) - σ) ^ 2 := by
      rw [← hs]
      exact_mod_cast hin.2
    have hnorm : ‖toC κ - toC c‖ ≤ 5 * (ρ : ℝ) - σ := by nlinarith [norm_nonneg (toC κ - toC c)]
    have htri : ‖w - toC c‖ ≤ ‖w - toC κ‖ + ‖toC κ - toC c‖ := by
      simpa only [dist_eq_norm] using dist_triangle w (toC κ) (toC c)
    exact htri.trans (by linarith)
  · have hmove := poly_movement A.P hx (1 / 2) (1 / 2) (by norm_num) κ σ hwnode
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hmove
    rw [hroot, zero_sub, norm_neg] at hmove
    have hlow := absM_le_norm_toC (eval A.P (midpoint lo hi) (1 / 2) κ)
    have hzero' : (dev A.P lo hi (1 / 2) 0 (abs1 κ) σ : ℝ) <
        (absM (eval A.P (midpoint lo hi) (1 / 2) κ) : ℝ) := by exact_mod_cast hzero
    linarith

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
