module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.CellSound

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

private theorem halfwidth_nonneg {n : ℕ} {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) (k : Fin n) : 0 ≤ (halfwidth lo hi k : ℝ) := by
  have hk := hbox k
  simp only [halfwidth, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (by norm_num)

 theorem dev_norm_le {n : ℕ} (p : List (Term n)) {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) (c : Gaussian) (r : ℚ) (hr : 0 ≤ r) :
    absVal p ((fun k => |(midpoint lo hi k : ℝ)|) + (fun k => (halfwidth lo hi k : ℝ)))
        1 (‖toC c‖ + r) - absVal p (fun k => |(midpoint lo hi k : ℝ)|) 1 ‖toC c‖ ≤
      (dev p lo hi 1 0 (abs1 c) r : ℝ) := by
  rw [dev_cast]
  norm_num only [Rat.cast_one, Rat.cast_zero, add_zero]
  have he := absVal_increment_mono p (X := fun k => |(midpoint lo hi k : ℝ)|)
    (Y := fun k => |(midpoint lo hi k : ℝ)| + (halfwidth lo hi k : ℝ))
    (T := 1) (W := ‖toC c‖) (V := (abs1 c : ℝ)) (r := r)
    (fun k => abs_nonneg _) (fun k => le_add_of_nonneg_right (halfwidth_nonneg hbox k))
    (by norm_num) (norm_nonneg _) (norm_toC_le_abs1 c) (by exact_mod_cast hr)
  have hadd : ((fun k => |(midpoint lo hi k : ℝ)|) + (fun k => (halfwidth lo hi k : ℝ))) =
      (fun k => |(midpoint lo hi k : ℝ)| + (halfwidth lo hi k : ℝ)) := by funext k; rfl
  rw [hadd]
  exact he

 theorem dev_norm_nonneg {n : ℕ} (p : List (Term n)) {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) (c : Gaussian) (r : ℚ) (hr : 0 ≤ r) :
    0 ≤ absVal p ((fun k => |(midpoint lo hi k : ℝ)|) + (fun k => (halfwidth lo hi k : ℝ)))
        1 (‖toC c‖ + r) - absVal p (fun k => |(midpoint lo hi k : ℝ)|) 1 ‖toC c‖ := by
  apply sub_nonneg.mpr
  apply absVal_mono p (fun k => abs_nonneg _) _ (by norm_num) le_rfl (norm_nonneg _) _
  · intro k
    change |(midpoint lo hi k : ℝ)| ≤ |(midpoint lo hi k : ℝ)| + (halfwidth lo hi k : ℝ)
    exact le_add_of_nonneg_right (halfwidth_nonneg hbox k)
  · exact le_add_of_nonneg_right (by exact_mod_cast hr)

 theorem check_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {M : ℕ}
    {ρ R : ℚ} {c : Gaussian} (h : check A lo hi M ρ R c = true) :
    A.StartOK lo hi (toC c) ρ := by
  let xd : Fin n → ℝ := fun k => midpoint lo hi k
  let wd : Fin n → ℝ := fun k => halfwidth lo hi k
  let S := eval (derivY A.P) (midpoint lo hi) (1 / 2) c
  let q := inv S
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hM, hρ, hR, hbox, hs, hsd, hres, hρR, hcR⟩, hcells⟩
  change abs1 (sub (1, 0) (mul q S)) ≤ 1 / 16 at hs
  change abs1 q * dev (derivY A.P) lo hi 1 0 (abs1 c) (5 * ρ) ≤ 1 / 16 at hsd
  change (8 / 7 : ℚ) * abs1 q *
    (abs1 (eval A.P (midpoint lo hi) (1 / 2) c) + dev A.P lo hi 1 0 (abs1 c) 0) ≤ ρ at hres
  have habs : |xd| = (fun k => |(midpoint lo hi k : ℝ)|) := by funext k; rfl
  have hρ0 : 0 ≤ (ρ : ℝ) := (by exact_mod_cast hρ : 0 < (ρ : ℝ)).le
  have hq0 : 0 ≤ (abs1 q : ℝ) := by dsimp [abs1]; positivity
  have hq : ‖toC q‖ ≤ (abs1 q : ℝ) := norm_toC_le_abs1 q
  have hOne : toC (1, 0) = 1 := by apply Complex.ext <;> simp [toC]
  apply CurveIntegral.startOK (xd := xd) (wd := wd) (q := toC q) (r := 5 * (ρ : ℝ)) (R := R)
    (fun x hx k => box_distance hx k) hρ0 (by exact_mod_cast (by linarith : ρ < 5 * ρ))
  · have he := norm_toC_le_abs1 (sub (1, 0) (mul q S))
    rw [toC_sub, toC_mul, hOne, eval_toC] at he
    have hs' := (Rat.cast_le (K := ℝ)).mpr hs
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hs' 
    simpa only [S, xd, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using he.trans hs' 
  · have hd := dev_norm_le (derivY A.P) hbox c (5 * ρ) (by positivity)
    have hd0 := dev_norm_nonneg (derivY A.P) hbox c (5 * ρ) (by positivity)
    have hs' := (Rat.cast_le (K := ℝ)).mpr hsd
    norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hs' 
    have he := (mul_le_mul hq hd hd0 hq0).trans hs'
    simpa only [habs, xd, wd, Rat.cast_mul, Rat.cast_ofNat] using he
  · have hd := dev_norm_le A.P hbox c 0 le_rfl
    have hd0 := dev_norm_nonneg A.P hbox c 0 le_rfl
    have hf := norm_toC_le_abs1 (eval A.P (midpoint lo hi) (1 / 2) c)
    rw [eval_toC] at hf
    have he := mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 8 / 7))
      (add_le_add hf hd) (add_nonneg (norm_nonneg _) hd0) (by positivity : 0 ≤ (8 / 7 : ℝ) * (abs1 q : ℝ))
    have hres' := (Rat.cast_le (K := ℝ)).mpr hres
    norm_num only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] at hres'
    simpa only [habs, xd, wd, Rat.cast_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, add_zero] using he.trans hres' 
  · have hs := sq_toC (sub c A.y₀)
    rw [toC_sub] at hs
    have hs' : ‖toC c - toC A.y₀‖ ^ 2 ≤ ((R : ℝ) - ρ) ^ 2 := by rw [← hs]; exact_mod_cast hcR
    have hρR' : (ρ : ℝ) ≤ R := by exact_mod_cast hρR
    change ‖toC c - toC A.y₀‖ + (ρ : ℝ) ≤ R
    nlinarith [norm_nonneg (toC c - toC A.y₀)]
  · intro x hx w hw hwR
    change ‖w - toC A.y₀‖ ≤ (R : ℝ) at hwR
    obtain ⟨i, hiNode, j, hjNode, hnode⟩ := grid_cover A.y₀ M R hM hR w hwR
    have hcell : cellTest A lo hi M ρ R c i j = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hcells i hiNode) j hjNode
    exact cell_sound hM hR hcell hx hw hwR hnode

 theorem run_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {p : Params} {c : Gaussian} (h : run A lo hi p = some c) : A.StartOK lo hi (toC c) p.ρ := by
  obtain ⟨k, hk, hc⟩ := run_certificate h
  exact check_sound hc

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
#print axioms CatalanCore.Uniform.Decay.Machine.Search.StartAux.run_sound

