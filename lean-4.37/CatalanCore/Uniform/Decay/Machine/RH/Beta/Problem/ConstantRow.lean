module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ConstantColumn
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LocalRow
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowGerms

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Metric MeasureTheory Matrix

theorem analyticAt_constantColumn_outside (p : Tuple) {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    AnalyticAt ℂ (constantColumn p) (x : ℂ) := by
  let δ : ℝ := if x < 0 then -x else x - 1
  have hδ : 0 < δ := by
    rcases hx with hx | hx
    · simpa only [δ, if_pos hx] using neg_pos.mpr hx
    · simpa only [δ, if_neg (show ¬x < 0 by linarith)] using sub_pos.mpr hx
  have hsep : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), δ ≤ ‖(s : ℂ) - (x : ℂ)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [δ]
    rcases hx with hx | hx
    · rw [if_pos hx, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.1]
    · rw [if_neg (by linarith), abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.2]
  exact analyticAt_const.mul (analyticAt_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_constantDensity p) hδ hsep)

noncomputable def constantRow (p : Tuple) (z : ℂ) : Fin 4 → ℂ := ![0, 0, 1, constantColumn p z]

theorem constantRow_jump {p : Tuple} (hp : p.Adm) (t k : ℂ) (a : ℝ)
    (hn : a ≠ -1) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ F : ℂ → Fin 4 → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
      (0 < z.im → constantRow p z = F z) ∧
      (z.im < 0 → constantRow p z ᵥ* jump p t k a z = F z) := by
  apply row_germ_of_scalar_germs (P := fun _ : ℂ => (0 : ℂ)) (fun _ _ => analyticAt_const)
    (fun _ => rfl) (fun _ => rfl) hn h1
  · refine ⟨fun _ => 1, analyticAt_const, Eventually.of_forall (fun z => ⟨fun _ => rfl, fun _ => ?_⟩)⟩
    simp [jump_third, constantRow]
  · by_cases ha : 0 ≤ a ∧ a < 1
    · obtain ⟨K, hK, hrel⟩ := constantColumn_jump hp
        (show a ∈ Ioo (0 : ℝ) 1 from ⟨lt_of_le_of_ne ha.1 (Ne.symm h0), ha.2⟩)
      refine ⟨K, hK, Eventually.of_forall (fun z => ⟨(hrel z).1, fun hi => ?_⟩)⟩
      rw [jump_fourth, if_pos ha]
      simpa [constantRow] using (hrel z).2 hi
    · have hout : a < 0 ∨ 1 < a := by
        rcases lt_or_ge a 0 with h | h
        · exact Or.inl h
        · exact Or.inr (by by_contra hh; apply ha; exact ⟨h, lt_of_le_of_ne (not_lt.mp hh) h1⟩)
      refine ⟨constantColumn p, analyticAt_constantColumn_outside p hout,
        Eventually.of_forall (fun z => ⟨fun _ => rfl, fun _ => ?_⟩)⟩
      rw [jump_fourth, if_neg ha, add_zero]
      rfl

theorem constantRow_regular_endpoint_bound {p : Tuple} (hp : p.Adm) {c : ℂ} (hc : ‖c‖ < 3) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖constantRow p z‖ ≤ C := by
  obtain ⟨B, hB⟩ := constantColumn_local_bound hp
  refine ⟨max B 1, ?_⟩
  have hb : ∀ᶠ z : ℂ in 𝓝 c, ‖z‖ < 3 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem hc)
  filter_upwards [hb] with z hz
  intro hi
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ max B 1)).mpr
  intro i
  fin_cases i
  · exact le_trans (by norm_num [constantRow]) (le_max_right B 1)
  · exact le_trans (by norm_num [constantRow]) (le_max_right B 1)
  · exact le_trans (by norm_num [constantRow]) (le_max_right B 1)
  · exact (hB z hi hz).trans (le_max_left _ _)

theorem constantRow_local {p : Tuple} (hp : p.Adm) (t k : ℂ) : IsLocalRow p t k (constantRow p) where
  holo := by
    apply differentiableOn_pi.mpr
    intro i
    fin_cases i
    · exact differentiableOn_const (0 : ℂ)
    · exact differentiableOn_const (0 : ℂ)
    · exact differentiableOn_const (1 : ℂ)
    · exact differentiableOn_constantColumn p
  jump := constantRow_jump hp t k
  zero := constantRow_regular_endpoint_bound hp (by norm_num : ‖(0 : ℂ)‖ < 3)
  one := constantRow_regular_endpoint_bound hp (by norm_num : ‖(1 : ℂ)‖ < 3)
  neg_one := by
    obtain ⟨B, hB⟩ := constantColumn_local_bound hp
    refine ⟨max B 1, ?_⟩
    have hb : ∀ᶠ z : ℂ in 𝓝 (-1 : ℂ), ‖z‖ < 3 :=
      continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem (by norm_num : ‖(-1 : ℂ)‖ < 3))
    have hd : ∀ᶠ z : ℂ in 𝓝 (-1 : ℂ), ‖z + 1‖ < 1 := by
      have hc : Continuous (fun z : ℂ => ‖z + 1‖) := by fun_prop
      exact hc.continuousAt.eventually (isOpen_Iio.eventually_mem (by norm_num : ‖(-1 : ℂ) + 1‖ < 1))
    filter_upwards [hb, hd] with z hz hdz
    intro hi
    have hpz : 0 < ‖z + 1‖ := by
      apply norm_pos_iff.mpr
      intro he
      have hh := congrArg Complex.im he
      exact hi (by simpa using hh)
    have hr : (1 : ℝ) ≤ ‖z + 1‖ ^ (-1 / 2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpz hdz.le (by norm_num)
    refine ⟨?_, ?_, ?_, (hB z hi hz).trans (le_max_left _ _)⟩
    · change ‖(0 : ℂ)‖ ≤ max B 1
      norm_num
    · change ‖(0 : ℂ)‖ ≤ max B 1
      norm_num
    · change ‖(1 : ℂ)‖ ≤ max B 1 * ‖z + 1‖ ^ (-1 / 2 : ℝ)
      rw [norm_one]
      exact (le_max_right B 1).trans (le_mul_of_one_le_right (by positivity) hr)

#print axioms constantRow_local

end CatalanCore.Uniform.Decay.Machine.RH.Beta
