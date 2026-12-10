module

public import CatalanCore.Uniform.Decay.Machine.RH.Main
public import CatalanCore.Uniform.Root.G239.Measure
public import CatalanCore.Uniform.Root.G239.Curve.Assembly

@[expose] public section

set_option linter.style.longLine false

/-! # μ(G) ≤ 238.9791 -/
namespace CatalanCore.Uniform.Root.G239

open Filter CatalanCore.Uniform CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore.GNV CatalanCore.GNV.Witness CatalanCore.Uniform.Decay.Machine CatalanCore.Uniform.Decay.Machine.RH

/-- **Piece 8.** G239's curve. -/
theorem g239_curve : ∃ C : Curve g239, 6519.75127 * ((4 : ℕ) : ℝ) ^ 2 ≤ C.rate ∧ C.Reaches (265.483 * ((4 : ℕ) : ℝ)) := by
  exact Curve.g239_curve_from_quartic

theorem g239_decay : HasScaledDecayD (betaMeasureFamily betaG239) id 2 (6519.75127 : ℝ) (265.483 : ℝ) := by
  obtain ⟨C, hD, hρ⟩ := g239_curve
  have h := DecayBound.toReal (RH.root g239_admissible (by norm_num : 0 < 4) C hD hρ)
  unfold betaMeasureFamily
  rw [betaG239_base, betaG239_stride]
  exact h

open CatalanCore.Uniform.Content.Generic.UR.BetaLHead in
/-- **Catalan's constant has irrationality measure at most 238.9791.** -/
theorem catalan_measure : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-(238.9791 : ℝ)) < |OAI.InternalCatalan.catalan - (p : ℝ) / q| := by
  obtain ⟨e, he, hval, -⟩ := (betaFastEvalVLTN betaAIface (fun _ => 4)
    (fun S => TailCompiler.scorePeriod (betaTemplateB0PadOf S)) (fun _ => by norm_num)
    (fun S X => betaTailL_eq (by norm_num) _ S rfl X)).run_eval betaG239 betaG239_guard g239E
    g239_value
  have hv := g239_hv e hval
  have h1 : (58.600231 : ℝ) ≤ (6519.75127 : ℝ) + (betaType.rootValue betaG239 e).eval := by
    norm_num at hv ⊢; linarith
  have hGap : (0 : ℝ) < (6519.75127 : ℝ) + (betaType.rootValue betaG239 e).eval := by linarith
  have hκ := betaDegreeSlope_pos betaG239 betaG239_guard
  refine beta_design_measure betaG239 betaG239_guard he g239_decay hGap (by norm_num) ?_ ?_
  · rw [betaG239_slope]
    have h2 : (211 / 4 : ℝ) / ((6519.75127 : ℝ) + (betaType.rootValue betaG239 e).eval) ≤ (211 / 4 : ℝ) / 58.600231 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
    calc (265.483 : ℝ) * ((211 / 4 : ℝ) / ((6519.75127 : ℝ) + (betaType.rootValue betaG239 e).eval))
        ≤ 265.483 * ((211 / 4 : ℝ) / 58.600231) := by gcongr
      _ < 238.9791 := by norm_num
  · intro a b ha hab _
    have h := g239_nvWindow_final (μ := (238.9791 : ℝ)) (lt_trans (div_pos hκ hGap) ha) hab
    unfold betaMeasureFamily
    rw [betaG239_base, betaG239_stride]
    exact h

#print axioms catalan_measure

end CatalanCore.Uniform.Root.G239
