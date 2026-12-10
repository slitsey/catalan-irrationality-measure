module
public import CatalanCore.Uniform.Content.Generic.UR.BetaTypeMeasure
public import CatalanCore.GNV.Witness.HLFinal
public import CatalanCore.Uniform.Root.G239.G239LValue
public import CatalanCore.Uniform.Root.G239.G239LBound
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Root.G239
open Filter CatalanCore.Uniform CatalanCore.Uniform.Content.Generic.HOL
open CatalanCore.Uniform.Content.Generic.UR
open CatalanCore.GNV.Witness

/-- **The G239 measure theorem.** Catalan's constant has irrationality measure at most `238.9791`
(the stride-4 G239 design, `betaG239`, matched Beta type, raw basis).

Constants:
* decay `D = 6519.75127` at the neighbourhood exponent `ρ = 265.483` (`g239_decay`);
* content value `v = (betaType.rootValue betaG239 e).eval ≥ -6461.151039` (`g239_hv`),
  so `D + v ≥ 58.600231`;
* slope `κ = 211/4` (`betaG239_slope`); then `265.483 * (211/4) / 58.600231 < 238.9791`.

Nonvanishing is `g239_nvWindow_final`. The theorem takes the template integral, its value and the
decay as hypotheses; `catalan_measure` in `Decay.lean` supplies all three. -/
theorem g239_measure_of_value {e : ClosedExpr}
    (he : classIntegrateC (betaType.conductor betaG239) (betaType.template betaG239.compile)
      (betaType.window betaG239) = some e)
    (hv : (-6461151039 / 1000000 : ℝ) ≤ (betaType.rootValue betaG239 e).eval)
    (hDecay : HasScaledDecayD (betaMeasureFamily betaG239) id 2
      (6519.751280379253 : ℝ) (265.483 : ℝ)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(238.9791 : ℝ)) < |OAI.InternalCatalan.catalan - (p : ℝ) / q| := by
  have hGap : (0 : ℝ) < (6519.751280379253 : ℝ) + (betaType.rootValue betaG239 e).eval := by
    norm_num at hv ⊢; linarith
  have hslope := betaG239_slope
  have hκ := betaDegreeSlope_pos betaG239 betaG239_guard
  refine beta_design_measure betaG239 betaG239_guard he hDecay hGap (by norm_num) ?_ ?_
  · rw [hslope]
    have h1 : (58.600241 : ℝ) ≤ (6519.751280379253 : ℝ) + (betaType.rootValue betaG239 e).eval := by
      norm_num at hv ⊢; linarith
    have h2 : (211 / 4 : ℝ) / ((6519.751280379253 : ℝ) + (betaType.rootValue betaG239 e).eval)
        ≤ (211 / 4 : ℝ) / 58.600241 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
    calc (265.483 : ℝ) * ((211 / 4 : ℝ) /
          ((6519.751280379253 : ℝ) + (betaType.rootValue betaG239 e).eval))
        ≤ 265.483 * ((211 / 4 : ℝ) / 58.600241) := by gcongr
      _ < 238.9791 := by norm_num
  · intro a b ha hab _
    have hD := hGap
    have hapos : (0 : ℝ) < a :=
      lt_trans (div_pos hκ hD) ha
    have h := g239_nvWindow_final (μ := (238.9791 : ℝ)) hapos hab
    unfold betaMeasureFamily
    rw [betaG239_base, betaG239_stride]
    exact h

#print axioms g239_measure_of_value

open CatalanCore.Uniform.Content.Generic.UR.BetaLHead in
/-- **The G239 measure theorem, conditional only on the decay.** The template integral `e′` is the
kernel-checked `g239E` (lookup head, lookup tail, fast post stage; `g239_value`), its value is
bounded below by the fast ψ bound (`g239_hv`). -/
theorem g239_measure
    (hDecay : HasScaledDecayD (betaMeasureFamily betaG239) id 2
      (6519.751280379253 : ℝ) (265.483 : ℝ)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-(238.9791 : ℝ)) < |OAI.InternalCatalan.catalan - (p : ℝ) / q| := by
  obtain ⟨e, he, hval, -⟩ := (betaFastEvalVLTN betaAIface (fun _ => 4)
    (fun S => TailCompiler.scorePeriod (betaTemplateB0PadOf S)) (fun _ => by norm_num)
    (fun S X => betaTailL_eq (by norm_num) _ S rfl X)).run_eval betaG239 betaG239_guard g239E
    g239_value
  exact g239_measure_of_value he (g239_hv e hval) hDecay

#print axioms g239_measure
end CatalanCore.Uniform.Root.G239
