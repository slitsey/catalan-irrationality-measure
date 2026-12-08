module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ProbeGas
public import CatalanCore.Uniform.Decay.Machine.Lowner.Instances
public import CatalanCore.Uniform.Decay.Machine.Lowner.SourcePushforward
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas MeasureTheory Filter
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false in
theorem configurationGasIntegrand_eq_unitGasTerm (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ)
    (i : D.familyOf.ι) (T : Finset i.2) {n k : ℕ} (hn : 0<n)
    (hs : D.toClassDDesign.nativeScale i=n) (q : Fin k → ArcLabel D)
    (hq : ∀ j,arcActive D (pt 0) n i.1 (q j)) :
    configurationGasIntegrand D pt γ ρ n (D.toClassDDesign.probeNodes i T) q =
      unitGasTerm Prod.fst (mixedDensity D pt ρ n) (atomDensity D pt ρ n)
        (memberProbeSites D i T n hs) (configSite D γ (pt 0) n ∘ q) := by
  classical
  have hw : (∏ j,configGasWeight D pt γ ρ n (q j)) =
      ∏ j,mixedDensity D pt ρ n (configSite D γ (pt 0) n (q j)) :=
    Finset.prod_congr rfl fun j _ => configGasWeight_eq_mixedDensity D pt γ hΓ ρ hn i.1 (q j) (hq j)
  rw [configurationGasIntegrand,hw,configInteraction_probeSites D γ (pt 0) i T hn hs q,
    ← memberProbeSites_atom_product D pt ρ i T hn hs]
  dsimp only [Site] at *
  unfold unitGasTerm
  conv_lhs => enter [1,1]; rw [interaction_canonical]
  letI : DecidableEq (ℂ × ℕ × ℕ) := Classical.decEq _
  conv_rhs => enter [2]; rw [interaction_canonical]
  simp only [Function.comp_def]
  ac_rfl
noncomputable def polynomialGasTerm (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n p : ℕ) {k : ℕ} (S : Finset Site) (u : Fin k → Site) : ℝ≥0∞ :=
  ENNReal.ofReal (unitGasTerm Prod.fst (mixedDensity D pt ρ n) (atomDensity D pt ρ n) S u)*
    ∏ j,ENNReal.ofReal ((1+‖(u j).1‖)^p)

theorem polynomialGasTerm_measurable (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n p k : ℕ) (S : Finset Site) : Measurable (polynomialGasTerm D pt ρ n p (k := k) S) := by
  classical
  apply Measurable.mul
  · exact ENNReal.measurable_ofReal.comp (measurable_unitGasTerm Prod.fst _ _ measurable_fst
      (mixedDensity_measurable D pt ρ n) S)
  · exact Finset.measurable_prod _ fun j _ => by
      exact ((measurable_const.add (measurable_fst.comp (measurable_pi_apply j)).norm).pow_const p).ennreal_ofReal

end CatalanCore.Uniform.Decay.Machine.Lowner






