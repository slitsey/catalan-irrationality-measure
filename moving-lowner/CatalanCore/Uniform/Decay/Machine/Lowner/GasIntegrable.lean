module

public import CatalanCore.Uniform.Decay.Machine.Lowner.GasIntegrable.Moment

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class

/-- The mixed ordinary gas term is integrable for every positive scale, every
particle number, every fixed finite atomic set and arbitrary atom weights. -/
theorem unitGasTerm_integrable (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) (n : ℕ) (hn : 0<n)
    (k : ℕ) (S : Finset Site) (w : Site → ℝ) :
    Integrable (unitGasTerm (k:=k) Prod.fst
      (fun s=>Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)) w S)
      (Measure.pi (fun _=>Γ.measure)) := by
  haveI := allowed_measure_sigmaFinite D pt Γ hΓ
  obtain ⟨d,hd⟩ := FarFactor.allowed_continuumField_coercive D pt Γ hΓ
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let V : ℂ → ℝ := fun z=>(n:ℝ)*continuumField D pt z
  have hV : Continuous V := continuous_const.mul (continuumField_continuous D pt)
  have hv : Measurable (fun s : Site => Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)) := by
    simp only [gasV_eq]
    change Measurable (fun s : Site => Real.exp (-(n:ℝ)*continuumField D pt s.1))
    exact (Real.continuous_exp.comp (continuous_const.mul ((continuumField_continuous D pt).comp continuous_fst))).measurable
  apply GasIntegrable.of_moments Γ.measure Prod.fst measurable_fst _ hv
    (fun s=>(Real.exp_pos _).le) ?_ k w S
  intro m
  have hh := GasIntegrable.allowed_moment D pt Γ hΓ V hV m
    ((n:ℝ)*(2*Real.pi)) ((n:ℝ)*d) (by positivity) (by
      intro s hs
      have hm := mul_le_mul_of_nonneg_left (hd s hs) hnR.le
      dsimp [V]
      nlinarith)
  simpa only [V,gasV_eq,continuumField,neg_mul] using hh

#print axioms unitGasTerm_integrable
end CatalanCore.Uniform.Decay.Machine.Lowner

