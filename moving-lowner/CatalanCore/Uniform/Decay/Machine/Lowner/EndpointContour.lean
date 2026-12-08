module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointUpdate
public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Segment
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter CatalanCore.Decay.WeakGas CatalanCore.Uniform.Decay.Class
open scoped ENNReal

theorem atom_interaction_contour (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (hΓ : AllowedContour D pt Γ) (ρ : ℝ) (K : ℕ) {R : ℝ} (hR : 0≤R)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ K*n →
      ∀ q : I → ℂ, ∀ i : I, ∀ a : Site, ‖a.1‖ ≤ R → a.1.im=0 →
      a.2.1 < (helperCosets D++probeCosets D).length →
      ENNReal.ofReal ((ep D).fugMod 0 a*Real.exp (-(n : ℝ)*(ep D).gasA ρ 0 a) *
        interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => Function.update q i a.1)) ≤
      ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2)) * ∫⁻ s,
        ENNReal.ofReal (interaction (fun (_ : Unit) (_ : I) => (1 : ℝ))
          (fun _ => Function.update q i s.1) *
          Real.exp (-(n : ℝ)*(ep D).gasV pt 0 s)) ∂Γ.measure := by
  obtain ⟨γ,hγ,hzero,hpos,hcone,⟨T,hT,b,hb,htail⟩,rfl⟩ := hΓ.2.2
  filter_upwards [atom_interaction_update D pt ρ K (b+Complex.I) hR hε] with n hn
  intro I hFI hDI hk q i a ha him hv
  let f : ℂ → ℝ := fun z =>
    interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => Function.update q i z) *
      Real.exp (-(n : ℝ)*continuumField D pt z)
  have hf : Continuous f := by
    dsimp [f]
    simp_rw [interaction_update_option,unit_interaction_option_polynomial]
    have hV := continuumField_continuous D pt
    fun_prop
  have hf0 : ∀ z,0≤f z := fun z => mul_nonneg (interaction_nonneg _ _) (Real.exp_pos _).le
  have hseg := FarFactor.terminal_segment_le hγ hT b htail f hf hf0
  have hct : Continuous (fun t : ℝ => f ((b+Complex.I)+(t : ℂ)*Complex.I)) := hf.comp (by fun_prop)
  rw [ofReal_integral_eq_lintegral_ofReal hct.integrableOn_Icc (ae_of_all _ fun t => hf0 _)] at hseg
  have hpoint := hn I hk q i a ha him hv
  have hcompare : (∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (interaction (fun (_ : Unit) (_ : I) => (1 : ℝ))
        (fun _ => Function.update q i ((b+Complex.I)+(t : ℂ)*Complex.I)) *
          Real.exp (-(n : ℝ)*(ep D).gasV pt 0 ((b+Complex.I)+(t : ℂ)*Complex.I,0,0)))) ≤
      ∫⁻ s, ENNReal.ofReal (interaction (fun (_ : Unit) (_ : I) => (1 : ℝ))
        (fun _ => Function.update q i s.1) * Real.exp (-(n : ℝ)*(ep D).gasV pt 0 s))
          ∂(reflectedContour γ).measure := by
    simpa only [f,gasV_eq,continuumField] using hseg
  exact hpoint.trans (mul_le_mul_of_nonneg_left hcompare (by positivity))

#print axioms atom_interaction_contour
end CatalanCore.Uniform.Decay.Machine.Lowner

