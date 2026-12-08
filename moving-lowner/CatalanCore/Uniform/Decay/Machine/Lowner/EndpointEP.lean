module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointFields
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointLIntegral
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter CatalanCore.Decay.WeakGas CatalanCore.Uniform.Decay.Class
open scoped ENNReal

theorem atom_interaction_endpoint (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (K : ℕ) (b : ℂ) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ K*n →
      ∀ q : I → ℂ, ∀ a : Site, ‖a.1‖ ≤ R → a.1.im=0 →
      a.2.1 < (helperCosets D++probeCosets D).length →
      ENNReal.ofReal ((ep D).fugMod 0 a*Real.exp (-(n : ℝ)*(ep D).gasA ρ 0 a) *
        interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ)) (fun _ i => i.elim a.1 q)) ≤
      ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2)) * ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (interaction (fun (_ : Unit) (_ : Option I) => (1 : ℝ))
          (fun _ i => i.elim (b+(t : ℂ)*Complex.I) q) *
          Real.exp (-(n : ℝ)*(ep D).gasV pt 0 (b+(t : ℂ)*Complex.I,0,0))) := by
  obtain ⟨L,hL⟩ := gasA_bounded_below D pt ρ R
  have hV := continuumField_continuous D pt
  have hc : Continuous (fun t : ℝ => continuumField D pt (b+(t : ℂ)*Complex.I)) := by
    exact hV.comp (by fun_prop)
  obtain ⟨M,hM⟩ := (isCompact_Icc.image hc).isBounded.exists_norm_le
  have hM' : ∀ t ∈ Icc (0 : ℝ) 1, continuumField D pt (b+(t : ℂ)*Complex.I) ≤ M := by
    intro t ht
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM _ ⟨t,ht,rfl⟩)
  filter_upwards [weighted_interaction_endpoint_lintegral K b hR (continuumField D pt)
    hV hM' hε] with n hn
  intro I hFI hDI hk q a ha him hv
  rw [Pointwise.fugMod_eq_one D 0 a hv, one_mul]
  have hh := hn I hk q a.1 ha ((ep D).gasA ρ 0 a) (hL a ha him hv)
  simpa only [gasV_eq, continuumField] using hh

#print axioms atom_interaction_endpoint
end CatalanCore.Uniform.Decay.Machine.Lowner
