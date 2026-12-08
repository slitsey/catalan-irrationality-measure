module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Geometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.SourceProduct

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open CatalanLambda.Decay (cexpr)
open scoped BigOperators Classical

/-- The interaction and the gasV/gasA factors of the same physical configuration,
before the bounded endpoint-support replacement in the partition assembly. -/
noncomputable def configurationGasIntegrand (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (ρ : ℝ) (n : ℕ) {k : ℕ} (S : Finset ℕ) (q : Fin k → ArcLabel D) : ℝ :=
  configInteraction D γ (pt 0) n S q*(∏ j,configGasWeight D pt γ ρ n (q j))*
    ∏ a ∈ S,probeGasWeight D pt ρ n a

 theorem configurationGasIntegrand_nonneg (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (ρ : ℝ) (n : ℕ) {k : ℕ} (S : Finset ℕ) (q : Fin k → ArcLabel D) :
    0≤configurationGasIntegrand D pt γ ρ n S q := by
  exact mul_nonneg (mul_nonneg (interaction_nonneg _ _)
    (Finset.prod_nonneg (fun j _=>configGasWeight_nonneg D pt γ ρ n (q j))))
    (Finset.prod_nonneg (fun a _=>(Real.exp_pos _).le))

/-- Uniform opened-term comparison. It includes the actual source and residue
weights, arbitrary bounded deletions, and one displacement per probe. Only the
fixed polynomial far-point factor and the genuine arc density remain outside
the gas integrand. No support restriction is imposed on endpoint helpers. -/
theorem configuration_bound (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ p : ℕ,∀ᶠ n : ℕ in atTop,∀ i : D.familyOf.ι,D.familyOf.Adm i →
      D.toClassDDesign.nativeScale i=n → ∀ S : Finset ℕ,S⊆D.toClassDDesign.common i →
      ∀ k : ℕ,∀ s t : Fin k → ℕ,Function.Injective s → Function.Injective t →
      Finset.univ.image s=D.toClassDDesign.rows i\S →
      Finset.univ.image t=D.toClassDDesign.cols i\S →
      ∀ q : Fin k → ArcLabel D,(∀ j,arcActive D (pt 0) n i.1 (q j)) →
      ∀ h : ℂ,‖h‖≤Real.exp (-ρ*(n:ℝ)) →
      ‖h‖^S.card*cauchyTerm D γ (pt 0) n i.1 s t q ≤
        Real.exp (ε*(n:ℝ)^2)*Real.exp (-(n:ℝ)^2*(frozen D).energy pt)*
        configurationGasIntegrand D pt γ ρ n S q*(∏ j,arcDensity D γ n (q j))*
        ∏ j,(1+‖scaledConfig D γ (pt 0) n (q j)‖)^p := by
  have hε' : 0<ε/2 := by linarith
  obtain ⟨p,hcore⟩ := normalized_configuration_bound D pt γ hΓ hε'
  obtain ⟨H,hH,hcount⟩ := configuration_size_bound D
  have hsource := source_fields_configuration_bound D pt γ hΓ ρ H hH hε'
  refine ⟨p,?_⟩
  filter_upwards [hcore,hsource,eventually_gt_atTop 0] with n hcn hsn hn i hi hs S hS k s t hsi hti hsR htC q hq h hh
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hQ : 0≤configInteraction D γ (pt 0) n S q := interaction_nonneg _ _
  have hpoly : 0≤∏ j,(1+‖scaledConfig D γ (pt 0) n (q j)‖)^p := by positivity
  have hden : 0≤∏ j,arcDensity D γ n (q j) := Finset.prod_nonneg (fun j _=>arcDensity_nonneg D γ n (q j))
  by_cases hz : Function.Injective (configHelper D γ (pt 0) n ∘ q)
  · have hc (j : Fin k) (a : ℕ) := active_helper_ne_nat D pt γ hΓ n i.1 hn (q j) (hq j) a
    have hZ := scaled_configuration_injective D γ (pt 0) hn S q hz hc
    have hz' : Function.Injective (scaledConfig D γ (pt 0) n ∘ q) := by
      intro a b he
      exact hz ((div_left_inj₀ hnC).mp he)
    have hc' (j : Fin k) (a : ℕ) (ha : a∈D.rows i∪D.cols i) :
        scaledConfig D γ (pt 0) n (q j)≠(a:ℂ)/(n:ℂ) :=
      fun he=>hc j a ((div_left_inj₀ hnC).mp he)
    have hnorm := hcn i hi hs S hS k s t hsi hti hsR htC q hq hZ hc'
    have hsiC : Function.Injective (fun j=>(s j:ℂ)) := by
      intro a b he
      change (s a:ℂ)=(s b:ℂ) at he
      exact hsi (by exact_mod_cast he)
    have htiC : Function.Injective (fun j=>(t j:ℂ)) := by
      intro a b he
      change (t a:ℂ)=(t b:ℂ) at he
      exact hti (by exact_mod_cast he)
    have hres := mul_le_mul
      (cauchy_rescale_norm_le hn (configHelper D γ (pt 0) n ∘ q) (fun j=>(s j:ℂ)) hz hsiC (fun j a=>hc j (s a)))
      (cauchy_rescale_norm_le hn (configHelper D γ (pt 0) n ∘ q) (fun j=>(t j:ℂ)) hz htiC (fun j a=>hc j (t a)))
      (norm_nonneg _) (norm_nonneg _)
    have hw : 0≤‖h‖^S.card*(∏ j,‖arcWeight D γ n i.1 (q j)‖) := by positivity
    have hraw := mul_le_mul_of_nonneg_left (hres.trans hnorm) hw
    have hsf := hsn i.1 k S q hz' hq (hcount n hn i hs S hS k s hsi hsR) h hh
    have hnonneg : 0≤Real.exp (ε/2*(n:ℝ)^2)*Real.exp (-(n:ℝ)^2*(frozen D).energy pt)*
        configInteraction D γ (pt 0) n S q*(∏ j,(1+‖scaledConfig D γ (pt 0) n (q j)‖)^p) := by positivity
    have hfinal := mul_le_mul_of_nonneg_left hsf hnonneg
    have he : Real.exp (ε*(n:ℝ)^2)=Real.exp (ε/2*(n:ℝ)^2)*Real.exp (ε/2*(n:ℝ)^2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ (Real.exp (ε/2*(n:ℝ)^2)*Real.exp (-(n:ℝ)^2*(frozen D).energy pt)*
        configInteraction D γ (pt 0) n S q*(∏ j,(1+‖scaledConfig D γ (pt 0) n (q j)‖)^p))*
        (‖h‖^S.card*(∏ j,‖arcWeight D γ n i.1 (q j)‖)*bareFields D pt γ n S q) := by
          convert hraw using 1 <;> (try simp only [cauchyTerm,Function.comp_def]) <;> ring
      _ ≤ _ := by convert hfinal using 1 <;> (try simp only [he,configurationGasIntegrand]) <;> ring
  · have hz' : ∃ a b : Fin k,configHelper D γ (pt 0) n (q a)=configHelper D γ (pt 0) n (q b) ∧ a≠b := by
      by_contra hnone
      apply hz
      intro a b he
      by_contra hab
      exact hnone ⟨a,b,he,hab⟩
    obtain ⟨a,b,he,hne⟩ := hz'
    have he0 : cexpr (fun l=>configHelper D γ (pt 0) n (q l)) (fun j=>(s j:ℂ))=0 :=
      cauchy_zero_of_collision (configHelper D γ (pt 0) n ∘ q) (fun j=>(s j:ℂ)) hne he
    simp only [cauchyTerm,he0,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (configurationGasIntegrand_nonneg D pt γ ρ n S q)) hden) hpoly

#print axioms configuration_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise



