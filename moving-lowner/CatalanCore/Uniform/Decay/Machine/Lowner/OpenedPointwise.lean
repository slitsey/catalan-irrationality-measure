module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperCost
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Filter CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped BigOperators

theorem opened_arcTerm_eventually (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ p : ℕ,∀ᶠ n : ℕ in atTop,∀ i : D.familyOf.ι,D.familyOf.Adm i →
      D.toClassDDesign.nativeScale i=n → ∀ S : Finset ℕ,S⊆D.toClassDDesign.common i →
      ∀ k : ℕ,∀ s t : Fin k → ℕ,Function.Injective s → Function.Injective t →
      Finset.univ.image s=D.toClassDDesign.rows i\S →
      Finset.univ.image t=D.toClassDDesign.cols i\S →
      ∀ q : Fin k → ArcLabel D,(∀ j,arcActive D (pt 0) n i.1 (q j)) →
      ∀ h : ℂ,‖h‖≤Real.exp (-ρ*(n : ℝ)) →
      ‖h‖^S.card*arcTerm D γ n i.1 s t q ≤
        Real.exp (ε*(n : ℝ)^2)*Real.exp (-(n : ℝ)^2*(frozen D).energy pt)*
        configurationGasIntegrand D pt γ ρ n S q*(∏ j,arcDensity D γ n (q j))*
        ∏ j,(1+‖scaledConfig D γ (pt 0) n (q j)‖)^p := by
  have hε' : 0<ε/2 := by linarith
  obtain ⟨H,hH,hcount⟩ := configuration_size_bound D
  obtain ⟨p,hpoint⟩ := configuration_bound D pt γ hΓ ρ hε'
  refine ⟨p,?_⟩
  filter_upwards [hpoint,helper_term_eventually D pt γ hΓ H hH hε',eventually_gt_atTop 0]
    with n hpn hhn hn i hi hs S hS k s t hsi hti hsR htC q hq h hh
  have hk : (k : ℝ)≤H*n := by
    have hc := hcount n hn i hs S hS k s hsi hsR
    have hS0 : (0 : ℝ)≤S.card := Nat.cast_nonneg _
    linarith
  have ha := hhn i.1 k hk s t hsi hti q hq
  have hb := hpn i hi hs S hS k s t hsi hti hsR htC q hq h hh
  have h1 := mul_le_mul_of_nonneg_left ha (show 0≤‖h‖^S.card by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (Real.exp_pos (ε/2*(n : ℝ)^2)).le
  have he : Real.exp (ε*(n : ℝ)^2)=Real.exp (ε/2*(n : ℝ)^2)*Real.exp (ε/2*(n : ℝ)^2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (ε/2*(n : ℝ)^2)*(‖h‖^S.card*cauchyTerm D γ (pt 0) n i.1 s t q) := by
      convert h1 using 1 <;> ring
    _ ≤ _ := by convert h2 using 1 <;> rw [he] <;> ring

#print axioms opened_arcTerm_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner
