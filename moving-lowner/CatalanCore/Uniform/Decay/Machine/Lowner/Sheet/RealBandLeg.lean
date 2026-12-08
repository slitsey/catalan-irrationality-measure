module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealBandDensity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealVariableTransform
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex MeasureTheory
open CatalanCore.Uniform.Decay.Machine.Lowner

structure RealDensityLeg (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) where
  U : Set ℂ
  E : ℂ → ℂ
  isOpen : IsOpen U
  contains : ∀ t∈Icc (0 : ℝ) 1, (t : ℂ)∈U
  hol : DifferentiableOn ℂ E U
  trace : ∀ t∈Icc (0 : ℝ) 1, E (t : ℂ)=(f (realParameter a b (t : ℂ)).re : ℂ)

namespace RealDensityLeg
variable {a b : ℝ} {hab : a < b} {f : ℝ → ℝ}
noncomputable def leg (B : RealDensityLeg a b hab f) : AnalyticLeg :=
  restrictLeg (realSmoothLeg a b hab) B.U B.isOpen B.contains
noncomputable def density (B : RealDensityLeg a b hab f) (z : ℂ) : ℂ :=
  (((b-a : ℝ) : ℂ)*(6*z-6*z^2))*B.E z
 theorem density_hol (B : RealDensityLeg a b hab f) : DifferentiableOn ℂ B.density B.leg.W := by
  apply DifferentiableOn.mul _ (B.hol.mono inter_subset_right)
  intro z hz
  change DifferentiableWithinAt ℂ (fun z : ℂ => (((b-a : ℝ) : ℂ)*(6*z-6*z^2))) _ _
  exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (((b-a : ℝ) : ℂ)*(6*z-6*z^2))) z).differentiableWithinAt
 theorem density_eq (B : RealDensityLeg a b hab f) (z : ℂ) :
    B.density z=deriv B.leg.γ z*B.E z := by
  change _=deriv (realParameter a b) z*_
  rw [(realParameter_hasDerivAt a b z).deriv]
  rfl
 theorem ratio (B : RealDensityLeg a b hab f) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    B.density (t : ℂ)/deriv B.leg.γ (t : ℂ)=(f (B.leg.γ (t : ℂ)).re : ℂ) := by
  rw [B.density_eq,mul_div_cancel_left₀ _ (B.leg.deriv_ne_zero t ht),B.trace t (Ioo_subset_Icc_self ht)]
  rfl
 theorem transform (B : RealDensityLeg a b hab f) (z : ℂ) :
    legTransform B.leg B.density z=∫ x in a..b, (f x : ℂ)/(z-(x : ℂ)) := by
  have he : legTransform B.leg B.density z=
      legTransform (realSmoothLeg a b hab)
        (fun τ => deriv (realSmoothLeg a b hab).γ τ*(f ((realSmoothLeg a b hab).γ τ).re : ℂ)) z := by
    unfold legTransform kern
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [B.density_eq,B.trace t ht]
    rfl
  rw [he,realSmooth_leg_transform a b hab (fun w => (f w.re : ℂ))]
  simp only [ofReal_re]
end RealDensityLeg

 theorem exists_bandDensityLeg {d : CoverAux.Data} (c : Band.BandCertificate d)
    (hd : d.Admissible) (hu : Band.EndpointsUncharged d) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (hexp : ∀ w∈CoverAux.upper, Complex.exp (Θ w)=d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv∈c.bands) (hab : iv.1 < iv.2) (A B : ℝ) :
    Nonempty (RealDensityLeg iv.1 iv.2 hab (Band.rawDensity d Θ A B)) := by
  obtain ⟨U,E,hU,hI,hE,he⟩ := bandDensity_exists_analytic c hd hu hΘ hexp hiv hab A B
  exact ⟨⟨U,E,hU,hI,hE,he⟩⟩
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.RealDensityLeg.transform
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.exists_bandDensityLeg
