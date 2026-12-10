module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GasDensity
public import CatalanCore.Uniform.Decay.Machine.Lowner.FiniteDensity
public import CatalanCore.Uniform.Decay.Machine.Lowner.SourcePushforward
public import CatalanCore.Uniform.Decay.Machine.Lowner.InteriorHelpers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped ENNReal BigOperators

theorem reflected_support_nonreal (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) :
    ∀ s∈(reflectedContour γ).support,s.1.im≠0 := by
  rintro s ⟨p,hp,t,ht,rfl⟩
  simp only [reflectedContour,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact ((allowed_path_data hΓ).2.2.1 t ht).ne'
  · simpa only [ContourPath.site,Complex.star_def,Complex.conj_im,neg_ne_zero] using
      ((allowed_path_data hΓ).2.2.1 t ht).ne'

theorem mixedDensity_ae_continuum (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ) (n : ℕ) :
    mixedDensity D pt ρ n =ᵐ[(reflectedContour γ).measure] continuumDensity D pt n := by
  filter_upwards [(reflectedContour γ).measure_ae_support] with s hs
  exact if_neg (reflected_support_nonreal D pt γ hΓ s hs)

theorem weighted_configMeasure (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ) (n : ℕ)
    (P : ClassDPhysicalPaths D) (r : ℕ) (x : ℝ) :
    (configMeasure P r γ x n).withDensity (fun s => ENNReal.ofReal (mixedDensity D pt ρ n s)) =
      (reflectedContour γ).measure.withDensity (fun s => ENNReal.ofReal (continuumDensity D pt n s))+
        ∑ q∈groupedResidueLabels D r P.crossing, ENNReal.ofReal (atomDensity D pt ρ n (configSite D γ x n (Sum.inr q))) •
          Measure.dirac (configSite D γ x n (Sum.inr q)) := by
  classical
  have hcont : (reflectedContour γ).measure.withDensity (fun s => ENNReal.ofReal (mixedDensity D pt ρ n s)) =
      (reflectedContour γ).measure.withDensity (fun s => ENNReal.ofReal (continuumDensity D pt n s)) :=
    withDensity_congr_ae ((mixedDensity_ae_continuum D pt γ hΓ ρ n).mono fun s hs => congrArg ENNReal.ofReal hs)
  have hreal (q : (GroupedResidueLabel D)) : mixedDensity D pt ρ n (configSite D γ x n (Sum.inr q))=
      atomDensity D pt ρ n (configSite D γ x n (Sum.inr q)) := if_pos (helper_site_real D γ x n q)
  have hsum (A : Finset (GroupedResidueLabel D)) :
      (∑ q∈A,Measure.dirac (configSite D γ x n (Sum.inr q))).withDensity
        (fun s => ENNReal.ofReal (mixedDensity D pt ρ n s)) =
      ∑ q∈A,ENNReal.ofReal (atomDensity D pt ρ n (configSite D γ x n (Sum.inr q))) •
        Measure.dirac (configSite D γ x n (Sum.inr q)) := by
    rw [withDensity_finset_sum]
    simp only [dirac_withDensity,hreal]
  rw [configMeasure,withDensity_add_measure,hcont,hsum]

#print axioms weighted_configMeasure
end CatalanCore.Uniform.Decay.Machine.Lowner


