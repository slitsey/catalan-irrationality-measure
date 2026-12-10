module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointFields
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Probe
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.SourceProduct
public import CatalanCore.Uniform.Decay.Machine.Lowner.ReferencePaths
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

noncomputable def continuumDensity (D : ClassDRationalDesign) (pt : ℕ → ℝ) (n : ℕ) (s : Site) : ℝ :=
  Real.exp (-(n : ℝ)*(ep D).gasV pt 0 s)

noncomputable def atomDensity (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ) (n : ℕ) (s : Site) : ℝ :=
  Real.exp (-(n : ℝ)*(2*(frozen D).potential pt s.1+ρ*probeIndicator D s.1.re))

noncomputable def mixedDensity (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ) (n : ℕ) (s : Site) : ℝ :=
  if s.1.im=0 then atomDensity D pt ρ n s else continuumDensity D pt n s

theorem continuumDensity_measurable (D : ClassDRationalDesign) (pt : ℕ → ℝ) (n : ℕ) :
    Measurable (continuumDensity D pt n) := by
  unfold continuumDensity
  have hV : Continuous (fun s : Site => continuumField D pt s.1) :=
    (continuumField_continuous D pt).comp continuous_fst
  have hh : Measurable (fun s : Site => Real.exp (-(n : ℝ)*continuumField D pt s.1)) :=
    (measurable_const.mul hV.measurable).exp
  simpa only [continuumDensity,gasV_eq,continuumField] using hh

theorem atomDensity_measurable (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ) (n : ℕ) :
    Measurable (atomDensity D pt ρ n) := by
  have hp := (frozenPotential_continuous D pt).measurable.comp (measurable_fst : Measurable (Prod.fst : Site → ℂ))
  have hi : Measurable (fun s : Site => probeIndicator D s.1.re) :=
    (probeIndicator_measurable D).comp (Complex.measurable_re.comp measurable_fst)
  exact (measurable_const.mul ((measurable_const.mul hp).add (measurable_const.mul hi))).exp

theorem mixedDensity_measurable (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ) (n : ℕ) :
    Measurable (mixedDensity D pt ρ n) := by
  have hs : MeasurableSet {s : Site | s.1.im=0} :=
    (isClosed_eq (Complex.continuous_im.comp continuous_fst) continuous_const).measurableSet
  exact Measurable.ite hs (atomDensity_measurable D pt ρ n) (continuumDensity_measurable D pt n)

theorem atomDensity_eq (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ) (n : ℕ)
    (s : Site) (him : s.1.im=0) (hv : s.2.1<(helperCosets D++probeCosets D).length) :
    atomDensity D pt ρ n s=atomWeight D ρ n 0 s := by
  have he : s.1=(s.1.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hp : (ep D).probeInd 0 s=probeIndicator D s.1.re := by
    obtain ⟨z,k,j⟩ := s
    change (ep D).probeInd 0 (z,k,j)=probeIndicator D z.re
    rw [show z=(z.re : ℂ) from he]
    simpa only [Complex.ofReal_re] using probeIndicator_eq D z.re k j
  rw [atomWeight,fugMod_eq_one D 0 s hv,one_mul,gasA_eq D ρ pt 0 s hv him,hp]
  rfl

theorem configGasWeight_eq_mixedDensity (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ) {n : ℕ} (hn : 0<n)
    (r : ℕ) (q : ArcLabel D) (hq : arcActive D (pt 0) n r q) :
    configGasWeight D pt γ ρ n q=mixedDensity D pt ρ n (configSite D γ (pt 0) n q) := by
  have hnC : (n : ℂ)≠0 := by exact_mod_cast hn.ne'
  rcases q with v|q
  · have him : (configSite D γ (pt 0) n (Sum.inl v)).1.im≠0 := by
      rcases v with t|t
      · simpa only [configSite,scaledConfig,configHelper,Sum.elim_inl,mul_div_cancel_left₀ _ hnC] using
          ((allowed_path_data hΓ).2.2.1 t hq).ne'
      · simpa only [configSite,scaledConfig,configHelper,Sum.elim_inl,Sum.elim_inr,
          mul_div_cancel_left₀ _ hnC,Complex.star_def,Complex.conj_im,neg_ne_zero] using
          ((allowed_path_data hΓ).2.2.1 t hq).ne'
    rw [mixedDensity,if_neg him]
    rfl
  · rw [mixedDensity,if_pos (helper_site_real D γ (pt 0) n q),
      atomDensity_eq D pt ρ n _ (helper_site_real D γ (pt 0) n q) (helper_site_valid D γ (pt 0) n q)]
    rfl

end CatalanCore.Uniform.Decay.Machine.Lowner


