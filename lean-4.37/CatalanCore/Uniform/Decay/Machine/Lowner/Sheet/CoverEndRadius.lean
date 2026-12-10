module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverEndRadial
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology Metric
open scoped ComplexConjugate
 theorem complex_normSq_derivative {f : ℂ → ℂ} {x : ℝ} {a : ℂ}
    (hf : HasDerivAt f a (x:ℂ)) :
    HasDerivAt (fun s : ℝ => Complex.normSq (f (s:ℂ))) (2*((conj (f (x:ℂ)))*a).re) x := by
  have hr := hf.real_of_complex
  have hi : HasDerivAt (fun s : ℝ => (f (s:ℂ)).im) a.im x := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf.comp_ofReal
  convert (hr.fun_mul hr).fun_add (hi.fun_mul hi) using 1
  · funext s
    simp only [Complex.normSq_apply,pow_two]
  · simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
 theorem radial_normSq_strictAnti (L : AnalyticLeg) {J a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hq : ∀ s ∈ Ioo a 1, ((L.γ (s:ℂ)-(J:ℂ))/deriv L.γ (s:ℂ)).re<0) :
    StrictAntiOn (fun s : ℝ => Complex.normSq (L.γ (s:ℂ)-(J:ℂ))) (Icc a 1) := by
  have hsub : Icc a (1:ℝ) ⊆ Icc 0 1 := fun s hs => ⟨ha.1.le.trans hs.1,hs.2⟩
  have hC : ContinuousOn (fun s : ℝ => L.γ (s:ℂ)-(J:ℂ)) (Icc a 1) :=
    (L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn
      (fun s hs => L.Icc_subset s (hsub hs))).sub continuousOn_const
  apply strictAntiOn_of_deriv_neg (f := fun s : ℝ => Complex.normSq (L.γ (s:ℂ)-(J:ℂ))) (convex_Icc _ _)
    (by simpa only [Function.comp_def] using Complex.continuous_normSq.comp_continuousOn hC)
  intro s hs
  rw [interior_Icc] at hs
  have hs0 : s ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans hs.1,hs.2⟩
  have hd := complex_normSq_derivative ((L.hasStrictDerivAt (Ioo_subset_Icc_self hs0)).hasDerivAt.sub_const (J:ℂ))
  rw [hd.deriv]
  have hn := L.deriv_ne_zero s hs0
  have hh := hq s hs
  rw [Complex.div_re,←add_div] at hh
  have hp := (div_lt_iff₀ (Complex.normSq_pos.mpr hn)).mp hh
  simp only [zero_mul] at hp
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith
 theorem square_end_radius (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1=(J:ℂ))
    {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0=0) (hud : deriv u 0≠0)
    (he : (fun ζ => L.γ (1-ζ)) =ᶠ[𝓝 (0:ℂ)] (fun ζ => (J:ℂ)+(u ζ)^2)) :
    ∃ a ∈ Ioo (0:ℝ) 1,
      StrictAntiOn (fun s : ℝ => Complex.normSq (L.γ (s:ℂ)-(J:ℂ))) (Icc a 1) ∧
      ∀ s ∈ Ioo a 1, ((L.γ (s:ℂ)-(J:ℂ))/deriv L.γ (s:ℂ)).re<0 := by
  obtain ⟨r,hr,hgood⟩ := Metric.mem_nhdsWithin_iff.mp (square_end_radial_quotient L hJ hu hu0 hud he)
  let ε := min (r/2) (1/2:ℝ)
  have hε : 0<ε := lt_min (half_pos hr) (by norm_num)
  have hεr : ε<r := (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε≤1/2 := min_le_right _ _
  have ha : 1-ε ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith
  have hq : ∀ s ∈ Ioo (1-ε) 1, ((L.γ (s:ℂ)-(J:ℂ))/deriv L.γ (s:ℂ)).re<0 := by
    intro s hs
    apply hgood
    constructor
    · rw [mem_ball,Real.dist_eq,abs_of_neg (by linarith [hs.2] : s-1<0)]
      linarith [hs.1]
    · exact hs.2
  exact ⟨1-ε,ha,radial_normSq_strictAnti L ha hq,hq⟩
#print axioms square_end_radius
end CatalanCore.Uniform.Decay.Machine.LownerSheet


