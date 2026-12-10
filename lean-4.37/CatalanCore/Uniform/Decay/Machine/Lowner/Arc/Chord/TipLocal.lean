module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Chord.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology

 theorem quadratic_chord_of_jet {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hzero : deriv f 0=0) {b : ℂ} (hb : b≠0) (hsecond : HasDerivAt (deriv f) b 0) :
    ∃ r C : ℝ, 0<r ∧ 0≤C ∧
      ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r,
        |s^2-t^2|≤C*‖f (s:ℂ)-f (t:ℂ)‖ := by
  let a := b/2
  have ha : a≠0 := div_ne_zero hb (by norm_num)
  have hreal : HasDerivAt (fun x : ℝ => (deriv f (x:ℂ)/a).re) 2 0 := by
    have hh : HasDerivAt (deriv f) b ((0:ℝ):ℂ) := by simpa using hsecond
    have hh' := (hh.div_const a).real_of_complex
    have hba : b/a=2 := by dsimp [a]; field_simp
    simpa [hba] using hh'
  have hs := hreal.tendsto_slope_zero_right
  simp only [zero_add,Complex.ofReal_zero,hzero,zero_div,Complex.zero_re,sub_zero,smul_eq_mul] at hs
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 1<x⁻¹*(deriv f (x:ℂ)/a).re :=
    hs.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)<2))
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hhol : ∀ᶠ x : ℝ in 𝓝 0, AnalyticAt ℂ f (x:ℂ) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).eventually hf.eventually_analyticAt
  obtain ⟨ε,hε,hεsub⟩ := Metric.eventually_nhds_iff.mp hhol
  let r := min δ ε/2
  have hr : 0<r := half_pos (lt_min hδ hε)
  have hrδ : r<δ := by dsimp [r]; linarith [min_le_left δ ε,lt_min hδ hε]
  have hrε : r<ε := by dsimp [r]; linarith [min_le_right δ ε,lt_min hδ hε]
  have hlocal (x : ℝ) (hx : x ∈ Icc (0:ℝ) r) : AnalyticAt ℂ f (x:ℂ) := by
    apply hεsub
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hx.1] using lt_of_le_of_lt hx.2 hrε
  refine ⟨r,2*‖a‖⁻¹,hr,by positivity,quadratic_chord_bound hr a ?_ ?_ ?_⟩
  · intro x hx
    exact (ContinuousAt.comp (g := f) (f := fun y : ℝ => (y:ℂ))
      (hlocal x hx).continuousAt Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · intro x hx
    exact (hlocal x (Ioo_subset_Icc_self hx)).differentiableAt
  · intro x hx
    have hdist : x ∈ Metric.ball (0:ℝ) δ := by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx.1] using hx.2.trans hrδ
    have hh := hδsub ⟨hdist,hx.1⟩
    have hh' : 1<(deriv f (x:ℂ)/a).re/x := by simpa [div_eq_mul_inv,mul_comm] using hh
    have h := (lt_div_iff₀ hx.1).mp hh'
    linarith

#print axioms quadratic_chord_of_jet
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc



