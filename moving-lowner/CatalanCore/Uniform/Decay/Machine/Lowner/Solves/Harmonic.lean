module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Vertical
public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Harmonic.Weyl
import all CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Harmonic.Weyl
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux

open Set Filter Topology TopologicalSpace MeasureTheory InnerProductSpace
open CatalanCore.Decay.ComplexEnergy
open scoped Laplacian ContDiff

/-- Ball-majorized potentials are harmonic on every open charge-free set. -/
theorem potential_harmonic_on_null (μ : Measure ℂ) [IsFiniteMeasure μ] {b A α : ℝ}
    (hb : BallMajA μ b A α) {U : Set ℂ} (ho : IsOpen U) (hnull : μ U = 0) :
    HarmonicOnNhd (potC μ) U := by
  let Ω : Opens ℂ := ⟨U, ho⟩
  have hc : Continuous (potC μ) := BallMajA.continuous_potC hb
  have hw : TauCeti.WeaklyHarmonicOn volume Ω (potC μ) := by
    refine ⟨hc.locallyIntegrable.locallyIntegrableOn U, ?_⟩
    intro φ
    have he : (φ : ℂ → ℝ) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
      exact φ.zero_on_compl hz
    have hi := integral_potC_mul_laplacian hb.b_pos hb.A_nonneg hb.α_pos hb φ φ.contDiff φ.hasCompactSupport
    rw [integral_congr_ae he, integral_zero, mul_zero] at hi
    simpa only [smul_eq_mul, mul_comm] using hi
  obtain ⟨v, hv, hae⟩ := hw.exists_harmonicOnNhd_ae_eq
  have hv' : HarmonicOnNhd v U := hv
  have he : EqOn (potC μ) v U := Measure.eqOn_open_of_ae_eq hae ho hc.continuousOn hv'.continuousOn
  intro z hz
  exact (harmonicAt_congr_nhds (Filter.eventually_of_mem (ho.mem_nhds hz) fun w hw => he hw)).mpr (hv' z hz)

theorem neutral_harmonic_on_null (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {b A a B : ℝ} (hμ : BallMajA μ b A 1) (hν : BallMajA ν a B 1)
    (L : ℝ) {U : Set ℂ} (ho : IsOpen U) (hU : U ⊆ {z : ℂ | 0 < z.im})
    (hμU : μ U = 0) (hνU : ν U = 0) : HarmonicOnNhd (neutralGap μ ν L) U := by
  have hp := potential_harmonic_on_null μ hμ ho hμU
  have hn := potential_harmonic_on_null ν hν ho hνU
  intro z hz
  have hi : HarmonicAt (fun w : ℂ => w.im) z := analyticAt_id.harmonicAt_im
  have hlin := (((hi.const_smul (c := 2*Real.pi)).add ((hn z hz).const_smul (c := (2 : ℝ)))).sub
    ((hp z hz).const_smul (c := (2 : ℝ)))).sub (harmonicAt_const (c := 2*L))
  have he : neutralGap μ ν L =ᶠ[𝓝 z] (fun w => 2*Real.pi*w.im+2*potC ν w-2*potC μ w-2*L) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    dsimp [neutralGap]
    rw [abs_of_pos (hU hw)]
  apply (harmonicAt_congr_nhds he).mpr
  convert hlin using 1

/-- If the upper support of the particle charge lies on a zero-level free arc,
it puts no charge in the positive upper region. -/
theorem positive_region_null (μ : Measure ℂ) {G : ℂ → ℝ} {K : Set ℂ}
    (hs : ∀ z ∈ μ.support, 0 < z.im → z ∈ K) (hz : ∀ z ∈ K, G z = 0) :
    μ (PositiveUpper G) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [μ.support_mem_ae] with z hsupport
  intro hpos
  have he := hz z (hs z hsupport hpos.1)
  exact (ne_of_gt hpos.2) he

end CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux
