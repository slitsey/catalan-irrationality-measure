module

public import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Harmonic.Weyl
import all CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Harmonic.Weyl
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.HarmonicAux

open MeasureTheory Filter Topology Set InnerProductSpace TopologicalSpace
open scoped Laplacian ContDiff Distributions

theorem continuous_limit_of_ae {g v : ℂ → ℝ} {ℓ : ℝ} (hv : Continuous v)
    (heq : g =ᵐ[volume] v) (hg : Tendsto g (cocompact ℂ) (𝓝 ℓ)) :
    Tendsto v (cocompact ℂ) (𝓝 ℓ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK, hbound⟩ := mem_cocompact.mp
    (hg.eventually (Metric.ball_mem_nhds ℓ (half_pos hε)))
  let S : Set ℂ := K ∪ {x | dist (v x) ℓ ≤ ε / 2}
  have hS : IsClosed S := hK.isClosed.union (isClosed_le (hv.dist continuous_const) continuous_const)
  have hfull : S = univ := hS.ae_eq_univ_iff_eq.mp (ae_eq_univ.mpr (heq.mono fun x hx => by
    by_cases hmem : x ∈ K
    · exact Or.inl hmem
    · exact Or.inr (by change dist (v x) ℓ ≤ ε / 2; rw [← hx]; exact (hbound hmem).le)))
  filter_upwards [hK.compl_mem_cocompact] with x hx
  have hmem : x ∈ S := by rw [hfull]; trivial
  exact lt_of_le_of_lt (hmem.resolve_left hx) (half_lt_self hε)

theorem weak_harmonic_constant {g : ℂ → ℝ} {ℓ : ℝ} (hg : LocallyIntegrable g)
    (h : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ z, g z * Δ ψ z = 0)
    (hlim : Tendsto g (cocompact ℂ) (𝓝 ℓ)) {z : ℂ} (hz : ContinuousAt g z) : g z = ℓ := by
  have hw : TauCeti.WeaklyHarmonicOn volume (⊤ : Opens ℂ) g := by
    unfold TauCeti.WeaklyHarmonicOn
    refine ⟨hg.locallyIntegrableOn _, fun φ => ?_⟩
    simpa only [smul_eq_mul, mul_comm] using h φ φ.contDiff φ.hasCompactSupport
  obtain ⟨v, hv, heq⟩ := hw.exists_harmonicOnNhd_ae_eq
  have hv' : HarmonicOnNhd v univ := by simpa using hv
  have hvc : Continuous v := continuousOn_univ.mp hv'.continuousOn
  have heq' : g =ᵐ[volume] v := by simpa using heq
  have hvl := continuous_limit_of_ae hvc heq' hlim
  obtain ⟨K, hK, hbound⟩ := mem_cocompact.mp
    (hvl.eventually (Metric.closedBall_mem_nhds ℓ zero_lt_one))
  have hb : Bornology.IsBounded (range v) := by
    apply ((hK.image hvc).isBounded.union (Metric.isBounded_closedBall (x := ℓ) (r := 1))).subset
    rintro y ⟨x, rfl⟩
    by_cases hx : x ∈ K
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (hbound hx)
  have hc := bounded_harmonic_on_complex_plane_is_constant v hv' hb
  have hconst : Tendsto v (cocompact ℂ) (𝓝 (v 0)) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun x => (hc x 0).symm
  have hv0 : v 0 = ℓ := tendsto_nhds_unique hconst hvl
  have hgeq : ∀ᵐ x ∂volume, g x = ℓ := heq'.mono fun x hx => hx.trans ((hc x 0).trans hv0)
  exact tendsto_nhds_unique_of_frequently_eq hz tendsto_const_nhds
    (mem_closure_iff_frequently.mp ((Measure.dense_of_ae hgeq) z))

end CatalanCore.Uniform.Decay.Machine.HarmonicAux
