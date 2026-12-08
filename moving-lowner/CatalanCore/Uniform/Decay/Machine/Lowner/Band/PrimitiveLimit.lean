module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Boundary
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Metric Topology CoverAux
open scoped NNReal

theorem lipschitz_upper_limit {W : ℂ → ℂ} {j r : ℝ} (hr : 0 < r) {K : ℝ≥0}
    (hW : LipschitzOnWith K W (ball (j : ℂ) r ∩ upper)) :
    ∃ v : ℂ, Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v) := by
  haveI : NeBot (𝓝[upper] (j : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (real_mem_closure_upper j)
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε hε
  let δ : ℝ := min r (ε/(2*((K : ℝ)+1)))
  have hK : 0 < (K : ℝ)+1 := by positivity
  have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
  have hδr : δ ≤ r := min_le_left _ _
  have hδε : δ ≤ ε/(2*((K : ℝ)+1)) := min_le_right _ _
  have hmem : ball (j : ℂ) δ ∩ upper ∈ 𝓝[upper] (j : ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin
  refine ⟨W '' (ball (j : ℂ) δ ∩ upper),Filter.image_mem_map hmem,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hxr : x ∈ ball (j : ℂ) r ∩ upper := ⟨lt_of_lt_of_le hx.1 hδr,hx.2⟩
  have hyr : y ∈ ball (j : ℂ) r ∩ upper := ⟨lt_of_lt_of_le hy.1 hδr,hy.2⟩
  have hxy : dist x y < 2*δ := by
    have ht := dist_triangle x (j : ℂ) y
    have hx' : dist x (j : ℂ) < δ := hx.1
    have hy' : dist (j : ℂ) y < δ := by simpa only [dist_comm] using (mem_ball.mp hy.1)
    linarith
  calc
    dist (W x) (W y) ≤ (K : ℝ)*dist x y := hW.dist_le_mul x hxr y hyr
    _ ≤ ((K : ℝ)+1)*dist x y := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < ((K : ℝ)+1)*(2*δ) := mul_lt_mul_of_pos_left hxy hK
    _ ≤ ε := by
      have hh := (le_div_iff₀ (show 0 < 2*((K : ℝ)+1) by positivity)).mp hδε
      nlinarith

/-- A bounded holomorphic differential has a finite primitive value at a real boundary point. -/
theorem primitive_limit_of_bounded_deriv {W : ℂ → ℂ} (j : ℝ)
    (hW : DifferentiableOn ℂ W upper) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᶠ w in 𝓝[upper] (j : ℂ), ‖deriv W w‖ ≤ M) :
    ∃ v : ℂ, Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v) := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hb)
  let K : ℝ≥0 := ⟨M,hM⟩
  apply lipschitz_upper_limit hr (K := K)
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (s := ball (j : ℂ) r ∩ upper)
    (fun w hw => hW.differentiableAt (upper_open.mem_nhds hw.2))
    (fun w hw => ?_) ((convex_ball _ _).inter upper_convex)
  exact_mod_cast (hball (mem_ball.mp hw.1) hw.2)

theorem primitive_limit_of_continuous_differential {W F : ℂ → ℂ} (j : ℝ)
    (hW : DifferentiableOn ℂ W upper) (hF : ContinuousAt F (j : ℂ))
    (he : deriv W =ᶠ[𝓝[upper] (j : ℂ)] F) :
    ∃ v : ℂ, Tendsto W (𝓝[upper] (j : ℂ)) (𝓝 v) := by
  have hb : ∀ᶠ w in 𝓝 (j : ℂ), ‖F w‖ < ‖F j‖+1 :=
    hF.norm.eventually (Iio_mem_nhds (by linarith))
  apply primitive_limit_of_bounded_deriv j hW (M := ‖F j‖+1) (by positivity)
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,he] with w hw hew
  rw [hew]
  exact hw.le

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
