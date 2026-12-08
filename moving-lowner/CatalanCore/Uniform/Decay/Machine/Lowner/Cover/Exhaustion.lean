module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Sphere

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

def positiveUpper (W : ℂ → ℂ) : Set Upper :=
  {q | (W q.val).re = 0 ∧ 0 < (W q.val).im}

/-- An escaping positive-level cluster with a boundary trace has zero real trace and
nonnegative imaginary trace. -/
theorem sphere_cluster_trace {W : ℂ → ℂ} {z b : ℂ}
    (hc : MapClusterPt (z : OnePoint ℂ) (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed)
    (ht : Tendsto W (𝓝[upper] z) (𝓝 b)) : b.re = 0 ∧ 0 ≤ b.im := by
  let F : Filter Upper := cocompact Upper ⊓ 𝓟 (positiveUpper W)
  have hcz : ClusterPt z (Filter.map (Subtype.val : Upper → ℂ) F) := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.mapClusterPt_iff.mp
    exact hc
  let H : Filter ℂ := 𝓝 z ⊓ Filter.map (Subtype.val : Upper → ℂ) F
  haveI : NeBot H := hcz
  have hu : Filter.map (Subtype.val : Upper → ℂ) F ≤ 𝓟 upper := by
    apply le_principal_iff.mpr
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall fun q => q.property)
  have hH : H ≤ 𝓝[upper] z := le_inf inf_le_left (inf_le_right.trans hu)
  have hpF : ∀ᶠ q in F, q ∈ positiveUpper W := by
    exact (show ∀ᶠ q in 𝓟 (positiveUpper W), q ∈ positiveUpper W from Filter.eventually_mem_principal _).filter_mono inf_le_right
  have hp : ∀ᶠ w in Filter.map (Subtype.val : Upper → ℂ) F, (W w).re = 0 ∧ 0 ≤ (W w).im := by
    apply Filter.mem_map.mpr
    filter_upwards [hpF] with q hq
    exact ⟨hq.1, hq.2.le⟩
  have hclosed : IsClosed {v : ℂ | v.re = 0 ∧ 0 ≤ v.im} :=
    (isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  exact hclosed.mem_of_tendsto (ht.mono_left hH) (hp.filter_mono inf_le_right)

/-- Trace exclusion supplies the analytic part of the three-point sphere exhaustion. -/
theorem sphere_exhaustion_of_trace {W : ℂ → ℂ} {j : ℝ} {boundary : ℝ → ℂ}
    (ht : ∀ r : ℝ, r ≠ 0 → Tendsto W (𝓝[upper] (r : ℂ)) (𝓝 (boundary r)))
    (hzero : ∀ r : ℝ, r ≠ 0 → (boundary r).re = 0 → 0 ≤ (boundary r).im → r = j) :
    ∀ x : OnePoint ℂ, MapClusterPt x (cocompact Upper ⊓ 𝓟 (positiveUpper W)) sphereEmbed →
      x ∈ range (spherePoints j) := by
  intro x
  induction x using OnePoint.rec with
  | infty => intro hc; exact ⟨1, by simp [spherePoints]⟩
  | coe z =>
    intro hc
    have hi := finite_sphere_cluster_real hc
    have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
    by_cases h0 : z = 0
    · exact ⟨2, by simp [spherePoints, h0]⟩
    have hr : z.re ≠ 0 := by intro he; apply h0; rw [hz, he, Complex.ofReal_zero]
    have hlim : Tendsto W (𝓝[upper] z) (𝓝 (boundary z.re)) := by rw [hz]; exact ht z.re hr
    have hb := sphere_cluster_trace hc hlim
    have he := hzero z.re hr hb.1 hb.2
    exact ⟨0, by simp [spherePoints, ← he, ← hz]⟩

#print axioms sphere_cluster_trace
#print axioms sphere_exhaustion_of_trace

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

