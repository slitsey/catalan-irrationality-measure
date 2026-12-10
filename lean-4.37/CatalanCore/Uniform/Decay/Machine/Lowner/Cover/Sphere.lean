module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Geometry
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Filter
open scoped Topology

abbrev Upper := {z : ℂ // 0 < z.im}

/-- The ordinary Riemann-sphere compactification of the concrete upper cover. -/
def sphereEmbed (q : Upper) : OnePoint ℂ := (q.val : OnePoint ℂ)

theorem sphereEmbed_openEmbedding : Topology.IsOpenEmbedding sphereEmbed :=
  OnePoint.isOpenEmbedding_coe.comp upper_open.isOpenEmbedding_subtypeVal

theorem sphereEmbed_continuous : Continuous sphereEmbed := sphereEmbed_openEmbedding.continuous

/-- The three selected ends: the marked positive finite lift, infinity, and zero. -/
def spherePoints (j : ℝ) : Fin 3 → OnePoint ℂ := ![((j : ℂ) : OnePoint ℂ), OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)]

theorem spherePoints_injective {j : ℝ} (hj : j ≠ 0) : Function.Injective (spherePoints j) := by
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  intro a b he
  fin_cases a <;> fin_cases b <;> simp_all [spherePoints]
  apply hj
  exact_mod_cast he.symm

/-- Escaping the upper half-plane can cluster at finite sphere points only on the real axis.
This is the geometric part of the exhaustion statement; the trace excludes unwanted real points. -/
theorem finite_sphere_cluster_real {S : Set Upper} {z : ℂ}
    (hc : MapClusterPt (z : OnePoint ℂ) (cocompact Upper ⊓ 𝓟 S) sphereEmbed) : z.im = 0 := by
  let F : Filter Upper := cocompact Upper ⊓ 𝓟 S
  have hcz : ClusterPt z (Filter.map (Subtype.val : Upper → ℂ) F) := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.mapClusterPt_iff.mp
    exact hc
  have hs : {w : ℂ | 0 ≤ w.im} ∈ Filter.map (Subtype.val : Upper → ℂ) F := by
    apply Filter.mem_map.mpr
    exact Filter.Eventually.of_forall fun q => q.property.le
  have hz : 0 ≤ z.im := by
    have hh := hcz.mem_closure_of_mem _ hs
    rwa [(isClosed_le continuous_const Complex.continuous_im).closure_eq] at hh
  by_contra he
  have hp : 0 < z.im := lt_of_le_of_ne hz (Ne.symm he)
  have hi : Topology.IsInducing (Subtype.val : Upper → ℂ) := Topology.IsEmbedding.subtypeVal.isInducing
  have hcz' : MapClusterPt ((⟨z, hp⟩ : Upper).val) F (Subtype.val : Upper → ℂ) :=
    mapClusterPt_def.mpr hcz
  have hq : ClusterPt (⟨z, hp⟩ : Upper) F := hi.mapClusterPt_iff.mp hcz'
  letI : LocallyCompactSpace Upper := sphereEmbed_openEmbedding.locallyCompactSpace
  exact (clusterPt_iff_not_disjoint.mp hq)
    ((disjoint_nhds_cocompact (⟨z, hp⟩ : Upper)).mono_right inf_le_left)

#print axioms sphereEmbed_openEmbedding
#print axioms spherePoints_injective
#print axioms finite_sphere_cluster_real

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux





