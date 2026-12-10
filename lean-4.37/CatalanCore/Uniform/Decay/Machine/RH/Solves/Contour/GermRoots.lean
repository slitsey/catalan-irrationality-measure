module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PrimitiveDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RootReflection
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def PrimitiveDisc.lowerRoot {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) : ℂ → ℂ := reflectedScalar X.root

theorem PrimitiveDisc.lowerRoot_analyticAt {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) {z : ℂ} (hz : z ∈ X.domain) : AnalyticAt ℂ X.lowerRoot z :=
  analyticAt_reflectedScalar (X.root_analytic (star z) ((X.symmetric z).mp hz))

theorem PrimitiveDisc.lowerRoot_ne {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) {z : ℂ} (hz : z ∈ X.domain) : X.lowerRoot z ≠ 0 := by
  unfold PrimitiveDisc.lowerRoot reflectedScalar
  exact star_ne_zero.mpr (X.root_ne (star z) ((X.symmetric z).mp hz))

theorem PrimitiveDisc.lowerRoot_match {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) {z : ℂ} (hz : z ∈ X.domain) (hi : z.im < 0) :
    X.lowerRoot z = Beta.sq z := by
  have hs : 0 ≤ (star z).im := by simpa using neg_nonneg.mpr hi.le
  unfold PrimitiveDisc.lowerRoot reflectedScalar
  rw [X.root_match (star z) ((X.symmetric z).mp hz) hs,sq_star_nonreal hi.ne,star_star]

theorem PrimitiveDisc.lowerRoot_real {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) {y : ℝ} (hy : (y : ℂ) ∈ X.domain) :
    X.lowerRoot y = star (Beta.sq y) := by
  unfold PrimitiveDisc.lowerRoot reflectedScalar
  simp only [show star (y : ℂ) = (y : ℂ) by simp]
  rw [X.root_match y hy (by simp)]

theorem PrimitiveDisc.root_sum_neighborhood {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) :
    ∃ r > (0 : ℝ), ball (x : ℂ) r ⊆ X.domain ∧
      ∀ z ∈ ball (x : ℂ) r, z+X.root z ≠ 0 ∧ z+X.lowerRoot z ≠ 0 := by
  have hq : (x : ℂ)+X.root x ≠ 0 := by rw [X.root_value]; exact Beta.z₂_ne_zero x
  have hq' : (x : ℂ)+X.lowerRoot x ≠ 0 := by
    rw [X.lowerRoot_real X.centre_mem]
    have he : (x : ℂ)+star (Beta.sq x) = star (Beta.z₂ x) := by simp [Beta.z₂]
    rw [he]
    exact star_ne_zero.mpr (Beta.z₂_ne_zero x)
  have hc : ContinuousAt (fun z : ℂ => z+X.root z) x :=
    continuousAt_id.add (X.root_analytic x X.centre_mem).continuousAt
  have hc' : ContinuousAt (fun z : ℂ => z+X.lowerRoot z) x :=
    continuousAt_id.add (X.lowerRoot_analyticAt X.centre_mem).continuousAt
  have hn : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ X.domain ∧ z+X.root z ≠ 0 ∧ z+X.lowerRoot z ≠ 0 := by
    filter_upwards [X.open_set.mem_nhds X.centre_mem,hc.eventually_ne hq,hc'.eventually_ne hq'] with z hz hq hq'
    exact ⟨hz,hq,hq'⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨r,hr,fun z hz => (hs hz).1,fun z hz => (hs hz).2⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

