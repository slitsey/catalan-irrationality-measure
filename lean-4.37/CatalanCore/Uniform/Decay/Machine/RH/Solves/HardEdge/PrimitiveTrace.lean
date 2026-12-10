module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PrimitiveReal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Reflection

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

open Complex Filter Topology Set Metric
open SimpleEnd (segmentPoint)

theorem primitive_real_trace_side {b : ℂ → ℂ} {e : ℝ} {S : Set ℝ}
    (hb0 : b e ≠ 0)
    (hS : ∀ x ∈ S, ∀ t ∈ Ioc (0 : ℝ) 1, e + t ^ 2 * (x - e) ∈ S)
    (htrace : ∀ᶠ x : ℝ in 𝓝[S] e, star (b x / b e) = b x / b e) :
    ∀ᶠ x : ℝ in 𝓝[S] e,
      star (primitiveCoefficient b e x / primitiveCoefficient b e e) =
        primitiveCoefficient b e x / primitiveCoefficient b e e := by
  have ht : ∀ᶠ x : ℝ in 𝓝 e, x ∈ S → star (b x / b e) = b x / b e :=
    eventually_nhdsWithin_iff.mp htrace
  obtain ⟨δ, hδ, hδtrace⟩ := Metric.eventually_nhds_iff.mp ht
  have hball : ∀ᶠ x : ℝ in 𝓝[S] e, x ∈ ball e δ :=
    nhdsWithin_le_nhds (ball_mem_nhds e hδ)
  filter_upwards [hball, self_mem_nhdsWithin] with x hx hxS
  change dist x e < δ at hx
  apply primitiveCoefficient_normalized_real hb0
  intro t ht
  by_cases ht0 : t = 0
  · simp [segmentPoint, ht0, hb0]
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let y : ℝ := e + t ^ 2 * (x - e)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hyδ : dist y e < δ := by
      have he : y - e = t ^ 2 * (x - e) := by dsimp [y]; ring
      calc dist y e = t ^ 2 * dist x e := by
             rw [Real.dist_eq, he, abs_mul, abs_of_nonneg (sq_nonneg t), Real.dist_eq]
           _ ≤ dist x e := mul_le_of_le_one_left dist_nonneg ht2
           _ < δ := hx
    have hyS : y ∈ S := hS x hxS t ⟨htp, ht.2⟩
    have hyt := hδtrace hyδ hyS
    have hyc : (y : ℂ) = segmentPoint (e : ℂ) (x : ℂ) t := by
      dsimp [y, segmentPoint]
      push_cast
      rfl
    rw [← hyc]
    exact hyt

theorem primitive_normalized_reflection {b : ℂ → ℂ} {e : ℝ} {S : Set ℝ}
    [NeBot (𝓝[S] e)] (hb : AnalyticAt ℂ b (e : ℂ)) (hb0 : b e ≠ 0)
    (hS0 : ∀ x ∈ S, x ≠ e)
    (hS : ∀ x ∈ S, ∀ t ∈ Ioc (0 : ℝ) 1, e + t ^ 2 * (x - e) ∈ S)
    (htrace : ∀ᶠ x : ℝ in 𝓝[S] e, star (b x / b e) = b x / b e) :
    ∀ᶠ z in 𝓝 (e : ℂ),
      primitiveCoefficient b e (star z) / primitiveCoefficient b e e =
        star (primitiveCoefficient b e z / primitiveCoefficient b e e) := by
  apply SimpleEnd.real_trace_reflection ((primitiveCoefficient_analyticAt hb).div_const) hS0
  exact primitive_real_trace_side hb0 hS htrace

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

