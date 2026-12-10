module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Crossing
public import CatalanCore.Uniform.Decay.Machine.Lowner.Contour
public import CatalanCore.Uniform.Decay.Machine.Lowner.Frame

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set Filter Topology Metric MeasureTheory
open CatalanCore.Uniform.Decay.Class

/-- A free arc with no length assumption. Its punctured part is connected and
strictly above the axis, and its closure meets the positive escape region. -/
structure FreeArcHypotheses (G : ℂ → ℝ) (J : ℝ) (K : Set ℂ) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  upper : ∀ z ∈ K, 0 ≤ z.im
  level : ∀ z ∈ K, 0 ≤ G z
  base : (J : ℂ) ∈ K
  punctured_connected : IsPreconnected (K \ {(J : ℂ)})
  punctured_upper : ∀ z ∈ K \ {(J : ℂ)}, 0 < z.im
  base_closure : (J : ℂ) ∈ closure (K \ {(J : ℂ)})
  touch : ∃ z ∈ K, z ∈ closure (PositiveUpper G)

namespace PathAux

open EscapeAux

theorem FreeArcHypotheses.closure_punctured {G : ℂ → ℝ} {J : ℝ} {K : Set ℂ}
    (h : FreeArcHypotheses G J K) : closure (K \ {(J : ℂ)}) = K := by
  apply subset_antisymm (closure_minimal sdiff_subset h.compact.isClosed)
  intro z hz
  by_cases he : z = (J : ℂ)
  · simpa only [he] using h.base_closure
  · exact subset_closure ⟨hz, he⟩

theorem closed_ball_level {G : ℂ → ℝ} (hc : ContinuousOn G {z | 0 ≤ z.im})
    {δ : ℝ} (hδ : 0 < δ) {j : ℂ} (hj : 0 ≤ j.im) (hG : 0 ≤ G j) :
    ∃ r > 0, ∀ z : ℂ, dist z j < r → 0 ≤ z.im → -δ < G z := by
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hc j hj) δ hδ
  refine ⟨r, hr, fun z hz hi => ?_⟩
  have h := hball hi hz
  rw [Real.dist_eq] at h
  have := (abs_lt.mp h).1
  linarith

/-- Choose a generic nearby negative crossing and a short vertical start. -/
theorem choose_start (D : ClassDRationalDesign) {G : ℂ → ℝ}
    (hc : ContinuousOn G {z | 0 ≤ z.im}) {J δ : ℝ} (hJ : J < 0) (hδ : 0 < δ)
    (hGJ : 0 ≤ G (J : ℂ)) {V : Set ℝ} (hV : V ∈ 𝓝 J) :
    ∃ (x a r : ℝ), x ∈ V ∧ x < 0 ∧ FarCrossing D x ∧ 0 < a ∧ 0 < r ∧
      (∀ z : ℂ, dist z (J : ℂ) < r → 0 < z.im → z ∈ upperLevel G δ) ∧
      dist ((x : ℂ) + (a : ℂ) * Complex.I) (J : ℂ) < r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, -δ < G ((x : ℂ) + ((a*t : ℝ) : ℂ)*Complex.I)) := by
  obtain ⟨r, hr, hball⟩ := closed_ball_level hc hδ (j := (J : ℂ)) (by simp) hGJ
  obtain ⟨v, hv, hvV⟩ := Metric.mem_nhds_iff.mp hV
  let ε := min v (min (r / 4) (-J / 2))
  have hε : 0 < ε := lt_min hv (lt_min (by linarith) (by linarith))
  obtain ⟨x, hxgood, hxε⟩ := (Measure.dense_of_ae (ae_goodCrossing D)).exists_mem_open isOpen_ball ⟨J, mem_ball_self hε⟩
  have hxv : dist x J < v := lt_of_lt_of_le hxε (min_le_left _ _)
  have hxr : |x-J| < r/4 := by
    have := lt_of_lt_of_le hxε ((min_le_right v _).trans (min_le_left _ _))
    simpa only [Real.dist_eq] using this
  have hxJ : |x-J| < -J/2 := by
    have := lt_of_lt_of_le hxε ((min_le_right v _).trans (min_le_right _ _))
    simpa only [Real.dist_eq] using this
  let a := r / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hnear (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist ((x : ℂ) + ((a*t : ℝ) : ℂ)*Complex.I) (J : ℂ) < r := by
    rw [dist_eq_norm]
    have hb := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + ((a*t : ℝ) : ℂ)*Complex.I - (J : ℂ))
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, mul_one, zero_add] at hb
    rw [abs_of_nonneg (mul_nonneg ha.le ht.1)] at hb
    dsimp [a] at *
    nlinarith [ht.2]
  refine ⟨x, a, r, hvV hxv, ?_, ?_, ha, hr, fun z hz hi => ⟨hi, hball z hz hi.le⟩, ?_, ?_⟩
  · have := (abs_lt.mp hxJ).2
    linarith
  · change GoodCrossing D x at hxgood
    exact hxgood
  · simpa using hnear 1 ⟨by norm_num, le_rfl⟩
  · intro t ht
    apply hball _ (hnear t ht)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact mul_nonneg ha.le ht.1

end PathAux
end CatalanCore.Uniform.Decay.Machine.Lowner
