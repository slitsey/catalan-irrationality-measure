module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.Prefix

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc

open Set Filter Topology

variable {W : ℂ → ℂ}

/-- One agreement point identifies the seed throughout the common interval. -/
theorem prefix_of_agrees_some
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    (s : Seed W) {T : ℝ} (hT : 0 < T) (g : ℝ → Locus W)
    (hc : ContinuousOn g (Ioo 0 T))
    (hl : ∀ t ∈ Ioo 0 T, W (g t).val = (t : ℂ) * Complex.I)
    {r : ℝ} (hr : r ∈ Ioo 0 (min s.radius T)) (he : g r = s.map r) :
    Nonempty (Prefix s T) := by
  refine ⟨⟨hT, g, hc, hl, ?_⟩⟩
  apply lifts_eqOn hW hreg isPreconnected_Ioo g s.map
    (hc.mono (Ioo_subset_Ioo le_rfl (min_le_right _ _)))
    (s.continuous.mono (Ioo_subset_Ioo le_rfl (min_le_left _ _)))
  · intro t ht
    change W (g t).val = W (s.map t).val
    rw [hl t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩,
      s.level t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩]
  · exact hr
  · exact he

/-- Glue a local inverse to a continued branch on overlapping open intervals. -/
theorem Prefix.extend
    (hW : ∀ z ∈ PositiveLocus W, AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0)
    {s : Seed W} {T a b r : ℝ} (p : Prefix s T)
    (ha : 0 < a) (haT : a < T) (hTb : T < b)
    (g : ℝ → Locus W) (hc : ContinuousOn g (Ioo a b))
    (hl : ∀ t ∈ Ioo a b, W (g t).val = (t : ℂ) * Complex.I)
    (hr : r ∈ Ioo a T) (he : p.map r = g r) :
    Nonempty (Prefix s b) := by
  classical
  have hpa : (Ioo a T).EqOn p.map g := by
    apply lifts_eqOn hW hreg isPreconnected_Ioo p.map g
      (p.continuous.mono (Ioo_subset_Ioo ha.le le_rfl))
      (hc.mono (Ioo_subset_Ioo le_rfl hTb.le))
    · intro t ht
      change W (p.map t).val = W (g t).val
      rw [p.level t ⟨ha.trans ht.1, ht.2⟩, hl t ⟨ht.1, ht.2.trans hTb⟩]
    · exact hr
    · exact he
  let f : ℝ → Locus W := fun t => if t < T then p.map t else g t
  have hfc : ContinuousOn f (Ioo 0 b) := by
    intro t ht
    by_cases h : t < T
    · have hf : f =ᶠ[𝓝 t] p.map :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds h) fun u hu => by simp [f, show u < T from hu]
      exact ((continuousAt_congr hf).mpr
        (p.continuous.continuousAt (isOpen_Ioo.mem_nhds ⟨ht.1, h⟩))).continuousWithinAt
    · have hat : a < t := haT.trans_le (le_of_not_gt h)
      have hf : f =ᶠ[𝓝 t] g :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hat) fun u hu => by
          by_cases huT : u < T
          · simpa [f, huT] using hpa ⟨hu, huT⟩
          · simp [f, huT]
      exact ((continuousAt_congr hf).mpr
        (hc.continuousAt (isOpen_Ioo.mem_nhds ⟨hat, ht.2⟩))).continuousWithinAt
  have hfl : ∀ t ∈ Ioo 0 b, W (f t).val = (t : ℂ) * Complex.I := by
    intro t ht
    by_cases h : t < T
    · simpa [f, h] using p.level t ⟨ht.1, h⟩
    · simpa [f, h] using hl t ⟨haT.trans_le (le_of_not_gt h), ht.2⟩
  let q : ℝ := min s.radius T / 2
  have hm : 0 < min s.radius T := lt_min s.radius_pos p.positive
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hqT : q < T := by dsimp [q]; linarith [min_le_right s.radius T]
  have hqs : q < s.radius := by dsimp [q]; linarith [min_le_left s.radius T]
  apply prefix_of_agrees_some hW hreg s (p.positive.trans hTb) f hfc hfl
    (r := q) ⟨hq0, lt_min hqs (hqT.trans hTb)⟩
  simpa [f, hqT] using p.agrees q ⟨hq0, lt_min hqs hqT⟩

#print axioms Prefix.extend

end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

