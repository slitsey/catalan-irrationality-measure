module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Extrema

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Set Filter Topology

structure CriticalCatalogue (f : ℝ → ℝ) where
  points : Finset ℝ
  bands : List (ℝ × ℝ)
  stationary : ∀ x, deriv f x = 0 → x ∈ points ∨ ∃ iv ∈ bands, x ∈ Icc iv.1 iv.2
  band_constant : ∀ iv ∈ bands, ∀ x ∈ Icc iv.1 iv.2, f x = f iv.1

noncomputable def CriticalCatalogue.on {f : ℝ → ℝ} (h : CriticalCatalogue f) (a b : ℝ) :
    CriticalList f a b := by
  classical
  exact {
    points := h.points.filter (fun x => a < x ∧ x < b)
    bands := h.bands.filter (fun iv => ∃ x, x ∈ Ioo a b ∧ x ∈ Icc iv.1 iv.2)
    stationary := by
      intro x hx hd
      rcases h.stationary x hd with hp | ⟨iv,hiv,hxi⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp,hx⟩)
      · exact Or.inr ⟨iv,List.mem_filter.mpr ⟨hiv,by
          simpa only [decide_eq_true_eq] using (show ∃ y, y ∈ Ioo a b ∧ y ∈ Icc iv.1 iv.2 from ⟨x,hx,hxi⟩)⟩,hxi⟩
    band_constant := by
      intro iv hiv x hx
      exact h.band_constant iv (List.mem_filter.mp hiv).1 x hx }

/-- N2 on the whole left ray, allowing the normalized old endpoint itself to have level zero. -/
theorem CriticalCatalogue.negative_left {f : ℝ → ℝ} (h : CriticalCatalogue f) {l L : ℝ}
    (hf : Continuous f) (hL : 0 < L) (hlim : Tendsto f atBot (𝓝 (-L))) (hl : f l = 0)
    (hp : ∀ x ∈ h.points, x < l → f x < 0)
    (hbands : ∀ iv ∈ h.bands, iv.1 < l → f iv.1 < 0) :
    ∀ x < l, f x < 0 := by
  classical
  intro x hxl
  have hlt : ∀ᶠ a in atBot, f a < 0 := hlim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨a,ha,hax⟩ := (hlt.and (eventually_lt_atBot x)).exists
  apply (h.on a l).lt_interior_of_values (by linarith) hf.continuousOn ha.le hl.le
    (fun y hy => ?_) (fun iv hiv => ?_) x ⟨hax,hxl⟩
  · exact hp y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.2
  · obtain ⟨hiv,hinter⟩ := List.mem_filter.mp hiv
    obtain ⟨y,hy,hyi⟩ := of_decide_eq_true hinter
    exact hbands iv hiv (hyi.1.trans_lt hy.2)

theorem CriticalCatalogue.positive_right {f : ℝ → ℝ} (h : CriticalCatalogue f) {r L : ℝ}
    (hf : Continuous f) (hL : 0 < L) (hlim : Tendsto f atTop (𝓝 L)) (hr : f r = 0)
    (hp : ∀ x ∈ h.points, r < x → 0 < f x)
    (hbands : ∀ iv ∈ h.bands, r < iv.2 → 0 < f iv.1) :
    ∀ x, r < x → 0 < f x := by
  classical
  intro x hrx
  have hgt : ∀ᶠ b in atTop, 0 < f b := hlim.eventually (Ioi_mem_nhds hL)
  obtain ⟨b,hb,hxb⟩ := (hgt.and (eventually_gt_atTop x)).exists
  apply (h.on r b).gt_interior_of_values (by linarith) hf.continuousOn hr.ge hb.le
    (fun y hy => ?_) (fun iv hiv => ?_) x ⟨hrx,hxb⟩
  · exact hp y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.1
  · obtain ⟨hiv,hinter⟩ := List.mem_filter.mp hiv
    obtain ⟨y,hy,hyi⟩ := of_decide_eq_true hinter
    exact hbands iv hiv (hy.1.trans_le hyi.2)

/-- N3: finite critical and band values plus the two nonnegative limiting values
prove nonnegativity globally; no interval density assumption is used. -/
theorem CriticalCatalogue.nonnegative {f : ℝ → ℝ} (h : CriticalCatalogue f) {L R : ℝ}
    (hf : Continuous f) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hl : Tendsto f atBot (𝓝 L)) (hr : Tendsto f atTop (𝓝 R))
    (hp : ∀ x ∈ h.points, 0 ≤ f x) (hbands : ∀ iv ∈ h.bands, 0 ≤ f iv.1) :
    ∀ x, 0 ≤ f x := by
  classical
  intro x
  by_contra hn
  have hx : f x < 0 := lt_of_not_ge hn
  have hll : f x/2 < L := by linarith
  have hrr : f x/2 < R := by linarith
  obtain ⟨a,ha,hax⟩ := ((hl.eventually (Ioi_mem_nhds hll)).and (eventually_lt_atBot x)).exists
  obtain ⟨b,hb,hxb⟩ := ((hr.eventually (Ioi_mem_nhds hrr)).and (eventually_gt_atTop x)).exists
  have hbound := (h.on a b).ge_of_values (by linarith) hf.continuousOn ha.le hb.le
    (fun y hy => (show f x/2 ≤ 0 by linarith).trans (hp y (Finset.mem_filter.mp hy).1))
    (fun iv hiv => (show f x/2 ≤ 0 by linarith).trans (hbands iv (List.mem_filter.mp hiv).1))
    x ⟨hax.le,hxb.le⟩
  linarith

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
