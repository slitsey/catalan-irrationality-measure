module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Cells

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def nodeDensity (e x : ℝ) : ℝ := if 0 < x ∧ x < 1 then 1 else if 1 < x ∧ x < e then 1/2 else 0
noncomputable def sideFactor (J x : ℝ) : ℝ := if x < J then Real.pi⁻¹ else -Real.pi⁻¹
noncomputable def bandFactor (J : ℝ) (iv : ℝ × ℝ) : ℝ := if J ≤ iv.1 then -Real.pi⁻¹ else Real.pi⁻¹

theorem sideFactor_ne_zero (J x : ℝ) : sideFactor J x ≠ 0 := by
  unfold sideFactor
  split_ifs <;> simp [ne_of_gt Real.pi_pos]

theorem bandFactor_ne_zero (J : ℝ) (iv : ℝ × ℝ) : bandFactor J iv ≠ 0 := by
  unfold bandFactor
  split_ifs <;> simp [ne_of_gt Real.pi_pos]

theorem baseUncharged_ne_zero (d : Data) {x : ℝ} (hx : x ∈ baseUncharged d) : x ≠ 0 := by
  intro hz
  apply hx.1
  simp only [Data.P,CoverAux.eval_poles,hz,Complex.ofReal_zero,zero_mul]

theorem cutCell_le_iff {cuts p : Finset ℝ} {x y q : ℝ}
    (hx : x ∈ cutCell cuts p) (hy : y ∈ cutCell cuts p) (hq : q ∈ cuts) : q ≤ x ↔ q ≤ y :=
  (hx q hq).symm.trans (hy q hq)

theorem gapCell_coefficients (d : Data) (c : BandCertificate d) (J : ℝ) {p : Finset ℝ} {x y : ℝ}
    (hx : x ∈ gapCell d c J p) (hy : y ∈ gapCell d c J p) :
    nodeDensity d.e x = nodeDensity d.e y ∧ sideFactor J x = sideFactor J y := by
  classical
  have h0 := cutCell_le_iff hx.1 hy.1 (show (0 : ℝ) ∈ densityCuts d J by simp [densityCuts])
  have h1 := cutCell_le_iff hx.1 hy.1 (show (1 : ℝ) ∈ densityCuts d J by simp [densityCuts])
  have he := cutCell_le_iff hx.1 hy.1 (show d.e ∈ densityCuts d J by simp [densityCuts])
  have hJ := cutCell_le_iff hx.1 hy.1 (show J ∈ densityCuts d J by simp [densityCuts])
  have h0' : 0 < x ↔ 0 < y := by
    have hx0 := baseUncharged_ne_zero d hx.2.1
    have hy0 := baseUncharged_ne_zero d hy.2.1
    constructor <;> intro hh
    · exact lt_of_le_of_ne (h0.mp hh.le) (Ne.symm hy0)
    · exact lt_of_le_of_ne (h0.mpr hh.le) (Ne.symm hx0)
  have h1' : 1 < x ↔ 1 < y := by
    constructor <;> intro hh
    · exact lt_of_le_of_ne (h1.mp hh.le) (Ne.symm hy.2.1.2.1)
    · exact lt_of_le_of_ne (h1.mpr hh.le) (Ne.symm hx.2.1.2.1)
  have hx1 : x < 1 ↔ y < 1 := by simpa only [not_le] using not_congr h1
  have hxe : x < d.e ↔ y < d.e := by simpa only [not_le] using not_congr he
  have hxJ : x < J ↔ y < J := by simpa only [not_le] using not_congr hJ
  constructor
  · simp only [nodeDensity,h0',h1',hx1,hxe]
  · simp only [sideFactor,hxJ]

theorem comparisons_on_interval {a b q x y : ℝ} (hq : q ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (q < x ↔ q < y) ∧ (x < q ↔ y < q) := by
  by_cases hl : q < a
  · have hqx : q < x := hl.trans_le hx.1
    have hqy : q < y := hl.trans_le hy.1
    exact ⟨iff_of_true hqx hqy,iff_of_false (not_lt.mpr hqx.le) (not_lt.mpr hqy.le)⟩
  · have hr : b < q := by
      by_contra hn
      exact hq ⟨le_of_not_gt hl,le_of_not_gt hn⟩
    have hxq : x < q := hx.2.trans_lt hr
    have hyq : y < q := hy.2.trans_lt hr
    exact ⟨iff_of_false (not_lt.mpr hxq.le) (not_lt.mpr hyq.le),iff_of_true hxq hyq⟩

variable {d : Data}

theorem BandCertificate.nodeDensity_constant (c : BandCertificate d) (h : d.Admissible)
    (hu : EndpointsUncharged d) {iv : ℝ × ℝ} (hiv : iv ∈ c.bands) {x : ℝ} (hx : x ∈ Icc iv.1 iv.2) :
    nodeDensity d.e x = nodeDensity d.e iv.1 := by
  have hbase := c.closed_uncharged h hu hiv
  have hleft : iv.1 ∈ Icc iv.1 iv.2 := left_mem_Icc.mpr (c.ordered iv hiv)
  have h0 : (0 : ℝ) ∉ Icc iv.1 iv.2 := by intro hz; exact baseUncharged_ne_zero d (hbase hz) rfl
  have h1 : (1 : ℝ) ∉ Icc iv.1 iv.2 := by intro hz; exact (hbase hz).2.1 rfl
  have he : d.e ∉ Icc iv.1 iv.2 := by intro hz; exact (hbase hz).2.2 rfl
  have hc0 := comparisons_on_interval h0 hx hleft
  have hc1 := comparisons_on_interval h1 hx hleft
  have hce := comparisons_on_interval he hx hleft
  simp only [nodeDensity,hc0.1,hc1.1,hc1.2,hce.2]

theorem sideFactor_on_band {J x : ℝ} {iv : ℝ × ℝ}
    (hJ : J ≤ iv.1 ∨ iv.2 ≤ J) (hx : x ∈ Ioo iv.1 iv.2) : sideFactor J x = bandFactor J iv := by
  unfold sideFactor bandFactor
  by_cases hl : J ≤ iv.1
  · rw [if_pos hl,if_neg (not_lt.mpr (hl.trans hx.1.le))]
  · have hr : iv.2 ≤ J := hJ.resolve_left hl
    rw [if_neg hl,if_pos (hx.2.trans_le hr)]

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
