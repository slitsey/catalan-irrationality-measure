module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Global

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Set Complex

noncomputable def slitDomain (w c : ℂ) : Set ℂ :=
  {z | 0 < z.im ∧ (z.re ≠ w.re ∨ 0 < (z.im-w.im)*(c.im-w.im))}

theorem slitDomain_open (w c : ℂ) : IsOpen (slitDomain w c) := by
  change IsOpen ({z : ℂ | 0 < z.im} ∩ ({z : ℂ | z.re ≠ w.re} ∪ {z : ℂ | 0 < (z.im-w.im)*(c.im-w.im)}))
  apply IsOpen.inter
  · exact isOpen_lt continuous_const Complex.continuous_im
  · have hn : IsOpen {z : ℂ | z.re ≠ w.re} := isOpen_ne.preimage Complex.continuous_re
    exact hn.union (isOpen_lt continuous_const ((Complex.continuous_im.sub continuous_const).mul continuous_const))

theorem slitDomain_center (w c : ℂ) (hc : 0 < c.im) (hne : c.im ≠ w.im) :
    c ∈ slitDomain w c := by
  exact ⟨hc, Or.inr (mul_self_pos.mpr (sub_ne_zero.mpr hne))⟩

theorem slitDomain_regular {w c z : ℂ} (hz : z ∈ slitDomain w c) : 0 < z.im ∧ z ≠ w := by
  refine ⟨hz.1, ?_⟩
  rintro rfl
  rcases hz.2 with he|he
  · exact he rfl
  · simpa using he

set_option maxHeartbeats 800000 in
theorem slitDomain_starConvex (w c : ℂ) (hc : 0 < c.im) (hre : c.re = w.re)
    (hne : c.im ≠ w.im) : StarConvex ℝ c (slitDomain w c) := by
  intro y hy a b ha hb hab
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa only [hb0, ha1, one_smul, zero_smul, add_zero] using slitDomain_center w c hc hne
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  change 0 < (a • c + b • y).im ∧ _
  simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re]
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg ha hc.le) (mul_pos hbp hy.1), ?_⟩
  rcases hy.2 with hyr|hyi
  · left
    intro he
    rw [hre] at he
    have hh : b * (y.re-w.re) = 0 := by linear_combination he - w.re*hab
    exact mul_ne_zero hb0 (sub_ne_zero.mpr hyr) hh
  · right
    have hp := add_pos_of_nonneg_of_pos
      (mul_nonneg ha (sq_nonneg (c.im-w.im))) (mul_pos hbp hyi)
    have he : a*(c.im-w.im)^2+b*((y.im-w.im)*(c.im-w.im)) =
        (a*c.im+b*y.im-w.im)*(c.im-w.im) := by
      linear_combination -(c.im-w.im)*w.im*hab
    exact he ▸ hp

theorem slitDomain_simplyConnected (w c : ℂ) (hc : 0 < c.im) (hre : c.re = w.re)
    (hne : c.im ≠ w.im) : SimplyConnectedSpace (slitDomain w c) := by
  letI := (slitDomain_starConvex w c hc hre hne).contractibleSpace
    ⟨c, slitDomain_center w c hc hne⟩
  infer_instance

#print axioms slitDomain_simplyConnected

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
