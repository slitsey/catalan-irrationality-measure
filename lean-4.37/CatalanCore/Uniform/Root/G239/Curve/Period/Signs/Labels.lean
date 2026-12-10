module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.UpperRoot
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.BandPotential
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Basic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open PeriodContinuity

/-- The sign of the imaginary part identifies either row sheet at the left anchor. -/
theorem left_band_upper_label {P : Parameters} (S : PreparedCurve P) {x : ℝ}
    (hx : x ∈ S.ends.interval 1) {u : ℂ} (hu : S.data.G u x = 0)
    (hui : 0 < u.im) : u = S.y 2 x := by
  obtain ⟨hxm,hx0,hx1⟩ := row_band_regular S (Or.inl rfl) hx
  have hxca : x ≠ S.data.ca := by
    have hca := S.regular.ca_between.1
    have hs1 := S.ends.order.2.2.2.1
    change S.ends.uL < x ∧ x < -1 at hx
    linarith
  have hd := S.regular.degree (x : ℂ) (by exact_mod_cast hx0)
    (by exact_mod_cast hx1) (by exact_mod_cast hxm)
  have hn := S.regular.real_root_counts 1 x hx hx0 hxca
  have hn' : Set.ncard {y : ℝ | S.data.G y x = 0} = 2 := by simpa using hn
  have hnp : 0 < Set.ncard {y : ℝ | S.data.G y x = 0} := by rw [hn']; norm_num
  obtain ⟨a,ha⟩ := (Set.ncard_pos (Set.finite_of_ncard_pos hnp)).mp hnp
  have hp : S.data.GPolynomial x ≠ 0 := by
    intro h
    rw [h] at hd
    simp at hd
  apply quartic_unique_upper_root (S.data.GPolynomial x) hp (by omega)
  · intro w hw
    change S.data.G (star w) x = 0
    have hc := Fields.Sheets.quartic_conjugation S.data w (x : ℂ)
    have hw' : S.data.G w x = 0 := hw
    simpa only [star_zero,map_zero,Complex.star_def,Complex.conj_ofReal] using
      hc.symm.trans (congrArg star hw')
  · exact ⟨a,ha⟩
  · exact hu
  · exact S.sheets.quartic_real 1 hx hx0 2
  · exact hui
  · exact S.signs.row_band x (Or.inl hx)

theorem left_band_lower_label {P : Parameters} (S : PreparedCurve P) {x : ℝ}
    (hx : x ∈ S.ends.interval 1) {u : ℂ} (hu : S.data.G u x = 0)
    (hui : u.im < 0) : u = S.y 0 x := by
  have hx0 := (row_band_regular S (Or.inl rfl) hx).2.1
  have hconj : S.data.G (star u) x = 0 := by
    have hc := Fields.Sheets.quartic_conjugation S.data u (x : ℂ)
    simpa only [star_zero,map_zero,Complex.star_def,Complex.conj_ofReal] using
      hc.symm.trans (congrArg star hu)
  have hs : 0 < (star u).im := by simpa using neg_pos.mpr hui
  have he := left_band_upper_label S hx hconj hs
  have hy := (S.sheets.y_real 1 x hx hx0 2).2
  have hy' : star (S.y 2 x) = S.y 0 x := by simpa [Ends.sheet] using hy
  simpa only [star_star,hy'] using congrArg star he

#print axioms left_band_upper_label
#print axioms left_band_lower_label
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
