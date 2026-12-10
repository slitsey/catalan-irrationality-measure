module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.EndLocal

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set

private theorem sqrt_upper_rotate {z : ℂ} (hz : 0 < z.im) :
    Complex.sqrt z = I * Complex.sqrt (-z) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite]
  simp only [hz.le, if_pos, Complex.neg_im, not_le.mpr (neg_neg_of_pos hz), if_false,
    norm_neg, Complex.neg_re, sub_neg_eq_add, one_mul, neg_one_mul]
  ring_nf
  simp

/-- A local analytic continuation of a principal real radical from the upper half-plane. -/
noncomputable def realRadicalExtension (r j : ℝ) (z : ℂ) : ℂ :=
  if j < r then I * Complex.sqrt ((r : ℂ) - z) else Complex.sqrt (z - r)

theorem realRadicalExtension_eq (r j : ℝ) {z : ℂ} (hz : 0 < z.im) :
    realRadicalExtension r j z = Complex.sqrt (z - r) := by
  unfold realRadicalExtension
  split_ifs
  · have hh : 0 < (z - (r : ℂ)).im := by simpa using hz
    rw [sqrt_upper_rotate hh]
    congr 2
    ring
  · rfl

theorem realRadicalExtension_sq (r j : ℝ) (z : ℂ) :
    realRadicalExtension r j z ^ 2 = z - r := by
  unfold realRadicalExtension
  split_ifs
  · simp [mul_pow, Complex.sqrt, Complex.I_sq]
  · simp [Complex.sqrt]

theorem realRadicalExtension_ne_zero (r j : ℝ) {z : ℂ} (hz : z ≠ (r : ℂ)) :
    realRadicalExtension r j z ≠ 0 := by
  intro he
  have hh := realRadicalExtension_sq r j z
  rw [he, zero_pow (by decide)] at hh
  exact hz (sub_eq_zero.mp hh.symm)

theorem realRadicalExtension_analyticAt (r j : ℝ) (hj : j ≠ r) :
    AnalyticAt ℂ (realRadicalExtension r j) (j : ℂ) := by
  have hs {a : ℂ} (ha : a ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.sqrt a :=
    Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds ha)
  unfold realRadicalExtension
  by_cases hlt : j < r
  · simp only [if_pos hlt]
    have hp : (r : ℂ) - j ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simpa using sub_pos.mpr hlt
    have ha : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) - z) (j : ℂ) := by fun_prop
    have hc := AnalyticAt.comp (f := fun z : ℂ => (r : ℂ) - z) (hs hp) ha
    simpa only [Function.comp_def, Pi.mul_def] using analyticAt_const.mul hc
  · simp only [if_neg hlt]
    have hp : (j : ℂ) - r ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simpa using sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hj))
    have ha : AnalyticAt ℂ (fun z : ℂ => z - (r : ℂ)) (j : ℂ) := by fun_prop
    exact AnalyticAt.comp (f := fun z : ℂ => z - (r : ℂ)) (hs hp) ha

#print axioms realRadicalExtension_eq
#print axioms realRadicalExtension_analyticAt

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux



