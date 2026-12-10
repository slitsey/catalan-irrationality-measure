module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ScalarGerm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OffRealFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Factors
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Joukowski

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

theorem hasDerivAt_logderiv_mul {f g : ℂ → ℂ} {a b z : ℂ}
    (hf : HasDerivAt f (a*f z) z) (hg : HasDerivAt g (b*g z) z) :
    HasDerivAt (fun w => f w*g w) ((a+b)*(f z*g z)) z := by
  convert hf.mul hg using 1 <;> ring

theorem hasDerivAt_logderiv_zpow {f : ℂ → ℂ} {a z : ℂ} (hf : HasDerivAt f (a*f z) z)
    (hf0 : f z ≠ 0) (n : ℤ) : HasDerivAt (fun w => f w^n) ((n : ℂ)*a*f z^n) z := by
  have hh := (hasDerivAt_zpow n (f z) (Or.inl hf0)).comp z hf
  convert hh using 1
  · funext w; rfl
  · rw [zpow_sub₀ hf0,zpow_one]
    field_simp [hf0] <;> ring

theorem hasDerivAt_z₂_logderiv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt Beta.z₂ ((1/Beta.sq z)*Beta.z₂ z) z := by
  have hm : z ≠ -1 := by intro he; simp [he] at hz
  have hp : z ≠ 1 := by intro he; simp [he] at hz
  have hs0 := Weights.sq_ne_zero hp hm
  have hsu : HasDerivAt Beta.sqUpper (z/Beta.sqUpper z) z := by
    apply Beta.hasDerivAt_sqUpper
    · apply Complex.mem_slitPlane_iff.mpr; left; simpa using hz
    · apply Complex.mem_slitPlane_iff.mpr; left; simpa using hz
    · rw [Beta.sqUpper_eq_sq hz.le]; exact hs0
  have heq : Beta.sq =ᶠ[𝓝 z] Beta.sqUpper := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    exact (Beta.sqUpper_eq_sq hw.le).symm
  have hs : HasDerivAt Beta.sq (z/Beta.sq z) z := by
    rw [← Beta.sqUpper_eq_sq hz.le]
    exact hsu.congr_of_eventuallyEq heq
  have hh := (hasDerivAt_id z).add hs
  convert hh using 1
  · funext w; rfl
  · dsimp [Beta.z₂]
    field_simp [hs0]
    ring

theorem hasDerivAt_rowProduct {p : Beta.Tuple} {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (Seams.rowProduct p)
      ((((-p.g : ℤ) : ℂ)/Beta.sq z+(p.h : ℂ)/(z*(z-1))+((-p.C : ℤ) : ℂ)/z)*Seams.rowProduct p z) z := by
  have h0 : z ≠ 0 := by intro he; simp [he] at hz
  have h1 : z ≠ 1 := by intro he; simp [he] at hz
  have hZ := hasDerivAt_logderiv_zpow (hasDerivAt_z₂_logderiv hz) (Beta.z₂_ne_zero z) (-p.g)
  have hrat : HasDerivAt (fun w : ℂ => 1-1/w) ((1/(z*(z-1)))*(1-1/z)) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id z) h0) using 1
    · funext w; rfl
    · dsimp only [id_eq]
      field_simp [h0,sub_ne_zero.mpr h1] <;> ring
  have hR := hasDerivAt_logderiv_zpow hrat (Weights.one_sub_inv_ne_zero h0 h1) p.h
  have hid : HasDerivAt (fun w : ℂ => w) ((1/z)*z) z := by
    convert hasDerivAt_id z using 1
    all_goals first | rfl | simp [h0]
  have hP := hasDerivAt_logderiv_zpow hid h0 (-p.C)
  have hh := hasDerivAt_logderiv_mul (hasDerivAt_logderiv_mul hZ hR) hP
  convert hh using 1
  · funext w; rfl
  · simp only [Seams.rowProduct,div_eq_mul_inv]; ring

theorem hasDerivAt_columnProduct {p : Beta.Tuple} {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (Seams.columnProduct p)
      (((p.b : ℂ)/z+(p.q : ℂ)/(z-1))*Seams.columnProduct p z) z := by
  have h0 : z ≠ 0 := by intro he; simp [he] at hz
  have h1 : z ≠ 1 := by intro he; simp [he] at hz
  have hid : HasDerivAt (fun w : ℂ => w) ((1/z)*z) z := by
    convert hasDerivAt_id z using 1
    all_goals first | rfl | simp [h0]
  have hneg : HasDerivAt (fun w : ℂ => 1-w) ((1/(z-1))*(1-z)) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z) using 1
    · funext w; rfl
    · field_simp [sub_ne_zero.mpr h1]; ring
  have hh := hasDerivAt_logderiv_mul (hasDerivAt_logderiv_zpow hid h0 p.b)
    (hasDerivAt_logderiv_zpow hneg (sub_ne_zero.mpr (Ne.symm h1)) p.q)
  convert hh using 1
  · funext w; rfl
  · simp only [Seams.columnProduct,div_eq_mul_inv]; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
