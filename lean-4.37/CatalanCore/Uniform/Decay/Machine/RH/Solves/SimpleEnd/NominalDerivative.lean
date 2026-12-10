module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LogDerivative
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ScalarProducts

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

theorem hasDerivAt_upperPreimage_logderiv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ => w+Beta.sqUpper w) ((1/Beta.sq z)*(z+Beta.sqUpper z)) z := by
  have he : (fun w : ℂ => w+Beta.sqUpper w) =ᶠ[𝓝 z] Beta.z₂ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    simp only [Beta.z₂,Beta.sqUpper_eq_sq hw.le]
  have hh := (hasDerivAt_z₂_logderiv hz).congr_of_eventuallyEq he
  simpa only [Beta.z₂,Beta.sqUpper_eq_sq hz.le] using hh

theorem nominalScalar_hasDerivAt {P : Parameters} (hP : Admissible P) (k : Fin 6) (j : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (nominalScalar P k j)
      ((((P.n0*j : ℝ) : ℂ)*(correction P Beta.sq (activeFirst k) z-correction P Beta.sq (activeSecond k) z))*
        nominalScalar P k j z) z := by
  have h0 : z ≠ 0 := by intro he; simp [he] at hz
  have h1 : z ≠ 1 := by intro he; simp [he] at hz
  have hm : z ≠ -1 := by intro he; simp [he] at hz
  have hs := Weights.sq_ne_zero h1 hm
  have hn : (P.n0 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  by_cases hk : k = 0 ∨ k = 4 ∨ k = 5
  · have he : nominalScalar P k j = Seams.rowProduct (Beta.nominal P j) := by
      funext w; simp only [nominalScalar,hk,ite_true]
    rw [he]
    apply (hasDerivAt_rowProduct (p := Beta.nominal P j) hz).congr_deriv
    congr 1
    rcases hk with rfl|rfl|rfl
    all_goals dsimp [activeFirst,activeSecond,correction,Beta.nominal,
      Parameters.n,Parameters.g,Parameters.h,Parameters.C,Parameters.L,Parameters.b,Parameters.q]
    all_goals push_cast
    all_goals field_simp [hn,h0,sub_ne_zero.mpr h1,hs]
    all_goals ring
  by_cases hc : k = 1
  · subst k
    have he : nominalScalar P 1 j = fun w : ℂ => (w+Beta.sqUpper w)^(-2*(Beta.nominal P j).g) := by
      funext w; simp [nominalScalar]
    rw [he]
    apply (hasDerivAt_logderiv_zpow (hasDerivAt_upperPreimage_logderiv hz)
      (Beta.add_sqUpper_ne_zero z) (-2*(Beta.nominal P j).g)).congr_deriv
    congr 1
    dsimp [activeFirst,activeSecond,correction,Beta.nominal,Parameters.g]
    push_cast
    field_simp [hn,h0,sub_ne_zero.mpr h1,hs]
    ring
  · have hcol : k = 2 ∨ k = 3 := by fin_cases k <;> simp_all
    have he : nominalScalar P k j = Seams.columnProduct (Beta.nominal P j) := by
      funext w; simp only [nominalScalar,hk,hc,ite_false]
    rw [he]
    apply (hasDerivAt_columnProduct (p := Beta.nominal P j) hz).congr_deriv
    congr 1
    rcases hcol with rfl|rfl
    all_goals dsimp [activeFirst,activeSecond,correction,Beta.nominal,Parameters.b,Parameters.q]
    all_goals push_cast
    all_goals field_simp [hn,h0,sub_ne_zero.mpr h1]
    all_goals ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
