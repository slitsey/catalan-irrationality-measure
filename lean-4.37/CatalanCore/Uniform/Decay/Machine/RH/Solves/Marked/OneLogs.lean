module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneLogAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneRoot
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OffRealFactors

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem one_log_minus_upper {z : ℂ} (hz : 0 < z.im) :
    Complex.log (1 - z) = Complex.log (z - 1) - Real.pi * Complex.I := by
  simpa only [show -(z - 1) = 1 - z by ring] using
    Beta.log_neg_of_im_pos (show 0 < (z - 1).im by simpa using hz)

theorem one_log_minus_lower {z : ℂ} (hz : z.im < 0) :
    Complex.log (1 - z) = Complex.log (z - 1) + Real.pi * Complex.I := by
  simpa only [show -(z - 1) = 1 - z by ring] using
    Beta.log_neg_of_im_neg (show (z - 1).im < 0 by simpa using hz)

theorem oneLogFrame_unit (A B C D f L R s q : ℂ) : IsUnit (oneLogFrame A B C D f L R s q) :=
  triangular_unit _ _ _ _ _

theorem oneLogFrame_analytic {A B C D f L R s q : ℂ → ℂ} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z) (hC : AnalyticAt ℂ C z)
    (hD : AnalyticAt ℂ D z) (hf : AnalyticAt ℂ f z) (hL : AnalyticAt ℂ L z)
    (hR : AnalyticAt ℂ R z) (hs : AnalyticAt ℂ s z) (hq : AnalyticAt ℂ q z) :
    AnalyticAt ℂ (fun w => oneLogFrame (A w) (B w) (C w) (D w) (f w) (L w) (R w) (s w) (q w)) z := by
  unfold oneLogFrame
  apply triangular_analytic
  · exact ((hA.neg.mul hR).div analyticAt_const oneLogDen_ne_zero).add
      ((hB.mul hq).div analyticAt_const (by norm_num))
  · exact ((hC.neg.mul hR).div analyticAt_const oneLogDen_ne_zero).add
      ((hD.mul hq).div analyticAt_const (by norm_num))
  · exact (hf.mul hL).div analyticAt_const oneLogDen_ne_zero
  · exact (((hf.neg.mul hA).mul (hL.pow 2)).div analyticAt_const (by simp [oneLogDen_ne_zero])).add
      (((hf.mul hB).mul hs).div analyticAt_const (by norm_num))
  · exact (((hf.neg.mul hC).mul (hL.pow 2)).div analyticAt_const (by simp [oneLogDen_ne_zero])).add
      (((hf.mul hD).mul hs).div analyticAt_const (by norm_num))

noncomputable def oneLogRaw (A B C D f : ℂ → ℂ) (z : ℂ) : Mat :=
  oneLogFrame (A z) (B z) (C z) (D z) (f z) (Complex.log (z - 1)) (Complex.log (1 - z))
    (Beta.sq z) (Beta.cutSq z) * oneBase (Beta.sq z)

theorem oneLogRaw_unit (A B C D f : ℂ → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (oneLogRaw A B C D f z) :=
  (oneLogFrame_unit _ _ _ _ _ _ _ _ _).mul (oneBase_unit (Beta.sq_ne_zero_offReal hz))

theorem oneLogRaw_analytic {A B C D f : ℂ → ℂ} {z : ℂ} (hz : z.im ≠ 0)
    (hA : AnalyticAt ℂ A z) (hB : AnalyticAt ℂ B z) (hC : AnalyticAt ℂ C z)
    (hD : AnalyticAt ℂ D z) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (oneLogRaw A B C D f) z := by
  have hZm : AnalyticAt ℂ (fun w : ℂ => w - 1) z := analyticAt_id.sub analyticAt_const
  have h1Z : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := analyticAt_const.sub analyticAt_id
  have hZp : AnalyticAt ℂ (fun w : ℂ => w + 1) z := analyticAt_id.add analyticAt_const
  have hm : z - 1 ∈ Complex.slitPlane := Or.inr (by simpa using hz)
  have hn : 1 - z ∈ Complex.slitPlane := Or.inr (by simpa using neg_ne_zero.mpr hz)
  have hp : z + 1 ∈ Complex.slitPlane := Or.inr (by simpa using hz)
  have hsq := ContourProof.sq_analyticAt_nonreal hz
  have hcut : AnalyticAt ℂ Beta.cutSq z :=
    (analyticAt_const.mul (Beta.analyticAt_sqrt_comp h1Z hn)).mul (Beta.analyticAt_sqrt_comp hZp hp)
  exact (oneLogFrame_analytic hA hB hC hD hf (hZm.clog hm) (h1Z.clog hn) hsq hcut).mul
    (oneBase_analytic hsq)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
