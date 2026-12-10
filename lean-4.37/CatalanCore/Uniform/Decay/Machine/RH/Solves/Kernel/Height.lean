module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Set Filter Topology CatalanMeasure.Parametric

def upperDomain : Set ℂ := {z | 0 ≤ z.im}

/-- The principal logarithm is continuous from the closed upperDomain half-plane. -/
theorem log_continuousWithin_upper {z : ℂ} (hz : z ≠ 0) :
    ContinuousWithinAt Complex.log upperDomain z := by
  by_cases hs : z ∈ Complex.slitPlane
  · exact (continuousAt_clog hs).continuousWithinAt
  have hi : z.im = 0 := by
    by_contra h
    exact hs (Or.inr h)
  have hr : z.re < 0 := by
    have hre : z.re ≤ 0 := le_of_not_gt (fun h => hs (Or.inl h))
    apply lt_of_le_of_ne hre
    intro he
    apply hz
    exact Complex.ext he hi
  exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero hr hi

/-- A fixed complex power has the same upperDomain-side continuity away from zero. -/
theorem cpow_continuousWithin_upper {z : ℂ} (hz : z ≠ 0) (b : ℂ) :
    ContinuousWithinAt (fun w : ℂ => w ^ b) upperDomain z := by
  have hh := Complex.continuous_exp.continuousAt.comp_continuousWithinAt
    ((log_continuousWithin_upper hz).mul_const b)
  change Tendsto (fun w : ℂ => w ^ b) (𝓝[upperDomain] z) (𝓝 (z ^ b))
  rw [Complex.cpow_def_of_ne_zero hz]
  apply hh.congr'
  filter_upwards [(eventually_ne_nhds hz).filter_mono nhdsWithin_le_nhds] with w hw
  exact (Complex.cpow_def_of_ne_zero hw b).symm

/-- The branch functions are continuous from above away from the two hard ends. -/
theorem z₂_continuousWithin_upper (z : ℂ) (h1 : z ≠ 1) (hm1 : z ≠ -1) :
    ContinuousWithinAt Beta.z₂ upperDomain z := by
  have hplus : z + 1 ≠ 0 := by intro hh; apply hm1; linear_combination hh
  have hminus : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hmapminus : MapsTo (fun w : ℂ => w - 1) upperDomain upperDomain := by
    intro w hw
    simpa only [upperDomain, mem_setOf_eq, Complex.sub_im, Complex.one_im, sub_zero] using hw
  have hmapplus : MapsTo (fun w : ℂ => w + 1) upperDomain upperDomain := by
    intro w hw
    simpa only [upperDomain, mem_setOf_eq, Complex.add_im, Complex.one_im, add_zero] using hw
  have hleft : ContinuousWithinAt (fun w : ℂ => (w - 1) ^ (1 / 2 : ℂ)) upperDomain z := (cpow_continuousWithin_upper hminus (1 / 2 : ℂ)).comp (f := fun w : ℂ => w - 1) (x := z)
    (continuousWithinAt_id.sub_const 1) hmapminus
  have hright : ContinuousWithinAt (fun w : ℂ => (w + 1) ^ (1 / 2 : ℂ)) upperDomain z := (cpow_continuousWithin_upper hplus (1 / 2 : ℂ)).comp (f := fun w : ℂ => w + 1) (x := z)
    (continuousWithinAt_id.add_const 1) hmapplus
  exact continuousWithinAt_id.add (hleft.mul hright)

/-- The loop height is continuous on the closed upperDomain half-plane away from zero and the hard ends. -/
theorem height_continuousWithin_upper {P : Parameters} (C : Curve P) (z : ℂ)
    (hz : 0 ≤ z.im) (h0 : z ≠ 0) (h1 : z ≠ 1) (hm1 : z ≠ -1) :
    ContinuousWithinAt C.height upperDomain z := by
  have hg (a : Fin 4) : ContinuousWithinAt (fun w => (C.g a w).re) upperDomain z :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt (C.g_cont a z hz)
  have hbranch := (z₂_continuousWithin_upper z h1 hm1).norm.log
    (norm_ne_zero_iff.mpr (Beta.z₂_ne_zero z))
  have hlog0 : ContinuousWithinAt (fun w : ℂ => Real.log ‖w‖) upperDomain z := continuousWithinAt_id.norm.log (norm_ne_zero_iff.mpr h0)
  have hone : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hlog1 : ContinuousWithinAt (fun w : ℂ => Real.log ‖1 - w‖) upperDomain z := (continuousWithinAt_const.sub continuousWithinAt_id).norm.log (norm_ne_zero_iff.mpr hone)
  exact ((continuousWithinAt_const.mul ((hg 3).neg.add
    (((hg 0).sub (continuousWithinAt_const.mul hbranch)).max
      ((hg 1).add (continuousWithinAt_const.mul hbranch))))).add
      (continuousWithinAt_const.mul hlog1)).sub (continuousWithinAt_const.mul hlog0)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof




