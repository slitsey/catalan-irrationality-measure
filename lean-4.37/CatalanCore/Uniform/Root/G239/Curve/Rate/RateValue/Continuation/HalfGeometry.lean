module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryBranch
public import CatalanCore.Uniform.Root.G239.Curve.QuarticDegree
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyBox
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityPath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open Complex Polynomial Set

theorem family_w_re_negative (t : NodeParameter) : (familyData t).w.re<0 := by
  have hb := familyCoordinate_bound t 4
  change |(familyData t).w.re-boxCentre 4|≤boxRadius 4 at hb
  norm_num [boxCentre,boxRadius,loopIndex,unitCentre,unitScale,familyDelta] at hb
  linarith [(abs_le.mp hb).2]

theorem infinityPath_re (a h : ℝ) (p : ℕ) (s : ℝ) : (infinityPath a h p s).re=a := by
  have he : infinityPath a h p s=(a:ℂ)+Complex.I*((h*((1-s)/s)^p:ℝ):ℂ) := by
    unfold infinityPath
    push_cast
    ring
  rw [he]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]

theorem half_path_separable (t : NodeParameter) (h : ℝ) (hh : 0<h) (p : ℕ)
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    ((familyData t).GPolynomial (infinityPath (1/2) h p s)).Separable := by
  let z := infinityPath (1/2) h p s
  have hz : 0<z.im := infinityPath_upper _ hh p hs
  have hreal (r : ℝ) : z≠(r:ℂ) := by
    intro he
    have hz2 := hz
    rw [he,Complex.ofReal_im] at hz2
    exact (lt_irrefl (0:ℝ)) hz2
  have h0 : z≠0 := by simpa only [Complex.ofReal_zero] using hreal 0
  have h1 : z≠1 := by simpa only [Complex.ofReal_one] using hreal 1
  have hm : z≠-1 := by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hreal (-1)
  have hw : z≠(familyData t).w := by
    intro he
    have hr := congrArg Complex.re he
    have hn := family_w_re_negative t
    rw [show z.re=1/2 by exact infinityPath_re _ _ _ _] at hr
    linarith
  have hwb : z≠star (familyData t).w := by
    intro he
    have hi : (star (familyData t).w).im= -(familyData t).w.im := by simp
    rw [he,hi] at hz
    linarith [familyData_im t]
  have hnb : ¬IsBranchValue (familyData t) z := by
    intro hb
    have he := ((family_branch_geometry t).branch_locus z h0 h1 hm).mp hb
    rcases he with he | he | he | he | he | he | he | he | he
    · exact hreal _ he
    · exact hreal _ he
    · exact hreal _ he
    · exact hreal _ he
    · exact hreal _ he
    · exact hreal _ he
    · exact hreal _ he
    · exact hw he
    · exact hwb he
  rw [Polynomial.separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k:=ℂ) (K:=ℂ) _ _).mpr
  intro y
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hy : (familyData t).G y z=0
  · exact Or.inr (by intro hd; exact hnb ⟨y,hy,hd⟩)
  · exact Or.inl hy

#print axioms family_w_re_negative
#print axioms half_path_separable
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
