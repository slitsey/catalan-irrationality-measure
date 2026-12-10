module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.PathEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.TimeGeneric
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityPath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set RateIntegrals PeriodSigns

theorem infinityPath_re (a h : ℝ) (p : ℕ) (s : ℝ) : (infinityPath a h p s).re=a := by
  unfold infinityPath
  rw [← Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,
    Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,mul_zero,sub_zero,add_zero]

theorem infinityPath_ne_node (t : NodeParameter) (a h : ℝ) (ha : 0≤a) (p : ℕ) (s : ℝ) :
    infinityPath a h p s≠(familyData t).w := by
  intro he
  have hh := congrArg Complex.re he
  rw [infinityPath_re] at hh
  have hw := family_w_re_negative t
  linarith

noncomputable def joinPath (s : ℝ) : ℂ := quadraticPath ((1+5*I)/4) (1/4) ((1+2*I)/64) s

theorem joinPath_formula (s : ℝ) : joinPath s=(s:ℂ)/2+5/4*I+(1+2*I)/16*((s:ℂ)*(1-s)) := by
  unfold joinPath quadraticPath
  ring

theorem joinPath_continuous : Continuous joinPath := quadraticPath_continuous _ _ _
@[simp] theorem joinPath_zero : joinPath 0=5/4*I := by rw [joinPath_formula]; norm_num
@[simp] theorem joinPath_one : joinPath 1=1/2+5/4*I := by rw [joinPath_formula]; norm_num
@[simp] theorem joinPath_re (s : ℝ) : (joinPath s).re=s/2+s*(1-s)/16 := by
  rw [joinPath_formula]
  simp
  ring
@[simp] theorem joinPath_im (s : ℝ) : (joinPath s).im=5/4+s*(1-s)/8 := by
  rw [joinPath_formula]
  simp
  ring

theorem joinPath_upper {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : 0<(joinPath s).im := by
  rw [joinPath_im]
  have hp := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  linarith

theorem joinPath_norm {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : ‖joinPath s‖≤4 := by
  have hp := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hpp : s*(1-s)≤1 := by nlinarith [sq_nonneg (s-1/2)]
  have hr : 0≤(joinPath s).re := by rw [joinPath_re]; linarith [hs.1]
  have hi : 0≤(joinPath s).im := (joinPath_upper hs).le
  have hh := Complex.norm_le_abs_re_add_abs_im (joinPath s)
  rw [abs_of_nonneg hr,abs_of_nonneg hi,joinPath_re,joinPath_im] at hh
  linarith [hs.2]

theorem joinPath_ne_node (t : NodeParameter) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    joinPath s≠(familyData t).w := by
  intro he
  have hh := congrArg Complex.re he
  have hp := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  rw [joinPath_re] at hh
  have hw := family_w_re_negative t
  linarith [hs.1]
#print axioms joinPath_norm
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
