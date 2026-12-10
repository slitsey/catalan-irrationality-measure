module

public import Mathlib
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Bornology Set Complex

/-- One compact coordinate for a vertical path from infinity to a real endpoint. -/
noncomputable def infinityPath (a h : ℝ) (p : ℕ) (s : ℝ) : ℂ :=
  (a : ℂ)+Complex.I*(h : ℂ)*(((1-s)/s : ℝ) : ℂ)^p

noncomputable def infinityPathDerivative (h : ℝ) (p : ℕ) (s : ℝ) : ℂ :=
  Complex.I*(h : ℂ)*(p : ℂ)*(((1-s)/s : ℝ) : ℂ)^(p-1)*(-1/(s : ℂ)^2)

@[simp] theorem infinityPath_im (a h : ℝ) (p : ℕ) (s : ℝ) :
    (infinityPath a h p s).im=h*((1-s)/s)^p := by
  unfold infinityPath
  rw [← Complex.ofReal_pow]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,
    Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,mul_zero,sub_zero]

@[simp] theorem infinityPath_one (a h : ℝ) {p : ℕ} (hp : 0<p) :
    infinityPath a h p 1=(a : ℂ) := by simp [infinityPath,ne_of_gt hp]

 theorem infinityPath_upper (a : ℝ) {h : ℝ} (hh : 0<h) (p : ℕ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0<(infinityPath a h p s).im := by
  rw [infinityPath_im]
  exact mul_pos hh (pow_pos (div_pos (sub_pos.mpr hs.2) hs.1) _)

 theorem infinityPath_hasDerivAt (a h : ℝ) (p : ℕ) {s : ℝ} (hs : s≠0) :
    HasDerivAt (infinityPath a h p) (infinityPathDerivative h p s) s := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have hsc : (s : ℂ)≠0 := by exact_mod_cast hs
  have hr := ((hasDerivAt_const s (1 : ℂ)).sub hc).div hc hsc
  have hd := ((hr.pow p).const_mul (Complex.I*(h : ℂ))).const_add (a : ℂ)
  convert hd using 1
  · funext t
    simp only [infinityPath,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
      Pi.pow_apply,Pi.div_apply,Pi.sub_apply]
  · simp only [infinityPathDerivative,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
      Pi.pow_apply,Pi.div_apply,Pi.sub_apply]
    ring
 theorem infinityPath_tendsto_end (a : ℝ) {h : ℝ} (hh : 0<h) {p : ℕ} (hp : 0<p) :
    Tendsto (infinityPath a h p) (𝓝[<] 1) (𝓝[{z : ℂ | 0≤z.im}] (a : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc := (infinityPath_hasDerivAt a h p (s := 1) (by norm_num)).continuousAt
    simpa only [infinityPath_one a h hp] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ)<1)] with s hs
    exact (infinityPath_upper a hh p hs).le

 theorem infinityPath_tendsto_infty (a : ℝ) {h : ℝ} (hh : 0<h) {p : ℕ} (hp : 0<p) :
    Tendsto (infinityPath a h p) (𝓝[>] 0)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0≤z.im}) := by
  have ht : Tendsto (fun s : ℝ => (1-s)/s) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hi : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    filter_upwards [hi.eventually (eventually_ge_atTop (b+1)),self_mem_nhdsWithin] with s hb hs
    have hn : s≠0 := ne_of_gt (show 0<s from hs)
    have he : (1-s)/s=s⁻¹-1 := by field_simp <;> ring
    rw [he]
    linarith
  have him : Tendsto (fun s => (infinityPath a h p s).im) (𝓝[>] 0) atTop := by
    simpa only [infinityPath_im,Function.comp_def] using ((tendsto_pow_atTop (ne_of_gt hp)).comp ht).const_mul_atTop hh
  apply tendsto_inf.mpr
  constructor
  · apply tendsto_norm_atTop_iff_cobounded.mp
    exact tendsto_atTop_mono (fun s =>
      (le_abs_self (infinityPath a h p s).im).trans (Complex.abs_im_le_norm _)) him
  · apply tendsto_principal.mpr
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ)<1)] with s hs
    exact (infinityPath_upper a hh p hs).le

#print axioms infinityPath_hasDerivAt
#print axioms infinityPath_tendsto_end
#print axioms infinityPath_tendsto_infty
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals




