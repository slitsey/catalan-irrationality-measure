module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory

theorem two_half_integral_error (f g F G : ℝ → ℝ) (e : ℝ)
    (hf : IntervalIntegrable f volume 0 (1/2)) (hg : IntervalIntegrable g volume (1/2) 1)
    (hF : IntervalIntegrable F volume 0 (1/2)) (hG : IntervalIntegrable G volume (1/2) 1)
    (hleft : ∀ s∈Icc (0 : ℝ) (1/2),f s-F s≤e*(3/2-s))
    (hright : ∀ s∈Icc (1/2 : ℝ) 1,g s-G s≤e*(1/2+s)) :
    (∫ s in (0 : ℝ)..(1/2),f s)+(∫ s in (1/2 : ℝ)..1,g s) ≤
      (∫ s in (0 : ℝ)..(1/2),F s)+(∫ s in (1/2 : ℝ)..1,G s)+(5/4)*e := by
  have hlin : IntervalIntegrable (fun s : ℝ => e*(3/2-s)) volume 0 (1/2) :=
    (by fun_prop : Continuous (fun s : ℝ => e*(3/2-s))).intervalIntegrable _ _
  have hrin : IntervalIntegrable (fun s : ℝ => e*(1/2+s)) volume (1/2) 1 :=
    (by fun_prop : Continuous (fun s : ℝ => e*(1/2+s))).intervalIntegrable _ _
  have hL := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ)≤1/2) (hf.sub hF) hlin hleft
  have hR := intervalIntegral.integral_mono_on (by norm_num : (1/2 : ℝ)≤1) (hg.sub hG) hrin hright
  have hLi : (∫ s in (0 : ℝ)..(1/2),e*(3/2-s))=(5/8)*e := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f:=fun _ : ℝ => (3/2 : ℝ)) (g:=fun s : ℝ => s) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),integral_id]
    norm_num
    ring
  have hRi : (∫ s in (1/2 : ℝ)..1,e*(1/2+s))=(5/8)*e := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (f:=fun _ : ℝ => (1/2 : ℝ)) (g:=fun s : ℝ => s) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),integral_id]
    norm_num
    ring
  rw [intervalIntegral.integral_sub hf hF,hLi] at hL
  rw [intervalIntegral.integral_sub hg hG,hRi] at hR
  linarith

#print axioms two_half_integral_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
