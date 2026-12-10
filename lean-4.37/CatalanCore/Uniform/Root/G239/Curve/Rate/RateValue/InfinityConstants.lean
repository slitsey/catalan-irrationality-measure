module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ShiftedPrimitive
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityPath

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem sum_infinity_constants {P : Parameters} (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) : ∑ k, C.l k=0 := by
  have hpath := infinityPath_tendsto_infty 0 (h:=1) (p:=1) (by norm_num) (by norm_num)
  have hlim := tendsto_finsetSum Finset.univ (fun k _ => (shiftedPrimitive_limit C k).comp hpath)
  have hzero : (fun s : ℝ => ∑ k, shiftedPrimitive C k (infinityPath 0 1 1 s))=ᶠ[𝓝[>] 0]
      (fun _ => (0:ℝ)) := by
    have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hi] with s hs
    have hg := congrArg Complex.re (C.g_sum (infinityPath 0 1 1 s)
      (infinityPath_upper 0 (by norm_num) 1 hs).le)
    simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,shiftedPrimitive,
      infinityCoefficient,Matrix.cons_val_zero,Matrix.cons_val_succ,Complex.zero_re,
      Complex.one_re,Complex.neg_re,Complex.add_re,Complex.sub_re] at hg ⊢
    simp only [Fin.sum_univ_zero,add_zero,zero_mul,mul_zero,one_mul,neg_one_mul,Complex.zero_re] at hg ⊢
    <;> linarith
  have hz := hlim.congr' hzero
  exact tendsto_nhds_unique hz tendsto_const_nhds

#print axioms sum_infinity_constants
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


