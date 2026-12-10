module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.FactorLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Intervals
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Vieta
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.LoopLabels
open Filter Topology Set Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH
open scoped BigOperators

theorem boundary_root_eq_sheet {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x∈e.interval I) (hx0 : x≠0) (hx1 : x≠1) (hxm : x≠-1)
    {v : ℂ} (hv : d.G v x=0) : ∃ k,v=y k x := by
  have hV (k : Fin 4) : Tendsto (y k) (𝓝[{z : ℂ | 0<z.im}] (x:ℂ)) (𝓝 (y k x)) :=
    (hy.upper_continuousWithinAt I hx hx0 k).tendsto.mono_left
      (nhdsWithin_mono _ (fun z hz => show 0≤z.im from (show 0<z.im from hz).le))
  have hf := EndsProof.quartic_factorization_at_limit h hy (fun k => y k x) hV v
  have hlead : ((x:ℂ)^3*((x:ℂ)-1)^3*((x:ℂ)+1))≠0 := by
    have h0 : (x:ℂ)≠0 := by exact_mod_cast hx0
    have h1 : (x:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hx1)
    have hm : (x:ℂ)+1≠0 := by
      intro he
      apply hxm
      have hh : (x:ℂ)=(-1:ℂ) := by linear_combination he
      exact_mod_cast hh
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) hm
  rw [hv] at hf
  have hz : (∏ k : Fin 4, (v-y k x))=0 := (mul_eq_zero.mp hf.symm).resolve_left hlead
  obtain ⟨k,hk,hkv⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨k,sub_eq_zero.mp hkv⟩

theorem sum_sheets_real {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x∈e.interval I) (hx0 : x≠0) (hx1 : x≠1) (hxm : x≠-1)
    (hxca : x≠d.ca) :
    ∑ k,y k x=((AlgebraicData.a2 P-AlgebraicData.b2 P:ℝ):ℂ)/((x:ℂ)-1)-
      ((2*AlgebraicData.a3 P+AlgebraicData.b1 P:ℝ):ℂ)/(x:ℂ) := by
  let z : ℂ := x
  have hz0 : z≠0 := by change (x:ℂ)≠0; exact_mod_cast hx0
  have hz1 : z-1≠0 := sub_ne_zero.mpr (by change (x:ℂ)≠1; exact_mod_cast hx1)
  have hzn1 : z+1≠0 := by
    intro he
    apply hxm
    have hh : z=(-1:ℂ) := by linear_combination he
    change (x:ℂ)=(-1:ℂ) at hh
    exact_mod_cast hh
  have hdeg := h.degree z hz0 (by change (x:ℂ)≠1; exact_mod_cast hx1) (by change (x:ℂ)≠-1; exact_mod_cast hxm)
  have hinj : Function.Injective (fun k : Fin 4 => y k (x:ℂ)) := by
    intro i j hij
    by_contra hne
    exact SheetFields.interval_ne h hy I hx hx0 hxca hne hij
  have hv := quartic_vieta_sum hdeg hinj (fun k => hy.quartic_real I hx hx0 k)
  have hc3 : (d.GPolynomial z).coeff 3 = -
      (((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)*z^3*(z-1)^2*(z+1)-
       ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)*z^2*(z-1)^3*(z+1)) := by
    simp only [AlgebraicData.GPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] <;> norm_num
  have hc4 : (d.GPolynomial z).coeff 4=z^3*(z-1)^3*(z+1) := by simp only [AlgebraicData.GPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] <;> norm_num
  rw [hc3,hc4] at hv
  have he : (z^3*(z-1)^3*(z+1))*
      (((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)/(z-1)-
        ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)/z)=
      ((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)*z^3*(z-1)^2*(z+1)-
        ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)*z^2*(z-1)^3*(z+1) := by
    field_simp [hz0,hz1]
    <;> ring
  apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hz0) (pow_ne_zero 3 hz1)) hzn1))
  rw [he]
  linear_combination hv

#print axioms boundary_root_eq_sheet
#print axioms sum_sheets_real
end CatalanCore.Uniform.Root.G239.Curve.LoopLabels
