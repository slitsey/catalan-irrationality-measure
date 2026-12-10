module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.NegativeLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex
open CatalanCore.Uniform.Root.G239.Curve.EndsProof

theorem positive_sqrt_real_tendsto_zero {f A B : ℂ → ℂ} {a : ℝ}
    (hA : AnalyticAt ℂ A (a : ℂ)) (hB : ContinuousAt B (a : ℂ))
    (hA0 : A a=0) (hBr : 0 < (B a).re)
    (he : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im → f z=A z+B z*(z-a)^(1/2 : ℂ)) :
    Tendsto (fun x : ℝ => (f x).re) (𝓝[Set.Ioi a] a) (𝓝[Set.Ioi 0] 0) := by
  have hc : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[Set.Ioi a] a) (𝓝 (a : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcp : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[Set.Ioi a] a) (𝓝[≠] (a : ℂ)) := by
    apply tendsto_inf.mpr
    refine ⟨hc,tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_injective.ne (ne_of_gt hx)
  have hform : ∀ᶠ x : ℝ in 𝓝[Set.Ioi a] a, f x=A x+B x*Complex.sqrt ((x : ℂ)-a) := by
    filter_upwards [hcp.eventually he] with x hx
    simpa only [Complex.sqrt,one_div] using hx (by simp)
  have hroot : Tendsto (fun x : ℝ => Complex.sqrt ((x : ℂ)-a)) (𝓝[Set.Ioi a] a) (𝓝 0) := by
    simpa only [Function.comp_def] using (shifted_sqrt_tendsto_zero (a : ℂ)).comp hc
  have hzero : Tendsto (fun x : ℝ => f x) (𝓝[Set.Ioi a] a) (𝓝 0) := by
    have ht := (hA.continuousAt.tendsto.comp hc).add ((hB.tendsto.comp hc).mul hroot)
    simp only [hA0,mul_zero,add_zero] at ht
    exact ht.congr' (hform.mono (fun x hx => hx.symm))
  have hquot : Tendsto (fun x : ℝ => A x*(Complex.sqrt ((x : ℂ)-a))⁻¹)
      (𝓝[Set.Ioi a] a) (𝓝 0) := by
    have ht := (vanishing_div_sqrt_tendsto_zero hA.differentiableAt hA0).comp hcp
    apply ht.congr'
    exact Eventually.of_forall (fun x => by
      simp only [Function.comp_def]
      rw [show (-1/2 : ℂ)=-(2⁻¹ : ℂ) by norm_num,Complex.cpow_neg]
      rfl)
  have hratio : Tendsto (fun x : ℝ => (A x*(Complex.sqrt ((x : ℂ)-a))⁻¹+B x).re)
      (𝓝[Set.Ioi a] a) (𝓝 (B a).re) := by
    have ht := hquot.add (hB.tendsto.comp hc)
    simp only [zero_add] at ht
    exact Complex.continuous_re.continuousAt.tendsto.comp ht
  have hp : ∀ᶠ x : ℝ in 𝓝[Set.Ioi a] a, 0 < (f x).re := by
    filter_upwards [hratio.eventually (isOpen_Ioi.mem_nhds hBr),hform,self_mem_nhdsWithin] with x hxR hxF hxa
    have ht := halfPower_positive (sub_pos.mpr hxa)
    have ht' : (Complex.sqrt ((x : ℂ)-a)).im=0 ∧ 0 < (Complex.sqrt ((x : ℂ)-a)).re := by
      simpa only [Complex.sqrt,one_div,Complex.ofReal_sub] using ht
    have htn : Complex.sqrt ((x : ℂ)-a) ≠ 0 := by intro hz; simpa [hz] using ht'.2
    have heq : f x=(A x*(Complex.sqrt ((x : ℂ)-a))⁻¹+B x)*Complex.sqrt ((x : ℂ)-a) := by
      rw [hxF]
      field_simp [htn] <;> ring
    rw [heq,Complex.mul_re,ht'.1,mul_zero,sub_zero]
    exact mul_pos hxR ht'.2
  apply tendsto_inf.mpr
  exact ⟨by simpa only [Complex.zero_re,Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hzero,
    tendsto_principal.mpr hp⟩

#print axioms positive_sqrt_real_tendsto_zero
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked