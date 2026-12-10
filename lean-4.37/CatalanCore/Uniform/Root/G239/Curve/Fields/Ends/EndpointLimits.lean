module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.PairLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set
open CatalanCore.Uniform.Decay.Machine.RH

theorem upper_le_punctured_real (e : ℝ) :
    𝓝[{z : ℂ | 0 < z.im}] (e : ℂ) ≤ 𝓝[≠] (e : ℂ) := by
  apply nhdsWithin_mono
  intro z hz
  change 0 < z.im at hz
  change z ≠ (e : ℂ)
  intro he
  have hh := congrArg Complex.im he
  simp only [Complex.ofReal_im] at hh
  linarith

theorem pair_upper_limits {f g A B : ℂ → ℂ} {e : ℝ}
    (hA : AnalyticAt ℂ A (e : ℂ)) (hB : AnalyticAt ℂ B (e : ℂ))
    (he : ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im →
      f z = A z + B z * (z-e) ^ (1/2 : ℂ) ∧ g z = A z - B z * (z-e) ^ (1/2 : ℂ)) :
    Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (A e)) ∧
    Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (A e)) := by
  have htA := hA.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ) ≤ 𝓝 (e : ℂ))
  have htB := hB.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ) ≤ 𝓝 (e : ℂ))
  have htRoot := (shifted_sqrt_tendsto_zero (e : ℂ)).mono_left
    (nhdsWithin_le_nhds : 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ) ≤ 𝓝 (e : ℂ))
  have htPlus := htA.add (htB.mul htRoot)
  have htMinus := htA.sub (htB.mul htRoot)
  simp only [mul_zero,add_zero,sub_zero] at htPlus htMinus
  constructor
  · apply htPlus.congr'
    filter_upwards [he.filter_mono (upper_le_punctured_real e),self_mem_nhdsWithin] with z hz him
    simpa only [Complex.sqrt,one_div] using (hz him.le).1.symm
  · apply htMinus.congr'
    filter_upwards [he.filter_mono (upper_le_punctured_real e),self_mem_nhdsWithin] with z hz him
    simpa only [Complex.sqrt,one_div] using (hz him.le).2.symm

theorem poleAt_zero_upper_limit {f : ℂ → ℂ} {e : ℝ} (hf : PoleAt 0 e f) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (e : ℂ) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (e : ℂ), f z = F z) ∧
      Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (F e)) := by
  obtain ⟨F,hF,he⟩ := hf
  have heq : f =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)] F := by
    filter_upwards [he.filter_mono (upper_le_punctured_real e),self_mem_nhdsWithin] with z hz him
    simpa only [Complex.ofReal_zero,zero_div,zero_add] using hz him.le
  exact ⟨F,hF,heq,(hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm⟩

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
