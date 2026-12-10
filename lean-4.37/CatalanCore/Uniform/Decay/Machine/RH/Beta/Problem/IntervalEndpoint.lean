module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.JumpLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LogEndpoint

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set

theorem tendsto_mul_intervalCauchy {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {L : NNReal} (hL : LipschitzOnWith L f U)
    {a b : ℝ} (hle : a ≤ b) (hab : ∀ t ∈ Icc a b, (t : ℂ) ∈ U)
    {x : ℂ} (hx : x ∈ U) :
    Tendsto (fun z => (z - x) * intervalCauchy f a b z)
      (𝓝 x ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  let R : ℂ → ℂ := fun z => ∫ t in Icc a b, dslope f (t : ℂ) z
  have hR : ContinuousAt R x :=
    ((differentiableOn_integral_dslope hU hf hL hab).differentiableAt (hU.mem_nhds hx)).continuousAt
  have hzero : Tendsto (fun z : ℂ => z - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, id_eq] using (tendsto_id.sub tendsto_const_nhds :
      Tendsto (fun z : ℂ => z - x) (𝓝 x) (𝓝 (x - x)))
  have ht : Tendsto (fun z : ℂ => (z - x) * R z + f z *
      ((z - x) * Complex.log ((b : ℂ) - z) - (z - x) * Complex.log ((a : ℂ) - z)))
      (𝓝 x) (𝓝 0) := by
    simpa only [zero_mul, sub_zero, mul_zero, add_zero, sub_self] using
      (hzero.mul hR.tendsto).add ((hf x hx).continuousAt.tendsto.mul
        ((tendsto_sub_mul_log x b).sub (tendsto_sub_mul_log x a)))
  apply (ht.mono_left inf_le_left).congr'
  have him : ∀ᶠ z : ℂ in (𝓝 x ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  rw [intervalCauchy_decomposition hf hle hab hz, integral_real_sub_inv a b hz]
  dsimp only [R]
  ring

#print axioms tendsto_mul_intervalCauchy

end CatalanCore.Uniform.Decay.Machine.RH.Beta
