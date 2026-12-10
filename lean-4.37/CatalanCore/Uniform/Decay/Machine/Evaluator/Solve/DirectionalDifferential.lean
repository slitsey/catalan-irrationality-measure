module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.DirectionalValues
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.IntegrandDifferential

@[expose] public section
set_option maxHeartbeats 400000

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals.Coefficients Set Filter
open scoped Topology

namespace CoefficientSlot

 theorem branch_square {n : ℕ} (S : CoefficientSlot n) {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : S.descriptor.IsBranch (S.map x) y) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    (Lowner.Integrals.Coefficients.normalizer S.normalizer*y t)^2=S.block .radicand x t := by
  have h := (hy.2.1 t ht).1
  rw [CoefficientSlot.descriptor,descriptor_poly] at h
  change Lowner.Integrals.Coefficients.normalizer S.normalizer^2*(y t)^2-S.block .radicand x t=0 at h
  linear_combination h

 theorem branch_den_ne {n : ℕ} (S : CoefficientSlot n) {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : S.descriptor.IsBranch (S.map x) y) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    S.block .denominator x t*(Lowner.Integrals.Coefficients.normalizer S.normalizer*y t)≠0 := by
  have h := (hy.2.1 t ht).2.2
  rw [CoefficientSlot.descriptor,descriptor_den] at h
  intro hz
  apply h
  change (S.amplitude : ℂ)*S.block .denominator x t*Lowner.Integrals.Coefficients.normalizer S.normalizer*y t=0
  calc
    _ = (S.amplitude : ℂ)*(S.block .denominator x t*(Lowner.Integrals.Coefficients.normalizer S.normalizer*y t)) := by ring
    _ = 0 := by rw [hz,mul_zero]

 theorem physicalIntegrand_eq {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ)
    (hd : S.block .denominator x t*(Lowner.Integrals.Coefficients.normalizer S.normalizer*Y x t)≠0) :
    S.physicalIntegrand Y x t=S.block .numerator x t/
      (S.block .denominator x t*(Lowner.Integrals.Coefficients.normalizer S.normalizer*Y x t)) := by
  have hK : (S.amplitude : ℂ)≠0 := by exact_mod_cast S.amplitude_pos.ne'
  unfold physicalIntegrand CoefficientSlot.descriptor
  rw [descriptor_integrand]
  change (S.amplitude : ℂ)*(S.block .numerator x t/
    ((S.amplitude : ℂ)*S.block .denominator x t*Lowner.Integrals.Coefficients.normalizer S.normalizer*Y x t)) = _
  have hd' : (S.amplitude : ℂ)*S.block .denominator x t*Lowner.Integrals.Coefficients.normalizer S.normalizer*Y x t≠0 := by
    convert mul_ne_zero hK hd using 1 <;> ring
  field_simp

 theorem directional_isBranch {n : ℕ} (S : CoefficientSlot n) (j : Fin n)
    {x : Fin n → ℝ} {y : ℝ → ℂ} (hy : S.descriptor.IsBranch (S.map x) y) :
    (S.directional j).descriptor.IsBranch ((S.directional j).map x) y := by
  have hp : ∀ t,polyVal (S.directional j).descriptor.P ((S.directional j).map x) t =
      polyVal S.descriptor.P (S.map x) t := by
    intro t
    funext u
    rw [CoefficientSlot.descriptor,descriptor_poly,CoefficientSlot.descriptor,descriptor_poly]
    change Lowner.Integrals.Coefficients.normalizer S.normalizer^2*u^2-(S.directional j).block .radicand x t=
      Lowner.Integrals.Coefficients.normalizer S.normalizer^2*u^2-S.block .radicand x t
    rw [directional_radicand]
  refine ⟨hy.1,?_,?_⟩
  · intro t ht
    have hd := S.branch_den_ne hy ht
    have hD := (mul_ne_zero_iff.mp hd).1
    have hZ := (mul_ne_zero_iff.mp hd).2
    have hR : S.block .radicand x t≠0 := by rw [← S.branch_square hy ht]; exact pow_ne_zero 2 hZ
    refine ⟨by rw [hp]; exact (hy.2.1 t ht).1,?_,?_⟩
    · rw [hp]; exact (hy.2.1 t ht).2.1
    · rw [CoefficientSlot.descriptor,descriptor_den]
      change ((S.directional j).amplitude : ℂ)*(S.directional j).block .denominator x t*
        Lowner.Integrals.Coefficients.normalizer S.normalizer*y t≠0
      rw [directional_denominator]
      have hK : ((S.directional j).amplitude : ℂ)≠0 := by exact_mod_cast (S.directional j).amplitude_pos.ne'
      have hp0 : ((S.directional j).amplitude : ℂ)*(2*S.block .denominator x t^2*S.block .radicand x t)*
          (Lowner.Integrals.Coefficients.normalizer S.normalizer*y t)≠0 :=
        mul_ne_zero (mul_ne_zero hK (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ)≠0) (pow_ne_zero 2 hD)) hR)) hZ
      convert hp0 using 1 <;> ring
  · intro u hu hne
    rw [hp] at hu
    exact hy.2.2 u hu hne

noncomputable def physicalDifferential {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) (t : ℝ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  fderiv ℝ (fun u => S.physicalIntegrand Y u t) x

/-- The coefficient-direction kernel is the true differential column along the root unknowns. -/
theorem physical_hasFDerivAt_columns {n : ℕ} (S : CoefficientSlot n)
    (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1)
    (hy : ∀ᶠ u in 𝓝 x,S.descriptor.IsBranch (S.map u) (Y u)) :
    HasFDerivAt (fun u => S.physicalIntegrand Y u t) (S.physicalDifferential Y x t) x ∧
    ∀ j, S.physicalDifferential Y x t (Pi.single j 1)=(S.directional j).physicalIntegrand Y x t := by
  let Z := fun u => Lowner.Integrals.Coefficients.normalizer S.normalizer*Y u t
  have hY := (S.branch_contDiffAt Y x ht hy).differentiableAt (by norm_num)
  have hyx : DifferentiableAt ℝ (fun u => Y u t) x :=
    DifferentiableAt.comp (f := fun u : Fin n → ℝ => (u,t)) x hY
      (differentiableAt_id.prodMk (differentiableAt_const t))
  let Z' := Lowner.Integrals.Coefficients.normalizer S.normalizer • fderiv ℝ (fun u => Y u t) x
  have hZ : HasFDerivAt Z Z' x := hyx.hasFDerivAt.const_mul _
  have hB := S.block_hasFDerivAt .numerator x t
  have hD := S.block_hasFDerivAt .denominator x t
  have hd := S.branch_den_ne hy.self_of_nhds ht
  have hD0 := (mul_ne_zero_iff.mp hd).1
  have hZ0 : Z x≠0 := (mul_ne_zero_iff.mp hd).2
  have hR0 : S.block .radicand x t≠0 := by rw [← S.branch_square hy.self_of_nhds ht]; exact pow_ne_zero 2 hZ0
  have hquot := complex_hasFDerivAt_div hB (hD.mul hZ) hd
  have he : (fun u => S.physicalIntegrand Y u t) =ᶠ[𝓝 x]
      (fun u => S.block .numerator u t/(S.block .denominator u t*Z u)) := by
    filter_upwards [hy] with u hu
    exact S.physicalIntegrand_eq Y u t (S.branch_den_ne hu ht)
  have hF := hquot.congr_of_eventuallyEq he
  refine ⟨hF.differentiableAt.hasFDerivAt,fun j => ?_⟩
  have hsquare : (fun u => Z u*Z u) =ᶠ[𝓝 x] (fun u => S.block .radicand u t) := by
    filter_upwards [hy] with u hu
    simpa only [← pow_two] using S.branch_square hu ht
  have hEq := (hZ.mul hZ).unique ((S.block_hasFDerivAt .radicand x t).congr_of_eventuallyEq hsquare)
  have hcol := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℂ => L (Pi.single j 1)) hEq
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    block_differential_column] at hcol
  have hzc : Z' (Pi.single j 1)=S.blockDirection .radicand x j t/(2*Z x) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hZ0)).2
    linear_combination hcol
  have hdd := (S.directional j).branch_den_ne (S.directional_isBranch j hy.self_of_nhds) ht
  rw [show S.physicalDifferential Y x t = _ from hF.fderiv]
  rw [(S.directional j).physicalIntegrand_eq Y x t hdd,directional_numerator,directional_denominator]
  change _ = _/(2*S.block .denominator x t^2*S.block .radicand x t*Z x)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,block_differential_column,hzc]
  rw [← S.branch_square hy.self_of_nhds ht]
  change _ = _/(2*S.block .denominator x t^2*(Z x)^2*Z x)
  dsimp only [Pi.mul_apply,Z]
  field_simp
  ring

end CoefficientSlot

#print axioms CoefficientSlot.directional_isBranch
#print axioms CoefficientSlot.physical_hasFDerivAt_columns

end CatalanCore.Uniform.Decay.Machine.SolveAux
