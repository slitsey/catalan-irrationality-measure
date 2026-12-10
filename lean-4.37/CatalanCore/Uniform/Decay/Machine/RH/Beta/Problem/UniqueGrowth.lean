module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.UniqueScalar
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.DenseBound
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialGrowth

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Bornology Asymptotics Polynomial

theorem IsRow.tendsto_first_zero {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) : Tendsto (fun z => v z 0 / z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  simpa using (tendsto_pi_nhds.mp hv.infty) (0 : Fin 4)

theorem IsRow.tendsto_second_zero {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) : Tendsto (fun z => v z 1 / z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  simpa using (tendsto_pi_nhds.mp hv.infty) (1 : Fin 4)

theorem IsRow.tendsto_sum_scaled_zero {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) (hn : 1 ≤ p.n) :
    Tendsto (fun z => (v z 0 + v z 1) / z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hb : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), ‖(z ^ (p.n - 1))⁻¹‖ ≤ 1 := by
    filter_upwards [(tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))).filter_mono inf_le_left] with z hz
    rw [norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)
  have ht := tendsto_mul_zero_of_norm_bound hv.tendsto_second_zero hb
  have hsum := hv.tendsto_first_zero.add ht
  simp only [add_zero] at hsum
  apply hsum.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro he; apply hz; simp [he]
  have hn' : p.n = (p.n - 1) + 1 := by omega
  have hpow : z ^ p.n = z ^ (p.n - 1) * z := by
    simpa only [← hn'] using pow_succ z (p.n - 1)
  rw [hpow]
  field_simp [hz0]
  <;> ring

theorem IsRow.first_sum_polynomial {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) (hn : 1 ≤ p.n) :
    ∃ P : Polynomial ℂ, P.natDegree < p.n ∧
      ∀ z : ℂ, z.im ≠ 0 → P.eval z = v z 0 + v z 1 := by
  let E : ℂ → ℂ := extendFrom {z : ℂ | z.im ≠ 0} (fun z => v z 0 + v z 1)
  have hE : Differentiable ℂ E := hv.first_sum_extension_differentiable
  have hratio : Tendsto (fun z => E z / z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    apply (hv.tendsto_sum_scaled_zero hn).congr'
    have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
      simp only [eventually_inf_principal]
      exact Eventually.of_forall (fun z hz => hz)
    filter_upwards [him] with z hz
    rw [show E z = v z 0 + v z 1 from extendFrom_offReal_eq hv.first_sum_holo hz]
  have hsmall : E =o[cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}] (fun z => z ^ p.n) := by
    apply (isLittleO_iff_tendsto' ?_).mpr hratio
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz he => False.elim ((pow_ne_zero p.n (by
      intro hz0; apply hz; simp [hz0])) he))
  have hsmall' := isLittleO_cobounded_of_offReal hE.continuous (by fun_prop) hsmall
  obtain ⟨P, hPdeg, hP⟩ := hE.exists_eq_polynomial_eval_of_isBigO_pow hsmall'.isBigO
  have hPsmall : P.eval =o[cobounded ℂ] (fun z => z ^ p.n) := by rwa [hP] at hsmall'
  refine ⟨P, polynomial_natDegree_lt_of_isLittleO_pow (by omega) hPdeg hPsmall, ?_⟩
  intro z hz
  have hpz := congrFun hP z
  exact hpz.symm.trans (extendFrom_offReal_eq hv.first_sum_holo hz)

#print axioms IsRow.first_sum_polynomial

end CatalanCore.Uniform.Decay.Machine.RH.Beta
