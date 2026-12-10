module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Bornology Asymptotics Polynomial

theorem polynomial_natDegree_lt_of_isLittleO_pow {P : Polynomial ℂ} {n : ℕ}
    (hn : 0 < n) (hdeg : P.natDegree ≤ n) (hsmall : P.eval =o[cobounded ℂ] (fun z => z ^ n)) :
    P.natDegree < n := by
  by_contra hnot
  have heq : P.natDegree = n := le_antisymm hdeg (le_of_not_gt hnot)
  have hP : P ≠ 0 := by intro hp; simp only [hp, natDegree_zero] at heq; omega
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hne : ∀ᶠ z : ℂ in cobounded ℂ, P.leadingCoeff * z ^ n ≠ 0 := by
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    exact mul_ne_zero hlc (pow_ne_zero _ hz)
  have he : P.eval ~[cobounded ℂ] (fun z => P.leadingCoeff * z ^ n) := by
    simpa only [heq] using (Polynomial.isEquivalent_cobounded_leading_monomial (P := P))
  have ht := (isEquivalent_iff_tendsto_one hne).mp he
  have ht' : Tendsto (fun z : ℂ => P.eval z / z ^ n) (cobounded ℂ) (𝓝 P.leadingCoeff) := by
    have hm := ht.mul_const P.leadingCoeff
    simp only [one_mul] at hm
    apply hm.congr'
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    dsimp only [Pi.div_apply]
    field_simp [hlc, pow_ne_zero n hz]
    <;> ring
  exact hlc (tendsto_nhds_unique ht' hsmall.tendsto_div_nhds_zero)

#print axioms polynomial_natDegree_lt_of_isLittleO_pow

end CatalanCore.Uniform.Decay.Machine.RH.Beta
