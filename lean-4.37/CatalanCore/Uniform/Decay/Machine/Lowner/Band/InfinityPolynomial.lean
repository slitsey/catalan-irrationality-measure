module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.SquareExtension
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Infinity
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem projectionScaled_analytic (d : Data) : AnalyticAt ℂ (projectionScaled d.ξ d.η) 0 := by
  unfold projectionScaled
  fun_prop

theorem projectionScaled_zero (d : Data) : projectionScaled d.ξ d.η 0 = -((d.η/2 : ℝ) : ℂ) := by
  simp [projectionScaled]

theorem projectionScaled_zero_ne (d : Data) (hη : 0 < d.η) : projectionScaled d.ξ d.η 0 ≠ 0 := by
  rw [projectionScaled_zero]
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hη)))

noncomputable def polynomialInfinity (d : Data) (p : Polynomial ℝ) (n : ℕ) (u : ℂ) : ℂ :=
  (projectionScaled d.ξ d.η u)^n * CoverAux.eval (p.reflect n) (u/projectionScaled d.ξ d.η u)

theorem polynomialInfinity_analytic (d : Data) (hη : 0 < d.η) (p : Polynomial ℝ) (n : ℕ) :
    AnalyticAt ℂ (polynomialInfinity d p n) 0 := by
  have hB := projectionScaled_analytic d
  have hP : AnalyticAt ℂ (fun z => CoverAux.eval (p.reflect n) z)
      ((0 : ℂ)/projectionScaled d.ξ d.η 0) :=
    (Polynomial.differentiable ((p.reflect n).map (algebraMap ℝ ℂ))).analyticAt _
  exact (hB.pow n).mul (AnalyticAt.comp (f := fun u : ℂ => u/projectionScaled d.ξ d.η u)
    hP (analyticAt_id.div hB (projectionScaled_zero_ne d hη)))

theorem polynomialInfinity_zero (d : Data) (p : Polynomial ℝ) (n : ℕ) :
    polynomialInfinity d p n 0 = (projectionScaled d.ξ d.η 0)^n*(p.coeff n : ℂ) := by
  simp only [polynomialInfinity,zero_div,CoverAux.eval]
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,Polynomial.coeff_reflect,
    Polynomial.revAt_zero]
  rfl

theorem polynomialInfinity_zero_ne (d : Data) (hη : 0 < d.η) (p : Polynomial ℝ) (n : ℕ)
    (hp : p.coeff n ≠ 0) : polynomialInfinity d p n 0 ≠ 0 := by
  rw [polynomialInfinity_zero]
  exact mul_ne_zero (pow_ne_zero n (projectionScaled_zero_ne d hη)) (Complex.ofReal_ne_zero.mpr hp)

theorem polynomialInfinity_eq (d : Data) (hη : 0 < d.η) (p : Polynomial ℝ) (n : ℕ)
    (hp : p.natDegree ≤ n) {u : ℂ} (hu : u ∈ upper) :
    polynomialInfinity d p n u = u^n*CoverAux.eval p (d.z (deck u)) := by
  have hu0 := upper_ne_zero hu
  let z := d.z u
  have hz0 : z ≠ 0 := upper_ne_zero (projection_mem_upper d.ξ hη hu)
  letI : Invertible z := invertibleOfNonzero hz0
  have hB : projectionScaled d.ξ d.η u = u*z := projectionScaled_eq d.ξ d.η hu0
  have ht : u/projectionScaled d.ξ d.η u = z⁻¹ := by rw [hB]; field_simp
  have hrev : CoverAux.eval (p.reflect n) z⁻¹*z^n = CoverAux.eval p z := by
    simpa only [CoverAux.eval,Polynomial.eval_map,invOf_eq_inv] using
      Polynomial.eval₂_reflect_mul_pow (algebraMap ℝ ℂ) z n p hp
  rw [polynomialInfinity,ht,hB,Data.z_deck]
  calc
    (u*z)^n*CoverAux.eval (p.reflect n) z⁻¹ = u^n*(CoverAux.eval (p.reflect n) z⁻¹*z^n) := by ring
    _ = u^n*CoverAux.eval p z := by rw [hrev]

noncomputable def discriminantPolynomial (d : Data) : Polynomial ℝ := d.N^2-d.E

/-- Finite coefficient matching at infinity. The even difference of degrees
allows any additional cancellation beyond the required quadratic phase decay. -/
structure InfinityMatching (d : Data) (n q : ℕ) : Prop where
  q_two : 2 ≤ q
  q_le : q ≤ n
  N_degree : d.N.natDegree ≤ n
  E_degree : d.E.natDegree ≤ 2*n
  D_degree : (discriminantPolynomial d).natDegree ≤ 2*(n-q)
  N_top : d.N.coeff n ≠ 0
  E_top : d.E.coeff (2*n) ≠ 0
  D_top : (discriminantPolynomial d).coeff (2*(n-q)) ≠ 0

theorem polynomialInfinity_characteristic (d : Data) (hη : 0 < d.η) {n q : ℕ}
    (hm : InfinityMatching d n q) :
    (fun u => (polynomialInfinity d d.N n u)^2-polynomialInfinity d d.E (2*n) u) =ᶠ[𝓝 (0 : ℂ)]
      (fun u => (u^q)^2*polynomialInfinity d (discriminantPolynomial d) (2*(n-q)) u) := by
  apply analytic_upper_germ_eq
    ((polynomialInfinity_analytic d hη d.N n).pow 2 |>.sub (polynomialInfinity_analytic d hη d.E (2*n)))
    (((analyticAt_id.pow q).pow 2).mul (polynomialInfinity_analytic d hη _ _))
  filter_upwards [self_mem_nhdsWithin] with u hu
  change (polynomialInfinity d d.N n u)^2-polynomialInfinity d d.E (2*n) u =
    (u^q)^2*polynomialInfinity d (discriminantPolynomial d) (2*(n-q)) u
  rw [polynomialInfinity_eq d hη _ _ hm.N_degree hu,polynomialInfinity_eq d hη _ _ hm.E_degree hu,
    polynomialInfinity_eq d hη _ _ hm.D_degree hu]
  simp only [discriminantPolynomial,CoverAux.eval_sub,CoverAux.eval_pow]
  have hpow : (u^q)^2*u^(2*(n-q)) = u^(2*n) := by
    rw [← pow_mul,← pow_add]
    congr 1
    have := hm.q_le
    omega
  rw [mul_pow]
  have hpowN : (u^n)^2 = u^(2*n) := by rw [← pow_mul,Nat.mul_comm]
  rw [hpowN]
  calc
    _ = u^(2*n)*(CoverAux.eval d.N (d.z (deck u))^2-CoverAux.eval d.E (d.z (deck u))) := by ring
    _ = _ := by rw [← hpow]; ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
