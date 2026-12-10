module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ResidueMatching
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FiniteResidues
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Polynomial CatalanMeasure.Parametric
open Fields.Sheets.Marked

noncomputable def rateFiniteCoefficients {P : Parameters} (d : AlgebraicData P) (b : Bool) (z : ℂ) : Fin 5 → ℂ :=
  fun i => (finitePolePolynomial d b z).coeff i.val

theorem rate_finite_quartic_eval {P : Parameters} (d : AlgebraicData P) (b : Bool) (z y : ℂ) :
    quarticValue (rateFiniteCoefficients d b z) y=(finitePolePolynomial d b z).eval y := by
  rw [Polynomial.eval_eq_sum_range' (p:=finitePolePolynomial d b z)
    (by have hh:=finite_pole_degree_le d b z; omega : (finitePolePolynomial d b z).natDegree<5) y]
  norm_num [quarticValue,rateFiniteCoefficients,Finset.sum_range_succ]
  <;> ring

theorem rate_match_finite_residue {T : Type*} {l : Filter T} {P : Parameters} (d : AlgebraicData P)
    (b : Bool) (z x y : T → ℂ) (c : ℂ) (hz : Tendsto z l (𝓝 (finitePole b)))
    (hx : Tendsto (fun t => (z t-finitePole b)*x t) l (𝓝 c))
    (hy : Tendsto (fun t => (z t-finitePole b)*y t) l (𝓝 c))
    (hsimple : (rateFiniteCoefficients d b (finitePole b)) 1+
      2*(rateFiniteCoefficients d b (finitePole b)) 2*c+
      3*(rateFiniteCoefficients d b (finitePole b)) 3*c^2+
      4*(rateFiniteCoefficients d b (finitePole b)) 4*c^3≠0)
    (hqx : ∀ᶠ t in l,d.G (x t) (z t)=0) (hqy : ∀ᶠ t in l,d.G (y t) (z t)=0)
    (hn : ∀ᶠ t in l,z t≠finitePole b) : x=ᶠ[l] y := by
  have he:=eventually_eq_of_simple_quartic_limit
    (fun t => rateFiniteCoefficients d b (z t)) (rateFiniteCoefficients d b (finitePole b))
    (fun t => (z t-finitePole b)*x t) (fun t => (z t-finitePole b)*y t) c
    (fun i => (finite_pole_coefficient_continuous d b i.val).continuousAt.tendsto.comp hz) hx hy hsimple
    (by filter_upwards [hqx] with t ht; rw [rate_finite_quartic_eval,finite_pole_rescaling,ht,mul_zero])
    (by filter_upwards [hqy] with t ht; rw [rate_finite_quartic_eval,finite_pole_rescaling,ht,mul_zero])
  filter_upwards [he,hn] with t ht hnt
  exact mul_left_cancel₀ (sub_ne_zero.mpr hnt) ht

#print axioms rate_match_finite_residue
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
