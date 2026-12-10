module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Factorization
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem quartic_factorization_at_limit {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {a : ℝ} (V : Fin 4 → ℂ)
    (hv : ∀ k, Tendsto (y k) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (V k))) (w : ℂ) :
    d.G w a = ((a : ℂ) ^ 3 * (a - 1) ^ 3 * (a + 1)) * ∏ k : Fin 4, (w - V k) := by
  haveI := upperReal_neBot a
  have hprod (S : Finset (Fin 4)) :
      Tendsto (fun z : ℂ => ∏ k ∈ S, (w - y k z)) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ))
        (𝓝 (∏ k ∈ S, (w - V k))) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) _ (𝓝 1))
    | @insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      exact (tendsto_const_nhds.sub (hv i)).mul ih
  have hlead : Continuous (fun z : ℂ => z ^ 3 * (z - 1) ^ 3 * (z + 1)) := by fun_prop
  have hright := ((hlead.tendsto (a : ℂ)).mono_left nhdsWithin_le_nhds).mul (hprod Finset.univ)
  have hleft : Tendsto (fun z : ℂ => d.G w z) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (d.G w a)) :=
    ((d.continuous_G.comp (continuous_const.prodMk continuous_id)).tendsto (a : ℂ)).mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ z : ℂ in 𝓝 (a : ℂ), z.im < d.w.im :=
    Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds (by simpa using h.w_im))
  have heq : (fun z : ℂ => d.G w z) =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)]
      (fun z => (z ^ 3 * (z - 1) ^ 3 * (z + 1)) * ∏ k : Fin 4, (w - y k z)) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz him
    have hh := congrArg (Polynomial.eval w) (upper_quartic_factorization h hy him hz)
    simpa only [AlgebraicData.G,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
      Polynomial.eval_sub,Polynomial.eval_X] using hh
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
