module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.PolynomialLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Polynomial Finset

theorem factorization_of_four_roots (p : ℂ[X]) (hd : p.natDegree = 4) (r : Fin 4 → ℂ)
    (hi : Function.Injective r) (hr : ∀ i, p.IsRoot (r i)) :
    p = C (p.coeff 4)*∏ i : Fin 4, (X-C (r i)) := by
  have hdiv : (∏ i : Fin 4, (X-C (r i))) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi' j hj' hij
      exact pairwise_coprime_X_sub_C hi hij
    · intro i hi
      exact dvd_iff_isRoot.mpr (hr i)
  have hh := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C r Finset.univ) hdiv (by simpa [hd])
  rw [← coeff_natDegree,hd] at hh
  exact hh

theorem polynomial_limit_factorization {F : ℂ → ℂ[X]} {a : ℂ}
    (hcoeff : ∀ i < 5, ContinuousAt (fun z => (F z).coeff i) a)
    (hdeg : ∀ᶠ z in 𝓝 a, (F z).natDegree = 4) {l : Filter ℂ} [NeBot l]
    (ha : Tendsto (fun z : ℂ => z) l (𝓝 a)) (r : Fin 4 → ℂ → ℂ) (v : Fin 4 → ℂ)
    (hi : ∀ᶠ z in l, Function.Injective (fun i => r i z))
    (hr : ∀ i, ∀ᶠ z in l, (F z).IsRoot (r i z))
    (hv : ∀ i, Tendsto (r i) l (𝓝 (v i))) :
    F a = C ((F a).coeff 4)*∏ i : Fin 4, (X-C (v i)) := by
  apply Polynomial.funext
  intro w
  have hd0 : (F a).natDegree = 4 := mem_of_mem_nhds hdeg
  have hev0 := Polynomial.eval_eq_sum_range' (p := F a) (by omega : (F a).natDegree < 5) w
  have hsum : Tendsto (fun z => ∑ i ∈ range 5, (F z).coeff i*w^i) l
      (𝓝 (∑ i ∈ range 5, (F a).coeff i*w^i)) := by
    apply tendsto_finsetSum
    intro i hi
    exact ((hcoeff i (mem_range.mp hi)).tendsto.comp ha).mul tendsto_const_nhds
  rw [← hev0] at hsum
  have hleft : Tendsto (fun z => (F z).eval w) l (𝓝 ((F a).eval w)) := by
    apply hsum.congr'
    filter_upwards [ha.eventually hdeg] with z hz
    exact (Polynomial.eval_eq_sum_range' (p := F z) (by omega : (F z).natDegree < 5) w).symm
  have hprod : Tendsto (fun z => ∏ i : Fin 4, (w-r i z)) l (𝓝 (∏ i : Fin 4, (w-v i))) := by
    exact tendsto_finsetProd _ (fun i hi => tendsto_const_nhds.sub (hv i))
  have hright := ((hcoeff 4 (by norm_num)).tendsto.comp ha).mul hprod
  have he : (fun z => (F z).eval w) =ᶠ[l] (fun z => (F z).coeff 4*∏ i : Fin 4, (w-r i z)) := by
    filter_upwards [ha.eventually hdeg,hi,eventually_all.mpr hr] with z hd hi hr
    have hh := congrArg (Polynomial.eval w) (factorization_of_four_roots (F z) hd (fun i => r i z) hi hr)
    simpa only [eval_mul,eval_C,eval_prod,eval_sub,eval_X] using hh
  simpa only [eval_mul,eval_C,eval_prod,eval_sub,eval_X] using tendsto_nhds_unique hleft (hright.congr' he.symm)
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
