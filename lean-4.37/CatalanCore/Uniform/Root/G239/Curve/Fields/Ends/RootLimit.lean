module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.RootBound

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Polynomial Finset Metric

theorem root_section_tendsto_zero {F : ℂ → ℂ[X]} {a : ℂ} {n : ℕ}
    (hcoeff : ∀ i < n + 1, ContinuousAt (fun z => (F z).coeff i) a)
    (hlead : (F a).coeff n ≠ 0) (hzero : ∀ i < n, (F a).coeff i = 0)
    (hdeg : ∀ᶠ z in 𝓝 a, (F z).natDegree = n) {l : Filter ℂ}
    (hl : Tendsto (fun z : ℂ => z) l (𝓝 a)) {f : ℂ → ℂ}
    (hf : ∀ᶠ z in l, (F z).IsRoot (f z)) : Tendsto f l (𝓝 0) := by
  obtain ⟨A,hA,hbound⟩ := polynomial_roots_locally_bounded hcoeff hlead hdeg
  let H : ℂ → ℝ := fun z => (∑ i ∈ range n, ‖(F z).coeff i‖ * A ^ i) / ‖(F z).coeff n‖
  have hsum (S : Finset ℕ) (hS : ∀ i ∈ S, i < n+1) :
      ContinuousAt (fun z => ∑ i ∈ S, ‖(F z).coeff i‖ * A ^ i) a := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℝ)) a)
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (((hcoeff i (hS i (Finset.mem_insert_self i S))).norm).mul continuousAt_const).fun_add
        (ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)))
  have hH : ContinuousAt H a :=
    (hsum (range n) (fun i hi => by have hh := mem_range.mp hi; omega)).div
      (hcoeff n (by omega)).norm (norm_ne_zero_iff.mpr hlead)
  have hHa : H a = 0 := by
    dsimp [H]
    rw [Finset.sum_eq_zero (fun i hi => by rw [hzero i (mem_range.mp hi),norm_zero,zero_mul]),zero_div]
  have htH : Tendsto H l (𝓝 0) := by simpa only [hHa,Function.comp_def] using hH.tendsto.comp hl
  have hne : ∀ᶠ z in 𝓝 a, (F z).coeff n ≠ 0 := (hcoeff n (by omega)).eventually (isOpen_ne.mem_nhds hlead)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : ∀ᶠ z in l, H z < ε ^ n := htH.eventually (Iio_mem_nhds (pow_pos hε n))
  filter_upwards [hl.eventually hbound,hl.eventually hdeg,hl.eventually hne,hf,hsmall] with z hb hd hn hz hsmall
  have hbz : ‖f z‖ ≤ A := hb (f z) hz
  have heval := hz
  rw [Polynomial.IsRoot.def,Polynomial.eval_eq_sum_range,hd,Finset.sum_range_succ] at heval
  have he : (F z).coeff n * f z ^ n = -(∑ i ∈ range n, (F z).coeff i * f z ^ i) := by linear_combination heval
  have hnorm : ‖f z‖ ^ n = ‖∑ i ∈ range n, (F z).coeff i * f z ^ i‖ / ‖(F z).coeff n‖ := by
    apply (eq_div_iff (norm_ne_zero_iff.mpr hn)).mpr
    have hh := congrArg norm he
    simpa only [norm_mul,norm_pow,norm_neg,mul_comm] using hh
  have hsumBound : ‖∑ i ∈ range n, (F z).coeff i * f z ^ i‖ ≤ ∑ i ∈ range n, ‖(F z).coeff i‖ * A ^ i := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbz i) (norm_nonneg _)
  have hpower : ‖f z‖ ^ n ≤ H z := by
    rw [hnorm]
    exact div_le_div_of_nonneg_right hsumBound (norm_nonneg _)
  rw [dist_zero_right]
  apply lt_of_not_ge
  intro hεf
  have hh := pow_le_pow_left₀ hε.le hεf n
  linarith

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
