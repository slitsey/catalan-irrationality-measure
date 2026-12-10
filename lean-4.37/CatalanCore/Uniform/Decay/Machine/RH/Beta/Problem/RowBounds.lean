module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialRow
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BranchBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowNegativeBound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Metric

theorem norm_bound_of_offReal_tendsto {f : ℂ → ℂ} {c a : ℂ}
    (hf : Tendsto f (𝓝 c ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖f z‖ ≤ C := by
  refine ⟨‖a‖ + 1, by positivity, ?_⟩
  have hb : ∀ᶠ z in (𝓝 c ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), ‖f z‖ < ‖a‖ + 1 :=
    hf.norm.eventually (isOpen_Iio.eventually_mem (by linarith : ‖a‖ < ‖a‖ + 1))
  have hb' := hb.mono (fun _ h => h.le)
  simp only [eventually_inf_principal] at hb'
  filter_upwards [hb'] with z hz
  exact fun hi => hz hi

theorem rowCauchy_regular_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {c : ℂ} (hc : c = 0 ∨ c = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖rowCauchy p t k e z‖ ≤ C := by
  rcases hc with rfl | rfl
  · exact norm_bound_of_offReal_tendsto ((analyticAt_rowCauchy_real hp t k e he he'
      (by norm_num : |(0 : ℝ)| < 1)).continuousAt.tendsto.mono_left inf_le_left)
  · exact norm_bound_of_offReal_tendsto (tendsto_rowCauchy_one hp t k e he he')

theorem finite_sum_offReal_bound {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ} (x : ι → ℂ) {c : ℂ}
    (hf : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖f i z‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖∑ i, x i * f i z‖ ≤ C := by
  classical
  choose C hC hbound using hf
  refine ⟨∑ i, ‖x i‖ * C i, Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hC i)), ?_⟩
  have hall := eventually_all.mpr hbound
  filter_upwards [hall] with z hz
  intro hi
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _)

theorem polynomialCauchy_regular_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) {c : ℂ} (hc : c = 0 ∨ c = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖polynomialCauchy t k x z‖ ≤ C :=
  finite_sum_offReal_bound x (fun r => rowCauchy_regular_endpoint_bound hp t k ((r : ℤ) - p.g)
    (by omega) (by have hr := r.isLt; omega) hc)

theorem polynomialLast_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) {c : ℂ} (hc : ‖c‖ < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖polynomialLast t k x z‖ ≤ C := by
  apply finite_sum_offReal_bound x
  intro r
  obtain ⟨C, hC⟩ := columnCauchy_local_bound hp t k ((r : ℤ) - p.g) (by omega)
    (by have hr := r.isLt; omega)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have hb : ∀ᶠ z : ℂ in 𝓝 c, ‖z‖ < 3 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem hc)
  filter_upwards [hb] with z hz
  exact fun hi => (hC z hi hz).trans (le_max_left _ _)

theorem polynomialRow_regular_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) {c : ℂ} (hc : c = 0 ∨ c = 1) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 c, z.im ≠ 0 → ‖polynomialRow t k x z‖ ≤ C := by
  obtain ⟨A, hA0, hA⟩ := polynomial_branches_bound (branchPolynomial x)
  obtain ⟨B, hB0, hB⟩ := polynomialCauchy_regular_endpoint_bound hp t k x hc
  have hcn : ‖c‖ < 3 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨C, hC0, hC⟩ := polynomialLast_endpoint_bound hp t k x hcn
  refine ⟨A + B + C, ?_⟩
  have hb : ∀ᶠ z : ℂ in 𝓝 c, ‖z‖ < 3 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem hcn)
  filter_upwards [hb, hB, hC] with z hz hBz hCz
  intro hi
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A + B + C)).mpr
  intro i
  fin_cases i
  · exact (hA z hz.le).2.trans (by linarith)
  · exact (hA z hz.le).1.trans (by linarith)
  · exact (hBz hi).trans (by linarith)
  · exact (hCz hi).trans (by linarith)

theorem polynomialCauchy_negative_endpoint_bound {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) : ∃ C : ℝ, ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 →
      ‖polynomialCauchy t k x z‖ ≤ C * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
  classical
  choose C hC using (fun r : Fin p.n => rowCauchy_negative_endpoint_bound hp t k ((r : ℤ) - p.g)
    (by omega) (by have hr := r.isLt; omega))
  refine ⟨∑ r, ‖x r‖ * C r, ?_⟩
  have hall := eventually_all.mpr hC
  filter_upwards [hall] with z hz
  intro hi
  unfold polynomialCauchy
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz r hi) (norm_nonneg _)

#print axioms polynomialRow_regular_endpoint_bound
#print axioms polynomialCauchy_negative_endpoint_bound

end CatalanCore.Uniform.Decay.Machine.RH.Beta
