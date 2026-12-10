module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.Divide

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open Matrix Filter Topology Set Bornology

theorem row_zero_of_value_zero {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : IsRow p t k a v)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) (hzero : v ξ = 0) :
    ∀ z : ℂ, z.im ≠ 0 → v z = 0 := by
  have hd := unique_row hp hD (row_dslope_zero hv hξ hzero)
  intro z hz
  have he := sub_smul_dslope v ξ z
  rw [hd z hz, hzero, smul_zero, sub_zero] at he
  exact he.symm

theorem normalization_zero_of_value_zero {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : IsRow p t k a v)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) (hzero : v ξ = 0) : a = 0 := by
  have hall := row_zero_of_value_zero hp hD hv hξ hzero
  have hz : Tendsto (fun _ : ℂ => (0 : Fin 4 → ℂ))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 a) := by
    apply hv.infty.congr'
    have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
      simp only [eventually_inf_principal]
      exact Eventually.of_forall (fun z hz => hz)
    filter_upwards [him] with z hz
    rw [hall z hz]
    simp
  haveI := neBot_cobounded_offReal
  exact (tendsto_nhds_unique tendsto_const_nhds hz).symm

theorem solution_det_ne_zero {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) : (Y ξ).det ≠ 0 := by
  intro hdet
  obtain ⟨a,ha,hnull⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hv := isRow_rowCombination hY a
  have hzero : rowCombination a Y ξ = 0 := (rowCombination_eq_vecMul a Y ξ).trans hnull
  exact ha (normalization_zero_of_value_zero hp hD hv hξ hzero)

theorem inverse_row_of_row_value {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y)
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : IsRow p t k a v)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) {i : Fin 4} {b : ℂ} (he : v ξ = Pi.single i b) :
    a = b • (Y ξ)⁻¹.row i := by
  have hh := congrArg (fun w : Fin 4 → ℂ => w ᵥ* (Y ξ)⁻¹) (row_eq_combination hp hD hY hv hξ)
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (solution_det_ne_zero hp hD hY hξ)), Matrix.vecMul_one, he,
    Matrix.single_vecMul] at hh
  exact hh.symm

#print axioms solution_det_ne_zero
#print axioms inverse_row_of_row_value
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
