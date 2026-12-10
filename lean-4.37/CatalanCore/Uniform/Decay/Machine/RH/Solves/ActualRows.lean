module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.TrueTransitions
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelSystem
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.InfinityExtension
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Local exactness supplies holomorphic quotients of every physical row. -/
theorem Charts.row_quotients {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {n : ℕ} (hn : ∀ i, (X.chart i).start ≤ n)
    {t k : ℂ} (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ Real.exp (-δ * n)) (o : Offset P)
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : Beta.IsRow (Beta.tuple P n o) t k a v)
    (Q : Transition X.cover 4)
    (hQ : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      Q.Q i j z = (X.chart i).F n t k o z * ((X.chart j).F n t k o z)⁻¹) :
    ∃ h : Fin X.count → ℂ → Fin 4 → ℂ,
      (∀ i, DifferentiableOn ℂ (h i) (X.cover.U i)) ∧
      (∀ i, ∀ z ∈ X.cover.U i, z.im ≠ 0 → h i z = v z ᵥ* ((X.chart i).F n t k o z)⁻¹) ∧
      (∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, h i z ᵥ* Q.Q i j z = h j z) := by
  classical
  have hex : ∀ i, ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h (X.cover.U i) ∧
      ∀ z ∈ X.cover.U i, z.im ≠ 0 → h z = v z ᵥ* ((X.chart i).F n t k o z)⁻¹ := by
    intro i
    exact (X.chart i).exact n (hn i) t ht k hk (X.cover.U i) (X.cover.isOpen i)
      (X.U_subset_large i) o v (rowOn_of_isRow hv)
  choose h hh he using hex
  refine ⟨h, hh, he, ?_⟩
  intro i j
  have hci := (hh i).continuousOn.mono (show X.cover.U i ∩ X.cover.U j ⊆ X.cover.U i from inter_subset_left)
  have hcj := (hh j).continuousOn.mono (show X.cover.U i ∩ X.cover.U j ⊆ X.cover.U j from inter_subset_right)
  apply eqOn_of_nonreal ((X.cover.isOpen i).inter (X.cover.isOpen j))
    ((continuous_fst.matrix_vecMul continuous_snd).comp_continuousOn
      (hci.prodMk (Q.holo i j).continuousOn)) hcj
  intro z hz him
  change h i z ᵥ* Q.Q i j z = h j z
  rw [he i z hz.1 him, he j z hz.2 him, hQ i j z hz him, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
  have hu := (X.chart i).unit n (hn i) t ht k hk o z (X.U_subset_large i hz.1) him
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mul]

end Solves
end CatalanCore.Uniform.Decay.Machine.RH


