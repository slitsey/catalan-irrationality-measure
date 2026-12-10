module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Transitions
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.RealBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Exact local physical frames define one transition system on the smaller cover. -/
theorem Charts.true_transition {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) (n : ℕ) (hn : ∀ i, (X.chart i).start ≤ n)
    {t k : ℂ} (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ Real.exp (-δ * n)) (o : Offset P) :
    ∃ T : Transition X.cover 4, ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).F n t k o z * ((X.chart j).F n t k o z)⁻¹ := by
  classical
  have hsub : ∀ i, X.cover.U i ⊆ X.large i := fun i z hz => X.subordinate i (subset_closure hz)
  have hex : ∀ i j, ∃ Q : ℂ → Mat, DifferentiableOn ℂ Q (X.large i ∩ X.large j) ∧
      ∀ z ∈ X.large i ∩ X.large j, z.im ≠ 0 →
        Q z = (X.chart i).F n t k o z * ((X.chart j).F n t k o z)⁻¹ := by
    intro i j
    exact (X.chart i).transition_extension (X.chart j) (hn i) (hn j) ht hk o
  choose Q hQ heq using hex
  have hunit : ∀ i, ∀ z ∈ X.cover.U i, z.im ≠ 0 → IsUnit ((X.chart i).F n t k o z) := by
    intro i z hz him
    exact (X.chart i).unit n (hn i) t ht k hk o z (hsub i hz) him
  have hholo : ∀ i j, DifferentiableOn ℂ (Q i j) (X.cover.U i ∩ X.cover.U j) := by
    intro i j
    exact (hQ i j).mono (fun z hz => ⟨hsub i hz.1, hsub j hz.2⟩)
  have hself : ∀ i, ∀ z ∈ X.cover.U i, Q i i z = 1 := by
    intro i
    apply eqOn_of_nonreal (X.cover.isOpen i)
      ((hQ i i).continuousOn.mono (fun z hz => ⟨hsub i hz, hsub i hz⟩)) continuousOn_const
    intro z hz him
    rw [heq i i z ⟨hsub i hz, hsub i hz⟩ him]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit i z hz him))
  have hmul : ∀ i j l, ∀ z ∈ X.cover.U i ∩ X.cover.U j ∩ X.cover.U l,
      Q i j z * Q j l z = Q i l z := by
    intro i j l
    have hcij : ContinuousOn (Q i j) (X.cover.U i ∩ X.cover.U j ∩ X.cover.U l) :=
      (hholo i j).continuousOn.mono inter_subset_left
    have hcjl : ContinuousOn (Q j l) (X.cover.U i ∩ X.cover.U j ∩ X.cover.U l) :=
      (hholo j l).continuousOn.mono (fun _ hz => ⟨hz.1.2, hz.2⟩)
    have hcil : ContinuousOn (Q i l) (X.cover.U i ∩ X.cover.U j ∩ X.cover.U l) :=
      (hholo i l).continuousOn.mono (fun _ hz => ⟨hz.1.1, hz.2⟩)
    apply eqOn_of_nonreal (((X.cover.isOpen i).inter (X.cover.isOpen j)).inter (X.cover.isOpen l))
      (hcij.mul hcjl) hcil
    intro z hz him
    change Q i j z * Q j l z = Q i l z
    rw [heq i j z ⟨hsub i hz.1.1, hsub j hz.1.2⟩ him,
      heq j l z ⟨hsub j hz.1.2, hsub l hz.2⟩ him,
      heq i l z ⟨hsub i hz.1.1, hsub l hz.2⟩ him]
    have hcancel := Matrix.nonsing_inv_mul ((X.chart j).F n t k o z)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hunit j z hz.1.2 him))
    calc
      _ = (X.chart i).F n t k o z * (((X.chart j).F n t k o z)⁻¹ * (X.chart j).F n t k o z) *
          ((X.chart l).F n t k o z)⁻¹ := by noncomm_ring
      _ = _ := by rw [hcancel]; simp
  refine ⟨⟨Q, hholo, hself, hmul⟩, ?_⟩
  intro i j z hz him
  exact heq i j z ⟨hsub i hz.1, hsub j hz.2⟩ him

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

