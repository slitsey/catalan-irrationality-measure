module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OrdinaryModel
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ModelParameters
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

 theorem ordinaryModel_inverse (P : Parameters) (I : Fin 9) (κ t : ℂ) (o : Offset P)
    (parity : Fin 2) (z : ℂ) (hw : ∀ a, weights P o parity κ t I a z ≠ 0) :
    (ordinaryModel P I κ t o parity z)⁻¹ =
      if 0 ≤ z.im then 1 else monomial (weights P o parity κ t) I z := by
  unfold ordinaryModel
  split_ifs
  · exact inv_one
  · exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (monomial_unit _ I z hw))

set_option maxHeartbeats 600000 in
theorem ordinaryModel_bounded {P : Parameters} (I : Fin 9) {K : Set ℂ} (hK : IsCompact K)
    (hw : ∀ o parity a, ContinuousOn (weights P o parity 1 1 I a) K)
    (hwn : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity a z, z ∈ K → weights P o parity κ t I a z ≠ 0) :
    ∃ B > (0 : ℝ), ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity z, z ∈ K →
      ‖ordinaryModel P I κ t o parity z‖ ≤ B ∧ ‖(ordinaryModel P I κ t o parity z)⁻¹‖ ≤ B := by
  have hb (v : Offset P × Fin 2) : ∃ B ≥ (0 : ℝ),
      ∀ p ∈ SimpleEnd.circleParameters, ∀ z ∈ K,
        ‖monomial (weights P v.1 v.2 p.1 p.2) I z‖ ≤ B ∧
        ‖(monomial (weights P v.1 v.2 p.1 p.2) I z)⁻¹‖ ≤ B :=
    SimpleEnd.compact_matrix_inverse_bounds (m := 4)
      (F := fun q : (ℂ × ℂ) × ℂ => monomial (weights P v.1 v.2 q.1.1 q.1.2) I q.2)
      SimpleEnd.circleParameters_compact hK
      (monomial_joint_continuousOn I v.1 v.2 (hw v.1 v.2))
      (fun p hp z hz => monomial_unit _ I z (fun a => hwn p.1 p.2 hp.1 hp.2 v.1 v.2 a z hz))
  choose B hB heB using hb
  let A : ℝ := 1+∑ v, B v
  have hsum : 0 ≤ ∑ v, B v := Finset.sum_nonneg (fun v _ => hB v)
  have hv (v : Offset P × Fin 2) : B v ≤ A :=
    (Finset.single_le_sum (fun v _ => hB v) (Finset.mem_univ v)).trans (by dsimp [A]; linarith)
  refine ⟨A,by dsimp [A]; linarith,?_⟩
  intro κ t hκ ht o parity z hz
  rw [ordinaryModel_inverse P I κ t o parity z (fun a => hwn κ t hκ ht o parity a z hz)]
  unfold ordinaryModel
  split_ifs
  · have hA : 1 ≤ A := by dsimp [A]; linarith
    simpa using And.intro hA hA
  · exact ⟨((heB (o,parity) (κ,t) ⟨hκ,ht⟩ z hz).2).trans (hv (o,parity)),
      ((heB (o,parity) (κ,t) ⟨hκ,ht⟩ z hz).1).trans (hv (o,parity))⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

