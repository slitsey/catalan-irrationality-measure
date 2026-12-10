module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.WeightDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Monomial
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.GaugeParameters
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CompactInverse
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem continuousOn_matrix_of_entries {α : Type*} [TopologicalSpace α] {S : Set α} {F : α → Mat}
    (hF : ∀ r a, ContinuousOn (fun z => F z r a) S) : ContinuousOn F S := by
  have heq : F = fun z => ∑ r : Fin 4, ∑ a : Fin 4, (F z r a) • (Matrix.single r a 1 : Mat) := by
    funext z
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single (F z)
  rw [heq]
  apply continuousOn_finsetSum
  intro r _
  apply continuousOn_finsetSum
  intro a _
  exact (hF r a).smul continuousOn_const

theorem relativePhases_continuousAt (I : Fin 9) (a : Fin 4) {q : (ℂ × ℂ) × ℂ}
    (hκ : q.1.1 ≠ 0) (ht : q.1.2 ≠ 0) :
    ContinuousAt (fun p : (ℂ × ℂ) × ℂ => Weights.relativePhases 1 p.1.1 1 p.1.2 I a) q := by
  fin_cases I <;> fin_cases a <;> dsimp [Weights.relativePhases]
  all_goals fun_prop (disch := simp_all)

theorem weights_joint_continuousOn {P : Parameters} (I : Fin 9) (o : Offset P) (parity : Fin 2)
    {K : Set ℂ} (hw : ∀ a, ContinuousOn (weights P o parity 1 1 I a) K) (a : Fin 4) :
    ContinuousOn (fun p : (ℂ × ℂ) × ℂ => weights P o parity p.1.1 p.1.2 I a p.2)
      (SimpleEnd.circleParameters ×ˢ K) := by
  have he : Set.EqOn (fun p : (ℂ × ℂ) × ℂ => weights P o parity p.1.1 p.1.2 I a p.2)
      (fun p => Weights.relativePhases 1 p.1.1 1 p.1.2 I a * weights P o parity 1 1 I a p.2)
      (SimpleEnd.circleParameters ×ˢ K) := by
    intro p hp
    exact Weights.weights_relative_eq P o parity 1 p.1.1 1 p.1.2 one_ne_zero
      (Weights.ne_zero_of_norm_eq_one hp.1.1) one_ne_zero I a p.2
  apply ContinuousOn.congr _ he
  apply ContinuousOn.mul
  · intro p hp
    exact (relativePhases_continuousAt I a (Weights.ne_zero_of_norm_eq_one hp.1.1)
      (Weights.ne_zero_of_norm_eq_one hp.1.2)).continuousWithinAt
  · exact (hw a).comp continuousOn_snd (fun p hp => hp.2)

theorem monomial_joint_continuousOn {P : Parameters} (I : Fin 9) (o : Offset P) (parity : Fin 2)
    {K : Set ℂ} (hw : ∀ a, ContinuousOn (weights P o parity 1 1 I a) K) :
    ContinuousOn (fun p : (ℂ × ℂ) × ℂ => monomial (weights P o parity p.1.1 p.1.2) I p.2)
      (SimpleEnd.circleParameters ×ˢ K) := by
  apply continuousOn_matrix_of_entries
  intro r a
  by_cases h : r = Ends.sheet I a
  · simpa only [monomial,h,ite_true] using weights_joint_continuousOn I o parity hw a
  · simpa only [monomial,h,ite_false] using
      (continuousOn_const : ContinuousOn (fun _ : (ℂ × ℂ) × ℂ => (0 : ℂ)) (SimpleEnd.circleParameters ×ˢ K))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof


