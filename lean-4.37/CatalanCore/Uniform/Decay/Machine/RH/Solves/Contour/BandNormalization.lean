module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OrdinaryModel
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

 theorem BandDisc.jump_eq {P : Parameters} (hP : Admissible P) {C : Curve P} {δ : ℝ}
    {D : Lenses} (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 1 ∨ I = 4 ∨ I = 7) {x : ℝ}
    {X : PrimitiveDisc C I x} (B : BandDisc X D) (j : ℕ) (t k : ℂ) (o : Offset P) (ht : ‖t‖ = 1)
    {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z =
      monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I z := by
  have hA := B.germJump_analytic j t k o ht
  have hM := B.modelJump_analytic j t o ht
  exact band_germ_eq hP C D hD hI X B.coupling (ball (x : ℂ) B.radius) isOpen_ball
    (convex_ball (x : ℂ) B.radius).isPreconnected (mem_ball_self B.radius_pos) B.subset_primitives j t k o ht
    (fun y hy => (B.geometry y hy).1 k) (fun y hy => (B.raw_stable _ t k y hy y).symm) hA hM hz

theorem BandDisc.normalized_eq {P : Parameters} (hP : Admissible P) {C : Curve P} {δ : ℝ}
    {D : Lenses} (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 1 ∨ I = 4 ∨ I = 7) {x : ℝ}
    {X : PrimitiveDisc C I x} (B : BandDisc X D) (j : ℕ) (t k : ℂ) (o : Offset P) (ht : ‖t‖ = 1)
    {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) (him : z.im ≠ 0) :
    normalizedFrame P C D (germFrame C I x X.upperG B.coupling X.root) j t k o z =
      ordinaryModel P I (gapPhase C j) t o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ z := by
  have hzX := B.subset_primitives hz
  rcases lt_or_gt_of_ne him with hn | hp
  · rw [germFrame_lower_normalized C D I x X.upperG X.lowerG B.coupling X.root X.lowerRoot
      j t k o hn (band_germLens_actual P D I B.coupling X.lowerRoot false j t k o B.geometry hz (X.lowerRoot_match hzX hn) hn)
      (X.lowerOuter_match j hzX hn).symm,B.jump_eq hP hD hI j t k o ht hz]
    simp only [ordinaryModel,not_le.mpr hn,ite_false]
  · rw [germFrame_upper_normalized C D I x X.upperG B.coupling X.root j t k o hp.le
      (band_germLens_actual P D I B.coupling X.root true j t k o B.geometry hz (X.root_match z hzX hp.le) hp)
      (X.upperOuter_match j hzX hp.le).symm]
    simp only [ordinaryModel,hp.le,ite_true]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof



