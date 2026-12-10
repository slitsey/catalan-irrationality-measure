module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OrdinaryModel
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem BandDisc.frame_exact {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) (j : ℕ) (t k : ℂ) (o : Offset P) (ht : ‖t‖ = 1) :
    SimpleEnd.ExactFrame (ball (x : ℂ) B.radius) (Beta.tuple P j o) t k
      (germFrame C I x X.upperG B.coupling X.root j t k o) :=
  germFrame_exact C I x X.upperG B.coupling X.root (ball (x : ℂ) B.radius)
    isOpen_ball B.regular (fun a z hz => X.upper_analytic a z (B.subset_primitives hz))
    (fun z hz => X.root_analytic z (B.subset_primitives hz))
    (fun z hz => X.root_ne z (B.subset_primitives hz)) (fun z hz => (B.root_sums z hz).1)
    j t k o (Weights.ne_zero_of_norm_eq_one ht) (B.raw_analytic _ t k) (B.raw_stable _ t k)

theorem BandDisc.normalized_jump {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) (j : ℕ) (t k : ℂ) (o : Offset P)
    {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) (him : z.im ≠ 0) :
    normalizedFrame P C D (germFrame C I x X.upperG B.coupling X.root) j t k o z =
      if 0 ≤ z.im then 1 else (germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z)⁻¹ := by
  have hzX := B.subset_primitives hz
  rcases lt_or_gt_of_ne him with hn | hp
  · simp only [not_le.mpr hn,ite_false]
    exact germFrame_lower_normalized C D I x X.upperG X.lowerG B.coupling X.root X.lowerRoot
      j t k o hn (band_germLens_actual P D I B.coupling X.lowerRoot false j t k o B.geometry hz (X.lowerRoot_match hzX hn) hn)
      (X.lowerOuter_match j hzX hn).symm
  · simp only [hp.le,ite_true]
    exact germFrame_upper_normalized C D I x X.upperG B.coupling X.root j t k o hp.le
      (band_germLens_actual P D I B.coupling X.root true j t k o B.geometry hz (X.root_match z hzX hp.le) hp)
      (X.upperOuter_match j hzX hp.le).symm

theorem BandDisc.modelJump_unit {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D) (j : ℕ) (t : ℂ) (o : Offset P) (ht : ‖t‖ = 1)
    {z : ℂ} (hz : z ∈ ball (x : ℂ) B.radius) :
    IsUnit (monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I z) :=
  monomial_unit _ I z (fun a => (B.weights _ t (gapPhase_norm C j) ht o _ a z hz).2)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
