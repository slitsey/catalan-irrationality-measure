module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OrdinaryLocal
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def BandDisc.chart {P : Parameters} (hP : Admissible P) {C : Curve P} {δ : ℝ}
    {D : Lenses} (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 1 ∨ I = 4 ∨ I = 7) {x : ℝ}
    {X : PrimitiveDisc C I x} (B : BandDisc X D) : Local P C δ D (ball (x : ℂ) B.radius) := by
  apply ordinary_local C δ D I (ball (x : ℂ) B.radius) isOpen_ball (ball_not_cobounded x B.radius)
    (fun z hz => X.ordinary (B.subset_primitives hz))
    (fun z hz => X.real_interval z (B.subset_primitives hz))
    (fun κ t hκ ht o parity z hz a => B.weights κ t hκ ht o parity a z hz)
    (germFrame C I x X.upperG B.coupling X.root)
  · intro j t k ht hk o
    exact germFrame_exact C I x X.upperG B.coupling X.root (ball (x : ℂ) B.radius)
      isOpen_ball B.regular (fun a z hz => X.upper_analytic a z (B.subset_primitives hz))
      (fun z hz => X.root_analytic z (B.subset_primitives hz))
      (fun z hz => X.root_ne z (B.subset_primitives hz)) (fun z hz => (B.root_sums z hz).1)
      j t k o (Weights.ne_zero_of_norm_eq_one ht) (B.raw_analytic _ t k) (B.raw_stable _ t k)
  · intro K hK hKU ε hε
    apply Eventually.of_forall
    intro j t ht k hk o z hz him
    rw [B.normalized_eq hP hD hI j t k o ht (hKU hz).1 him]
    simpa only [sub_self,norm_zero] using hε.le
  · intro K hK hKU ε hε
    apply Eventually.of_forall
    intro j t ht k hk o z hz him
    rw [B.normalized_eq hP hD hI j t k o ht (hKU hz).1 him]
    simpa only [sub_self,norm_zero] using hε.le

theorem real_band_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 1 ∨ I = 4 ∨ I = 7)
    (x : ℝ) (hx : x ∈ C.interval I) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ U : Set ℂ, (x : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  obtain ⟨X,⟨B⟩⟩ := band_disc C D hD hI hx hxmark
  exact ⟨ball (x : ℂ) B.radius,mem_ball_self B.radius_pos,⟨B.chart hP hD hI⟩⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
