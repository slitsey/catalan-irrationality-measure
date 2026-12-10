module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.DiscPhysical
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OrdinaryLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UniformInverse
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Metric Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

set_option maxHeartbeats 600000 in
noncomputable def BandDisc.chart_of_jump_limit {P : Parameters} {C : Curve P} (δ : ℝ)
    {I : Fin 9} {x : ℝ} {D : Lenses} {X : PrimitiveDisc C I x} (B : BandDisc X D)
    (hJump : ∀ K : Set ℂ, IsCompact K → K ⊆ ball (x : ℂ) B.radius \ marked C → ∀ ε > (0 : ℝ),
      ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) → ∀ o z, z ∈ K → z.im ≠ 0 →
        ‖germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z-
          monomial (Solves.weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I z‖ ≤ ε) :
    Local P C δ D (ball (x : ℂ) B.radius) := by
  apply ordinary_local C δ D I (ball (x : ℂ) B.radius) isOpen_ball (ball_not_cobounded x B.radius)
    (fun z hz => X.ordinary (B.subset_primitives hz)) (fun z hz => X.real_interval z (B.subset_primitives hz))
    (fun κ t hκ ht o parity z hz a => B.weights κ t hκ ht o parity a z hz)
    (germFrame C I x X.upperG B.coupling X.root)
    (fun j t k ht hk o => B.frame_exact j t k o ht)
  · intro K hK hKU ε hε
    obtain ⟨R,hR,hbound⟩ := ordinaryModel_bounded I hK
      (fun o parity a z hz => (B.weights 1 1 (by simp) (by simp) o parity a z (hKU hz).1).1.continuousAt.continuousWithinAt)
      (fun κ t hκ ht o parity a z hz => (B.weights κ t hκ ht o parity a z (hKU hz).1).2)
    let S : ℕ → Set ((ℂ × ℂ) × Offset P × ℂ) := fun j =>
      {a | ‖a.1.1‖ = 1 ∧ ‖a.1.2‖ ≤ Real.exp (-δ*j) ∧ a.2.2 ∈ K ∧ a.2.2.im < 0}
    let J : ℕ → ((ℂ × ℂ) × Offset P × ℂ) → Mat := fun j a =>
      germJump C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j a.1.1 a.1.2 a.2.1 a.2.2
    let M : ℕ → ((ℂ × ℂ) × Offset P × ℂ) → Mat := fun j a =>
      monomial (Solves.weights P a.2.1 ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) a.1.1) I a.2.2
    have hJu : ∀ᶠ j : ℕ in atTop, ∀ a ∈ S j, IsUnit (J j a) :=
      Eventually.of_forall (fun j a ha => germJump_unit C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j a.1.1 a.1.2 a.2.1 a.2.2)
    have hMu : ∀ j a, a ∈ S j → IsUnit (M j a) :=
      fun j a ha => B.modelJump_unit j a.1.1 a.2.1 ha.1 (hKU ha.2.2.1).1
    have hMi : ∀ j a, a ∈ S j → ‖(M j a)⁻¹‖ ≤ max R 1 := by
      intro j a ha
      have hb := (hbound (gapPhase C j) a.1.1 (gapPhase_norm C j) ha.1 a.2.1
        ⟨j%2,Nat.mod_lt j (by norm_num)⟩ a.2.2 ha.2.2.1).1
      have hb' : ‖(M j a)⁻¹‖ ≤ R := by
        simpa only [M,ordinaryModel,not_le.mpr ha.2.2.2,ite_false] using hb
      exact hb'.trans (le_max_left _ _)
    have hJM : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ a ∈ S j, ‖J j a-M j a‖ ≤ ε := by
      intro η hη
      filter_upwards [hJump K hK hKU η hη] with j hj a ha
      exact hj a.1.1 ha.1 a.1.2 ha.2.1 a.2.1 a.2.2 ha.2.2.1 ha.2.2.2.ne
    have hi := uniform_inverse_limit_on S J M (le_max_right R 1) hJu hMu hMi hJM ε hε
    filter_upwards [hi] with j hj
    intro t ht k hk o z hz him
    rw [B.normalized_jump j t k o (hKU hz).1 him]
    rcases lt_or_gt_of_ne him with hn | hp
    · simp only [ordinaryModel,not_le.mpr hn,ite_false]
      exact hj ((t,k),o,z) ⟨ht,hk,hz,hn⟩
    · simpa only [ordinaryModel,hp.le,ite_true,sub_self,norm_zero] using hε.le
  · intro K hK hKU ε hε
    filter_upwards [hJump K hK hKU ε hε] with j hj
    intro t ht k hk o z hz him
    rw [B.normalized_jump j t k o (hKU hz).1 him]
    rcases lt_or_gt_of_ne him with hn | hp
    · simp only [ordinaryModel,not_le.mpr hn,ite_false]
      rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (germJump_unit C I x X.upperG X.lowerG B.coupling X.root X.lowerRoot j t k o z)),
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (B.modelJump_unit j t o ht (hKU hz).1))]
      exact hj t ht k hk o z hz him
    · simpa only [ordinaryModel,hp.le,ite_true,inv_one,sub_self,norm_zero] using hε.le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
