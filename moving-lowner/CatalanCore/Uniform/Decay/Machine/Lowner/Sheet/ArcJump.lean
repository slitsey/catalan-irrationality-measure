module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Clock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointChoice
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhaseJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIdentity

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- The clock determines the jump once a negative shore value selects its bank. -/
theorem clocked_physical_jump_of_negative_anchor (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0<η)
    (ha : L.γ 0=(ξ:ℂ)+(η:ℂ)*I) (hJ : L.γ 1=(J:ℂ))
    (hup : ∀ t ∈ Ico (0:ℝ) 1,0<(L.γ (t:ℂ)).im) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hΘodd : ∀ w ∈ upper, Θ (deck w) = -Θ w)
    (hWc : ContinuousOn W upper) (hWodd : ∀ w ∈ upper,W (deck w) = -W w)
    (hW : ∀ w ∈ upper, HasDerivAt W (Θ w*deriv (projection ξ η) w) w)
    (hanchor : ∃ t : OpenUnit,
      (W (plusTrace L ξ η J (fun t ht => hup t ⟨ht.1.le,ht.2⟩) t)).im<0)
    (C : ClockedLift L ξ η W) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    GJump L (fun τ => C.p τ/(Real.pi:ℂ))
      (fun z => physicalTheta L ξ η J Θ z-(Real.pi:ℂ)*I) t := by
  let H : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < (L.γ (r : ℂ)).im := fun r hr => hup r ⟨hr.1.le, hr.2⟩
  have hselect := select_deck_of_negative_anchor L hη ha hJ H hWc hWodd
    (fun r => C.v (r.val : ℂ)) (fun r => C.v_upper r.val r.property)
    (fun r => C.project _ (L.Icc_subset _ (Ioo_subset_Icc_self r.property)))
    (fun r => by simpa only [C.level r.val r.property, mul_I_im, ofReal_re] using C.clock_positive r.property) hanchor
  let S := shoreAt L H ⟨t, ht⟩
  apply S.physical_jump hη ha hJ hΘ hΘodd
  have hb := S.branch_differentiableOn (ξ := ξ) (J := J) hη S.Ep_hol
  have hγ := L.differentiableOn.mono S.subset
  have hcomp : DifferentiableOn ℂ (fun τ => Θ (branch ξ η J S.Ep (L.γ τ))) S.V := by
    apply (hΘ.comp hb ?_).comp hγ ?_
    · rintro z ⟨τ, hτ, rfl⟩
      exact (S.branches_upper hη ha hJ τ hτ).1
    · intro τ hτ
      exact ⟨τ, hτ, rfl⟩
  have hf := (hcomp.analyticOnNhd S.isOpen).mul (L.analyticOnNhd.deriv.mono S.subset)
  have hg : AnalyticOnNhd ℂ (fun τ => -(Real.pi : ℂ)*I*(C.p τ/(Real.pi : ℂ))) S.V :=
    (analyticOnNhd_const.mul ((C.p_hol.analyticOnNhd L.isOpen_W).mono S.subset |>.div_const))
  apply analytic_eq_on_real_interval S.isOpen S.connected hf hg ht S.center
  intro r hr hrV
  have he : branch ξ η J S.Ep (L.γ (r : ℂ)) = deck (C.v (r : ℂ)) := by
    calc
      _ = plusTrace L ξ η J H ⟨r, hr⟩ := S.plus_compatible (shoreAt L H ⟨r, hr⟩) hη hrV (shoreAt L H ⟨r, hr⟩).center
      _ = _ := hselect ⟨r, hr⟩
  rw [he, hΘodd _ (C.v_upper r hr), neg_mul, C.phase_clock hW hr]
  field_simp


theorem clocked_physical_jump (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (htan : (deriv L.γ 1).im < 0) {Θ W : ℂ → ℂ} {k : ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hΘodd : ∀ w ∈ upper, Θ (deck w) = -Θ w)
    (hWc : ContinuousOn W upper) (hWodd : ∀ w ∈ upper, W (deck w) = -W w)
    (hW : ∀ w ∈ upper, HasDerivAt W (Θ w * deriv (projection ξ η) w) w)
    (hboundary : Tendsto W (𝓝[upper] (rawRealSheet ξ η J)) (𝓝 k)) (hk : k.im < 0)
    (C : ClockedLift L ξ η W) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    GJump L (fun τ => C.p τ / (Real.pi : ℂ))
      (fun z => physicalTheta L ξ η J Θ z - (Real.pi : ℂ)*I) t := by
  exact clocked_physical_jump_of_negative_anchor L hη ha hJ hup hΘ hΘodd hWc hWodd hW
    (negative_anchor_of_endpoint L hη ha hJ hup htan hboundary hk) C ht
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.clocked_physical_jump_of_negative_anchor
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.clocked_physical_jump
