module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhaseJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Clock
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.EndpointGeometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

noncomputable def upperPotential (L : AnalyticLeg) (ξ η J : ℝ) (W : ℂ → ℂ) (z : ℂ) : ℝ :=
  by
    classical
    exact if z ∈ L.range then 0 else (physicalPrimitive L ξ η J W z).re

/-- The two opposite physical shores have the same zero real part, so the
real primitive extends continuously across the interior of the projected arc. -/
theorem upperPotential_continuousAt_arc (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    (C : ClockedLift L ξ η W) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hup : 0 < (L.γ (t : ℂ)).im) :
    ContinuousAt (upperPotential L ξ η J W) (L.γ (t : ℂ)) := by
  classical
  let S := Classical.choice (exists_shoreWindow L ht hup)
  have hv := C.v_upper t ht
  have hp := C.project _ (L.Icc_subset _ (Ioo_subset_Icc_self ht))
  have hz : (W (C.v (t : ℂ))).re = 0 := by rw [C.level t ht]; simp
  have hzero := S.primitive_zero_on_shores hη ha hJ hodd S.center hv hp hz
  let fp : ℂ → ℝ := fun τ => (-2 * W (branch ξ η J S.Ep (L.γ τ))).re
  let fm : ℂ → ℝ := fun τ => (-2 * W (branch ξ η J S.Em (L.γ τ))).re
  have hcont (E : ℂ → ℂ) (hE : DifferentiableOn ℂ E (L.γ '' S.V))
      (hu : ∀ τ ∈ S.V, branch ξ η J E (L.γ τ) ∈ upper) :
      ContinuousAt (fun τ => (-2 * W (branch ξ η J E (L.γ τ))).re) (t : ℂ) := by
    have hb := (S.branch_differentiableOn (ξ := ξ) (J := J) hη hE).differentiableAt
      (S.image_open.mem_nhds ⟨_, S.center, rfl⟩)
    have hw := hW.differentiableAt (upper_open.mem_nhds (hu _ S.center))
    have hγ := L.differentiableOn.differentiableAt (L.isOpen_W.mem_nhds (S.subset S.center))
    exact Complex.continuous_re.continuousAt.comp (f := fun τ => -2 * W (branch ξ η J E (L.γ τ)))
      ((hw.comp (t : ℂ) (hb.comp (t : ℂ) hγ)).const_mul (-2)).continuousAt
  have hcp := hcont S.Ep S.Ep_hol (fun τ hτ => (S.branches_upper hη ha hJ τ hτ).1)
  have hcm := hcont S.Em S.Em_hol (fun τ hτ => (S.branches_upper hη ha hJ τ hτ).2)
  have hfp : fp (t : ℂ) = 0 := by
    dsimp [fp]
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, mul_re]
    simp [hzero.1]
  have hfm : fm (t : ℂ) = 0 := by
    dsimp [fm]
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, mul_re]
    simp [hzero.2]
  have hpl : Tendsto fp (𝓝 (t : ℂ)) (𝓝 (0 : ℝ)) := by simpa only [← hfp] using hcp.tendsto
  have hml : Tendsto fm (𝓝 (t : ℂ)) (𝓝 (0 : ℝ)) := by simpa only [← hfm] using hcm.tendsto
  have hlim : Tendsto (fun τ => upperPotential L ξ η J W (L.γ τ)) (𝓝 (t : ℂ)) (𝓝 (0 : ℝ)) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝 (t : ℂ)) (𝓝 0)).if'
      (p := fun τ => L.γ τ ∈ L.range) (hpl.if' (p := fun τ => 0 < τ.im) hml)
    apply hh.congr'
    filter_upwards [S.isOpen.mem_nhds S.center] with τ hτ
    unfold upperPotential
    split_ifs with hr hi
    · rfl
    · unfold physicalPrimitive fp
      rw [S.plus_agrees ξ η J hτ hi]
    · have hn : τ.im ≠ 0 := fun he => hr (L.arc_subset_range ((S.real τ hτ).mpr he))
      have hi' : τ.im < 0 := lt_of_le_of_ne (le_of_not_gt hi) hn
      unfold physicalPrimitive fm
      rw [S.minus_agrees ξ η J hτ hi']
  have hs := L.hasStrictDerivAt (Ioo_subset_Icc_self ht)
  have hn := L.deriv_ne_zero t ht
  let g := hs.localInverse L.γ (deriv L.γ (t : ℂ)) (t : ℂ) hn
  have hg : ContinuousAt g (L.γ (t : ℂ)) := (hs.to_localInverse hn).hasDerivAt.continuousAt
  have hleft := hs.eventually_left_inverse hn
  have hright := hs.eventually_right_inverse hn
  have hgt : g (L.γ (t : ℂ)) = (t : ℂ) := Filter.EventuallyEq.eq_of_nhds hleft
  have hg' : Tendsto g (𝓝 (L.γ (t : ℂ))) (𝓝 (t : ℂ)) := by simpa only [hgt] using hg.tendsto
  have hl := hlim.comp hg'
  have he : Tendsto (upperPotential L ξ η J W) (𝓝 (L.γ (t : ℂ))) (𝓝 (0 : ℝ)) := by
    apply hl.congr'
    filter_upwards [hright] with z hz
    change upperPotential L ξ η J W (L.γ (g z)) = upperPotential L ξ η J W z
    rw [hz]
  have hv0 : upperPotential L ξ η J W (L.γ (t : ℂ)) = 0 := by
    unfold upperPotential
    exact if_pos ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  simpa only [ContinuousAt, hv0] using he

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upperPotential_continuousAt_arc
