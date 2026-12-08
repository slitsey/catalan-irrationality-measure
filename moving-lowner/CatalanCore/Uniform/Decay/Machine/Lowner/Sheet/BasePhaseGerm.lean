module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.CoverPhaseGerm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealSheetGerm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Trace

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem rawBranch_analyticAt_real (ξ : ℝ) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    AnalyticAt ℂ (rawBranch ξ η) (x : ℂ) := by
  let a := (ξ : ℂ)+(η : ℂ)*I
  let U : Set ℂ := {z | z-a ∈ slitPlane ∧ z-(starRingEnd ℂ) a ∈ slitPlane}
  have hU : IsOpen U := (isOpen_slitPlane.preimage (by fun_prop : Continuous (fun z : ℂ => z-a))).inter
    (isOpen_slitPlane.preimage (by fun_prop : Continuous (fun z : ℂ => z-(starRingEnd ℂ) a)))
  have hx : (x : ℂ) ∈ U := by
    constructor
    · apply mem_slitPlane_iff.mpr; right; simpa [a] using neg_ne_zero.mpr hη.ne'
    · apply mem_slitPlane_iff.mpr; right; simpa [a] using hη.ne'
  have hd : DifferentiableOn ℂ (rawBranch ξ η) U :=
    fun z hz => (rawBranch_differentiableAt ξ η hz.1 hz.2).differentiableWithinAt
  exact hd.analyticOnNhd hU _ hx

theorem phase_germ_pullback (L : AnalyticLeg) {ξ η J x u : ℝ} (charges : List (ℝ × ℝ))
    (hη : 0 < η) (hu : Trace.RegularReal ξ η charges u) {B : ℂ → ℂ}
    (hB : AnalyticAt ℂ B (x : ℂ)) (hB0 : B (x : ℂ) = (u : ℂ))
    (hBs : B (x : ℂ) = sheet L ξ η J (x : ℂ))
    (hBt : Tendsto B (𝓝[upper] (x : ℂ)) (𝓝[upper] (u : ℂ)))
    (hsel : sheet L ξ η J =ᶠ[𝓝[upper] (x : ℂ)] B) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (x : ℂ) ∧
      E (x : ℂ) = physicalTheta L ξ η J (Trace.phase ξ η charges) (x : ℂ) ∧
      E =ᶠ[𝓝[upper] (x : ℂ)] physicalTheta L ξ η J (Trace.phase ξ η charges) := by
  obtain ⟨ha,hv,he⟩ := phaseExtension_spec ξ η charges u hη hu
  let E : ℂ → ℂ := fun z => phaseExtension ξ η charges u (B z)
  refine ⟨E,?_,?_,?_⟩
  · exact (show AnalyticAt ℂ (phaseExtension ξ η charges u) (B (x : ℂ)) by rw [hB0]; exact ha).comp hB
  · dsimp [E,physicalTheta]
    rw [← hBs,hB0,hv]
  · filter_upwards [hBt.eventually he,hsel] with z hz hs
    dsimp [E,physicalTheta]
    rw [hs]
    exact hz

/-- Every regular real base point has an actual holomorphic phase germ on its selected sheet. -/
theorem physicalPhase_real_germ (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hxJ : x ≠ J)
    (charges : List (ℝ × ℝ)) (hx : ∀ q ∈ charges, x ≠ q.1) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (x : ℂ) ∧
      E (x : ℂ) = physicalTheta L ξ η J (Trace.phase ξ η charges) (x : ℂ) ∧
      E =ᶠ[𝓝[upper] (x : ℂ)] physicalTheta L ξ η J (Trace.phase ξ η charges) := by
  have hsel := sheet_real_germ L hη ha hJ hup hxJ
  have hraw := rawBranch_analyticAt_real ξ hη x
  by_cases hr : J < x
  · rw [if_pos hr] at hsel
    have hB0 : rawBranch ξ η (x : ℂ) = (Primitive.w ξ η x : ℂ) := by rw [rawBranch_real ξ hη x,rawRealSheet_eq_coordinate]
    have hBt := rawBranch_tendsto_real (ξ := ξ) hη x
    rw [rawRealSheet_eq_coordinate] at hBt
    apply phase_germ_pullback L charges hη (regular_positive_coordinate ξ η x charges hη hx) hraw hB0
      (by rw [rawBranch_real ξ hη x,sheet_real_right L hη ha hJ hup hr]) hBt hsel
  · rw [if_neg hr] at hsel
    have hl : x < J := lt_of_le_of_ne (le_of_not_gt hr) hxJ
    have hn : rawBranch ξ η (x : ℂ) ≠ 0 := by rw [rawBranch_real ξ hη x]; intro he; have hp := (rawRealSheet_positive (ξ := ξ) hη x).1; simpa [he] using hp
    have hd : AnalyticAt ℂ (fun z => deck (rawBranch ξ η z)) (x : ℂ) := (hraw.inv hn).neg
    have hB0 : deck (rawBranch ξ η (x : ℂ)) = ((-(Primitive.w ξ η x)⁻¹ : ℝ) : ℂ) := by simp [rawBranch_real ξ hη x,rawRealSheet_eq_coordinate,deck]
    have hBt := deck_rawBranch_tendsto_real (ξ := ξ) hη x
    have hp : deck (rawRealSheet ξ η x) = ((-(Primitive.w ξ η x)⁻¹ : ℝ) : ℂ) := by simp [rawRealSheet_eq_coordinate,deck]
    rw [hp] at hBt
    apply phase_germ_pullback L charges hη (regular_negative_coordinate ξ η x charges hη hx) hd hB0
      (by rw [rawBranch_real ξ hη x,sheet_real_left L hη ha hJ hup hl]) hBt hsel

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalPhase_real_germ
