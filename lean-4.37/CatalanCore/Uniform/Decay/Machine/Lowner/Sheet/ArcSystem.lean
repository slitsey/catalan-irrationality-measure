module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SystemSupport
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGeometry

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open scoped ComplexConjugate

theorem leg_range_nonnegative (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) {z : ℂ} (hz : z ∈ L.range) : 0 ≤ z.im := by
  obtain ⟨t,ht,rfl⟩ := hz
  rcases lt_or_eq_of_le ht.2 with hl | rfl
  · exact (hup t ⟨ht.1,hl⟩).le
  · simp only [ofReal_one,hJ,ofReal_im,le_refl]

theorem leg_range_real_base (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) {z : ℂ}
    (hz : z ∈ L.range) (hi : z.im = 0) : z = (J : ℂ) := by
  obtain ⟨t,ht,rfl⟩ := hz
  rcases lt_or_eq_of_le ht.2 with hl | rfl
  · have hh := hup t ⟨ht.1,hl⟩
    rw [hi] at hh
    exact False.elim (lt_irrefl _ hh)
  · simpa only [ofReal_one] using hJ

theorem upper_arc_disjoint_reflected_range (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) : Disjoint L.arc (reflectLeg L).range := by
  apply Set.disjoint_left.mpr
  rintro z ⟨t,ht,rfl⟩ hz
  rw [reflectLeg_range] at hz
  obtain ⟨w,hw,he⟩ := hz
  have hn := leg_range_nonnegative L hJ hup hw
  have hp := hup t ⟨ht.1.le,ht.2⟩
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  linarith

theorem lower_arc_disjoint_upper_range (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) : Disjoint (reflectLeg L).arc L.range := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  rw [reflectLeg_arc] at hz
  obtain ⟨w,⟨t,ht,rfl⟩,rfl⟩ := hz
  have hn := leg_range_nonnegative L hJ hup hw
  have hp := hup t ⟨ht.1.le,ht.2⟩
  simp only [Complex.conj_im] at hn
  linarith

theorem reflectedDensity_hol (L : AnalyticLeg) (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) :
    DifferentiableOn ℂ (conjugateFunction h) (reflectLeg L).W := by
  change DifferentiableOn ℂ (conjugateFunction h) (conj ⁻¹' L.W)
  exact conjugateFunction_differentiableOn L.isOpen_W hh

noncomputable def arcPairSystem (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) : LegSystem (Unit ⊕ Unit) :=
  unionSystem (singleSystem L h hh)
    (singleSystem (reflectLeg L) (conjugateFunction h) (reflectedDensity_hol L h hh))
    (fun _ => by rw [singleSystem_support]; exact upper_arc_disjoint_reflected_range L hJ hup)
    (fun _ => by rw [singleSystem_support]; exact lower_arc_disjoint_upper_range L hJ hup)

theorem arcPairSystem_support (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) :
    (arcPairSystem L hJ hup h hh).supp = L.range ∪ (reflectLeg L).range := by
  rw [arcPairSystem,unionSystem_support,singleSystem_support,singleSystem_support]

theorem arcPairSystem_real_base (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) {z : ℂ}
    (hz : z ∈ (arcPairSystem L hJ hup h hh).supp) (hi : z.im = 0) : z = (J : ℂ) := by
  rw [arcPairSystem_support] at hz
  rcases hz with hz | hz
  · exact leg_range_real_base L hJ hup hz hi
  · rw [reflectLeg_range] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have hwi : w.im = 0 := by simpa only [Complex.conj_im,neg_eq_zero] using hi
    rw [leg_range_real_base L hJ hup hw hwi]
    simp

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.arcPairSystem_support
