module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhysicalSystem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ReflectedArcs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open scoped ComplexConjugate

 theorem arc_real_cross {κ : Type} [Fintype κ] (L : AnalyticLeg) {J : ℝ}
    (hJ : L.γ 1 = (J : ℂ)) (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) (R : LegSystem κ)
    (hR : ∀ z ∈ R.supp, z.im = 0) :
    ∀ i, Disjoint ((arcPairSystem L hJ hup h hh).L i).arc R.supp := by
  intro i
  exact Set.disjoint_left.mpr (fun z hz hw => arcPairSystem_arc_nonreal L hJ hup h hh i hz (hR z hw))

 theorem real_arc_cross {κ : Type} [Fintype κ] (L : AnalyticLeg) {J : ℝ}
    (hJ : L.γ 1 = (J : ℂ)) (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) (R : LegSystem κ)
    (hR : ∀ z ∈ R.supp, z.im = 0) (hvertex : (J : ℂ) ∈ R.Sg) :
    ∀ i, Disjoint (R.L i).arc (arcPairSystem L hJ hup h hh).supp := by
  intro i
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hzR : z ∈ R.supp := by
    obtain ⟨t,ht,he⟩ := hz
    exact Or.inl (mem_iUnion.mpr ⟨i,⟨t,Ioo_subset_Icc_self ht,he⟩⟩)
  have he := arcPairSystem_real_base L hJ hup h hh hw (hR z hzR)
  exact Set.disjoint_left.mp (R.arc_Sg i) hz (he.symm ▸ hvertex)

/-- The same physical finite-system union accepts every signed real-leg system. -/
noncomputable def physicalSystemWithReal {κ : Type} [Fintype κ]
    (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) (R : LegSystem κ)
    (hR : ∀ z ∈ R.supp, z.im = 0) (hvertex : (J : ℂ) ∈ R.Sg) :
    LegSystem ((Unit ⊕ Unit) ⊕ κ) :=
  unionSystem (arcPairSystem L hJ hup h hh) R
    (arc_real_cross L hJ hup h hh R hR) (real_arc_cross L hJ hup h hh R hR hvertex)

 theorem physicalSystemWithReal_support {κ : Type} [Fintype κ]
    (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) (R : LegSystem κ) (hR hvertex) :
    (physicalSystemWithReal L hJ hup h hh R hR hvertex).supp =
      (L.range ∪ (reflectLeg L).range) ∪ R.supp := by
  rw [physicalSystemWithReal,unionSystem_support,arcPairSystem_support]

 theorem physicalSystemWithReal_transform {κ : Type} [Fintype κ]
    (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) (R : LegSystem κ) (hR hvertex) (z : ℂ) :
    (physicalSystemWithReal L hJ hup h hh R hR hvertex).T z =
      legTransform L h z+legTransform (reflectLeg L) (conjugateFunction h) z+R.T z := by
  rw [physicalSystemWithReal,unionSystem_transform,arcPairSystem,unionSystem_transform]
  simp [LegSystem.T,singleSystem]

 theorem physicalSystemWithReal_jumps {κ : Type} [Fintype κ]
    (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) (R : LegSystem κ) (hR hvertex)
    (P : ℂ → ℂ)
    (hArc : ∀ t ∈ Ioo (0 : ℝ) 1, GJump L h (fun z => P z-(Real.pi : ℂ)*I) t)
    (hReal : ∀ i t, t ∈ Ioo (0 : ℝ) 1 → GJump (R.L i) (R.h i) (reflectedField P) t) :
    ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
      GJump ((physicalSystemWithReal L hJ hup h hh R hR hvertex).L i)
        ((physicalSystemWithReal L hJ hup h hh R hR hvertex).h i) (reflectedField P) t := by
  intro i t ht
  cases i with
  | inl i =>
    cases i with
    | inl u => exact reflectedField_upper_jump (hup t ⟨ht.1.le,ht.2⟩) (hArc t ht)
    | inr u => exact reflectedField_lower_jump (hup t ⟨ht.1.le,ht.2⟩) (hArc t ht)
  | inr i => exact hReal i t ht

 theorem physicalSystemWithReal_hol {κ : Type} [Fintype κ]
    (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) (R : LegSystem κ) (hR hvertex)
    (P : ℂ → ℂ) (hP : ∀ z, 0 < z.im → z ∉ L.range → DifferentiableAt ℂ P z)
    (hAxis : ∀ x : ℝ, (x : ℂ) ∉ R.supp → DifferentiableAt ℂ (reflectedField P) (x : ℂ)) :
    DifferentiableOn ℂ (reflectedField P) (physicalSystemWithReal L hJ hup h hh R hR hvertex).suppᶜ := by
  intro z hz
  have hzS : z ∉ (L.range ∪ (reflectLeg L).range) ∪ R.supp := by
    simpa only [physicalSystemWithReal_support,Set.mem_compl_iff] using hz
  rcases lt_trichotomy 0 z.im with hi | hi | hi
  · exact (reflectedField_differentiableAt_upper hi (hP z hi (fun hz => hzS (Or.inl (Or.inl hz))))).differentiableWithinAt
  · have hzreal : (z.re : ℂ) = z := by apply Complex.ext <;> simp [← hi]
    have hax := hAxis z.re (by rw [hzreal]; exact fun hh => hzS (Or.inr hh))
    simpa only [hzreal] using hax.differentiableWithinAt
  · apply (reflectedField_differentiableAt_lower hi (hP (conj z) (by simpa using neg_pos.mpr hi) ?_)).differentiableWithinAt
    intro hh
    apply hzS
    apply Or.inl; apply Or.inr
    rw [reflectLeg_range]
    exact ⟨conj z,hh,by simp⟩

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalSystemWithReal_jumps
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalSystemWithReal_hol
