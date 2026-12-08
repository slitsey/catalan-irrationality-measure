module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcSystem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealChain

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open scoped ComplexConjugate

theorem arcPairSystem_arc_nonreal (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) (i : Unit ⊕ Unit) {z : ℂ}
    (hz : z ∈ ((arcPairSystem L hJ hup h hh).L i).arc) : z.im ≠ 0 := by
  cases i with
  | inl i =>
    change z ∈ L.arc at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact (hup t ⟨ht.1.le,ht.2⟩).ne'
  | inr i =>
    change z ∈ (reflectLeg L).arc at hz
    rw [reflectLeg_arc] at hz
    obtain ⟨w,⟨t,ht,rfl⟩,rfl⟩ := hz
    simpa only [Complex.conj_im,neg_ne_zero] using (hup t ⟨ht.1.le,ht.2⟩).ne'

theorem arc_chain_cross (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W)
    {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (d : Fin n → ℝ) :
    ∀ i, Disjoint ((arcPairSystem L hJ hup h hh).L i).arc (realChainSystem x hx d).supp := by
  intro i
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact arcPairSystem_arc_nonreal L hJ hup h hh i hz (realChainSystem_supp_real x hx d hw)

theorem chain_arc_cross (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W)
    {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (d : Fin n → ℝ)
    (hvertex : (J : ℂ) ∈ Complex.ofReal '' Set.range x) :
    ∀ i, Disjoint ((realChainSystem x hx d).L i).arc (arcPairSystem L hJ hup h hh).supp := by
  intro i
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hi := (affine_arc_real (hx i.castSucc_lt_succ) hz).1
  have he := arcPairSystem_real_base L hJ hup h hh hw hi
  exact Set.disjoint_left.mp (chain_arc_avoids_vertices x hx i) hz (he.symm ▸ hvertex)

noncomputable def physicalSystem (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W)
    {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (d : Fin n → ℝ)
    (hvertex : (J : ℂ) ∈ Complex.ofReal '' Set.range x) : LegSystem ((Unit ⊕ Unit) ⊕ Fin n) :=
  unionSystem (arcPairSystem L hJ hup h hh) (realChainSystem x hx d)
    (arc_chain_cross L hJ hup h hh x hx d) (chain_arc_cross L hJ hup h hh x hx d hvertex)

theorem physicalSystem_support (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W)
    {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (d : Fin n → ℝ)
    (hvertex : (J : ℂ) ∈ Complex.ofReal '' Set.range x) :
    (physicalSystem L hJ hup h hh x hx d hvertex).supp =
      (L.range ∪ (reflectLeg L).range) ∪ (realChainSystem x hx d).supp := by
  rw [physicalSystem,unionSystem_support,arcPairSystem_support]

theorem physicalSystem_transform (L : AnalyticLeg) {J : ℝ} (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W)
    {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x) (d : Fin n → ℝ)
    (hvertex : (J : ℂ) ∈ Complex.ofReal '' Set.range x) (z : ℂ) :
    (physicalSystem L hJ hup h hh x hx d hvertex).T z =
      (legTransform L h z + legTransform (reflectLeg L) (conjugateFunction h) z) +
      ∑ i : Fin n, d i • (∫ t in x i.castSucc..x i.succ, (z-(t : ℂ))⁻¹) := by
  rw [physicalSystem,unionSystem_transform,realChainSystem_transform,arcPairSystem,unionSystem_transform]
  simp [LegSystem.T,singleSystem]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physicalSystem_transform
