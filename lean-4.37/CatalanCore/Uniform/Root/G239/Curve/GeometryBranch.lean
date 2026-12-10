module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryEnds
public import CatalanCore.Uniform.Root.G239.Curve.BranchExhaustion
public import CatalanCore.Uniform.Root.G239.Curve.RealNodeUnique
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalCommonRoot
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData
structure FamilyBranchGeometry (d : AlgebraicData CatalanCore.GNV.g239)
    (e : CatalanCore.Uniform.Decay.Machine.RH.Ends) : Prop where
  branch_locus : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → z ≠ -1 →
    (IsBranchValue d z ↔ z = (e.uL : ℂ) ∨ z = (e.cb : ℂ) ∨ z = (e.s₁ : ℂ) ∨
      z = (e.s₂ : ℂ) ∨ z = (e.m₁ : ℂ) ∨ z = (e.m₂ : ℂ) ∨
      z = (d.ca : ℂ) ∨ z = d.w ∨ z = star d.w)
  simple_ends : ∀ a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂],
    ∃ y : ℂ, d.G y a = 0 ∧ d.Gy y a = 0 ∧ d.Gyy y a ≠ 0 ∧ d.Gt y a ≠ 0

theorem family_branch_geometry (t : NodeParameter) :
    FamilyBranchGeometry (familyData t) (geometryEnds t) := by
  constructor
  · intro z h0 h1 hm
    rw [← (familyData t).branchPolynomial_zero_iff_branch z h0 h1 hm]
    simpa [branchLabels,nodeTriple,geometryEnds,Fin.exists_fin_succ,eq_comm,or_assoc] using
      family_branch_zero_iff t z
  · have hs (i : Fin 6) : ∃ y : ℂ,
        (familyData t).G y (branchRoot t i) = 0 ∧
        (familyData t).Gy y (branchRoot t i) = 0 ∧
        (familyData t).Gyy y (branchRoot t i) ≠ 0 ∧
        (familyData t).Gt y (branchRoot t i) ≠ 0 := by
      have h0 : (branchRoot t i : ℂ) ≠ 0 := by exact_mod_cast (branchRoot_nopole t i).1
      have h1 : (branchRoot t i : ℂ) ≠ 1 := by exact_mod_cast (branchRoot_nopole t i).2
      have hm : (branchRoot t i : ℂ) ≠ -1 := by exact_mod_cast branchRoot_ne_minus_one t i
      obtain ⟨y,hy,hdy⟩ := ((familyData t).branchPolynomial_zero_iff_branch _ h0 h1 hm).mp
        (branchRoot_zero t i)
      exact ⟨y,hy,hdy,branchRoot_nondegenerate t i y hy hdy⟩
    intro a ha
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hs 3
    · exact hs 4
    · exact hs 5
#print axioms family_branch_geometry
end CatalanCore.Uniform.Root.G239.Curve
