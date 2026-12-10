module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyEnclosure

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

theorem exists_affine_family_coordinates (t : NodeParameter) :
    ∃ (θ : ℝ) (ξ : Fin 9 → ℝ), |θ|≤1 ∧ (∀ i,|ξ i|≤1) ∧
      t.val-(nodeParameterMiddle : ℝ)=(nodeListDelta : ℝ)/(nodeListScale : ℝ)*θ ∧
      ∀ i,nodeFamily t i=nodeIntegerCertificate.realCentre i+
        affineFamilySlope i*((nodeListDelta : ℝ)/(nodeListScale : ℝ))*θ+ξ i/10000000000000 := by
  let ξ := fun i : Fin 9 => (10000000000000 : ℝ)*
    (nodeFamily t i-nodeIntegerCertificate.realCentre i-affineFamilySlope i*(t.val-(nodeParameterMiddle : ℝ)))
  have hs : (nodeListScale : ℝ)≠0 := by exact_mod_cast ne_of_gt affineFamilyCheck_spec.1
  have hd : (nodeListDelta : ℝ)≠0 := by exact_mod_cast ne_of_gt affineFamilyCheck_spec.2.1
  refine ⟨affineFamilyParameter t,ξ,affineFamilyParameter_bound t,?_,?_,?_⟩
  · intro i
    have h := family_affine_enclosure t i
    dsimp [ξ]
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<10000000000000)]
    nlinarith
  · unfold affineFamilyParameter
    field_simp [hs,hd]
  · intro i
    dsimp [ξ,affineFamilyParameter]
    field_simp [hs,hd]
    <;> ring

#print axioms exists_affine_family_coordinates
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
