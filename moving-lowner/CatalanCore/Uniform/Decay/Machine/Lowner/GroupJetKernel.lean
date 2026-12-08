module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperGroupEquiv
public import CatalanCore.Uniform.Decay.Machine.Lowner.JetFamily
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

abbrev RawGroupSlot (D : ClassDRationalDesign) (g : HelperGroup D) :=
  Σ j : HelperGroupMembers D g,Fin (D.pole j.val).order

noncomputable def groupJetVector (D : ClassDRationalDesign) (g : HelperGroup D) (a k : ℕ) :
    Fin (helperGroupOrder D g.val) → ℂ :=
  fun s => (((k : ℂ)+((D.pole g.val).offset : ℂ)+(a : ℂ))⁻¹)^(s.val+1)

noncomputable def rawGroupJetLinear (D : ClassDRationalDesign) (g : HelperGroup D)
    (h : RawGroupSlot D g) : (Fin (helperGroupOrder D g.val) → ℂ) →ₗ[ℂ] ℂ :=
  let F : Fin (D.pole h.1.val).order → ((Fin (helperGroupOrder D g.val) → ℂ) →ₗ[ℂ] ℂ) :=
    fun s =>
    LinearMap.proj (Fin.castLE (helperGroupOrder_member D g h.1) s)
  if h.2<h.2.rev then F h.2+F h.2.rev
  else if h.2.rev<h.2 then F h.2-F h.2.rev
  else F h.2

noncomputable def rawGroupJetWeight (D : ClassDRationalDesign) (g : HelperGroup D)
    (h : RawGroupSlot D g) : ℂ :=
  ((D.pole h.1.val).weight : ℂ)*ClassDPole.symmetricJetWeight h.2

theorem rawGroupJetLinear_apply (D : ClassDRationalDesign) (g : HelperGroup D)
    (h : RawGroupSlot D g) (a k : ℕ) :
    rawGroupJetLinear D g h (groupJetVector D g a k)=D.residueRow a ⟨h.1.val,k,h.2⟩ := by
  unfold rawGroupJetLinear ClassDRationalDesign.residueRow ClassDPole.symmetricJetRow
  split_ifs <;> simp [groupJetVector,ClassDPole.normalizedJet,h.1.property.1]

noncomputable def groupJetWeight (D : ClassDRationalDesign) (g : HelperGroup D) :
    Fin (helperGroupOrder D g.val) → ℂ := fun _ => 1

noncomputable def groupJetLinear (D : ClassDRationalDesign) (g : HelperGroup D) :
    Fin (helperGroupOrder D g.val) → ((Fin (helperGroupOrder D g.val) → ℂ) →ₗ[ℂ] ℂ) :=
  Classical.choose (jet_family_sumSquares (rawGroupJetWeight D g) (rawGroupJetLinear D g))

theorem groupJet_compression (D : ClassDRationalDesign) (g : HelperGroup D)
    (u v : Fin (helperGroupOrder D g.val) → ℂ) :
    (∑ h : RawGroupSlot D g,rawGroupJetWeight D g h*rawGroupJetLinear D g h u*
      rawGroupJetLinear D g h v) =
    ∑ s,groupJetWeight D g s*groupJetLinear D g s u*groupJetLinear D g s v := by
  simpa only [groupJetWeight,groupJetLinear,one_mul] using
    Classical.choose_spec (jet_family_sumSquares (rawGroupJetWeight D g) (rawGroupJetLinear D g)) u v

theorem groupJet_kernel_eq (D : ClassDRationalDesign) (g : HelperGroup D) (a b k : ℕ) :
    (∑ s,groupJetWeight D g s*groupJetLinear D g s (groupJetVector D g a k)*
      groupJetLinear D g s (groupJetVector D g b k)) =
    ∑ j : HelperGroupMembers D g,((D.pole j.val).atom a b k : ℂ) := by
  classical
  rw [← groupJet_compression]
  simp only [rawGroupJetWeight,rawGroupJetLinear_apply,Fintype.sum_sigma,
    ClassDRationalDesign.residueRow]
  apply Finset.sum_congr rfl
  intro j _
  exact ((D.pole j.val).atom_eq_rankOne a b k).symm

#print axioms groupJet_kernel_eq
end CatalanCore.Uniform.Decay.Machine.Lowner
