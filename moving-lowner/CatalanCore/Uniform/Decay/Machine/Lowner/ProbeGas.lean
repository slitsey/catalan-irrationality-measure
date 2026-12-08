module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GasDensity
public import CatalanCore.Uniform.Decay.Machine.Lowner.ProbeProperties
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Compare
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped BigOperators

noncomputable def memberProbeEquiv (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2)
    {n : ℕ} (hn : 0<n) (hs : D.toClassDDesign.nativeScale i=n) :
    ↥(D.toClassDDesign.probeNodes i T) ≃ ↥(memberProbeSites D i T n hs) := by
  classical
  apply Equiv.ofBijective (fun j => ⟨memberProbeSite D i T n hs j,
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
  constructor
  · intro j l he
    exact memberProbeSite_injective D i T hn hs (congrArg Subtype.val he)
  · intro s
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp s.2
    exact ⟨j,Subtype.ext he⟩

theorem memberProbeSite_point (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2)
    (n : ℕ) (hs : D.toClassDDesign.nativeScale i=n) (j : ↥(D.toClassDDesign.probeNodes i T)) :
    (memberProbeSite D i T n hs j).1=(j.val : ℂ)/(n : ℂ) := by
  unfold memberProbeSite
  exact probeSite_point D n _

theorem probeSite_atomDensity (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    {n : ℕ} (hn : 0<n) (j : ↥(D.blocks.common.nodes n)) :
    probeGasWeight D pt ρ n j.val=atomDensity D pt ρ n (probeSite D n j) := by
  have hv : (probeSite D n j).2.1 < (helperCosets D++probeCosets D).length := by
    simpa only [probeSite,ep] using probeSlot_lt D 0 (probeBlock D n j)
  have him : (probeSite D n j).1.im=0 := by simp [probeSite]
  rw [atomDensity_eq D pt ρ n _ him hv]
  exact probeGasWeight_eq_atom D pt ρ n j.val _ (probeSite_point D n j) hv (probeSite_probeInd D hn j 0)

set_option backward.isDefEq.respectTransparency false in
theorem memberProbeSite_atomDensity (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (i : D.familyOf.ι) (T : Finset i.2) {n : ℕ} (hn : 0<n)
    (hs : D.toClassDDesign.nativeScale i=n) (j : ↥(D.toClassDDesign.probeNodes i T)) :
    probeGasWeight D pt ρ n j.val=atomDensity D pt ρ n (memberProbeSite D i T n hs j) := by
  have hsub : D.toClassDDesign.probeNodes i T ⊆ D.toClassDDesign.common i := by
    rw [D.toClassDDesign.probeNodes_eq_sdiff]
    exact Finset.sdiff_subset
  let j' : ↥(D.blocks.common.nodes n) := ⟨j.val,member_common_grid D i hs (hsub j.2)⟩
  change probeGasWeight D pt ρ n j'.val=atomDensity D pt ρ n (probeSite D n j')
  exact probeSite_atomDensity D pt ρ (n := n) hn j'

theorem memberProbeSites_atom_product (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (i : D.familyOf.ι) (T : Finset i.2) {n : ℕ} (hn : 0<n)
    (hs : D.toClassDDesign.nativeScale i=n) :
    (∏ s ∈ memberProbeSites D i T n hs,atomDensity D pt ρ n s) =
      ∏ a ∈ D.toClassDDesign.probeNodes i T,probeGasWeight D pt ρ n a := by
  classical
  rw [memberProbeSites,Finset.prod_image (fun _ _ _ _ he => memberProbeSite_injective D i T hn hs he)]
  simp_rw [← memberProbeSite_atomDensity D pt ρ i T hn hs]
  exact Finset.prod_coe_sort _ _

theorem configInteraction_probeSites (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ)
    (i : D.familyOf.ι) (T : Finset i.2) {n k : ℕ} (hn : 0<n)
    (hs : D.toClassDDesign.nativeScale i=n) (q : Fin k → ArcLabel D) :
    configInteraction D γ x n (D.toClassDDesign.probeNodes i T) q =
      interaction (fun (_ : Unit) (_ : Fin k ⊕ ↥(memberProbeSites D i T n hs)) => (1 : ℝ))
        (fun _ => Prod.fst ∘ Sum.elim (configSite D γ x n ∘ q) Subtype.val) := by
  classical
  let E := (Equiv.refl (Fin k)).sumCongr (memberProbeEquiv D i T hn hs)
  let Z : Fin k ⊕ ↥(memberProbeSites D i T n hs) → ℂ :=
    Prod.fst ∘ Sum.elim (configSite D γ x n ∘ q) Subtype.val
  have hZ : Z ∘ E=Sum.elim (scaledConfig D γ x n ∘ q)
      (fun a : ↥(D.toClassDDesign.probeNodes i T) => (a.val : ℂ)/(n : ℂ)) := by
    funext a
    rcases a with a|a
    · rfl
    · change (memberProbeSite D i T n hs a).1=(a.val : ℂ)/(n : ℂ)
      exact memberProbeSite_point D i T n hs a
  have hh := unit_interaction_equiv E Z
  rw [hZ] at hh
  exact hh

end CatalanCore.Uniform.Decay.Machine.Lowner


