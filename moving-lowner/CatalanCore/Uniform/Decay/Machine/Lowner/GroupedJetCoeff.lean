module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupedResidues
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Jet
open scoped BigOperators

theorem helperGroupOrder_le_jetOrder (D : ClassDRationalDesign) (g : HelperGroup D) :
    helperGroupOrder D g.val≤D.jetOrder := by
  classical
  unfold helperGroupOrder ClassDRationalDesign.jetOrder
  apply Finset.sup_le
  intro j _
  exact Finset.single_le_sum (f := fun i : Fin D.poleCount => (D.pole i).order)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

def groupJetIndex (D : ClassDRationalDesign) (g : HelperGroup D)
    (s : Fin (helperGroupOrder D g.val)) : Fin (D.jetOrder+1) :=
  ⟨s.val,s.isLt.trans_le (Nat.le_succ_of_le (helperGroupOrder_le_jetOrder D g))⟩

noncomputable def groupedGlobalLinear (D : ClassDRationalDesign) (h : GroupHelper D) :
    (Fin (D.jetOrder+1) → ℂ) →ₗ[ℂ] ℂ :=
  (groupJetLinear D h.1 h.2).comp (LinearMap.pi (fun s => LinearMap.proj (groupJetIndex D h.1 s)))

noncomputable def groupedJetCoeff (D : ClassDRationalDesign) (h : GroupHelper D)
    (l : Fin (D.jetOrder+1)) : ℂ :=
  groupedGlobalLinear D h (Pi.single l 1)*-((l.val.factorial : ℂ)⁻¹)

noncomputable def groupedResidueCoeff (D : ClassDRationalDesign) (q : GroupedResidueLabel D) :
    Fin (D.jetOrder+1) → ℂ := groupedJetCoeff D ⟨q.1,q.2.2⟩

private theorem normalized_kernel_derivative (s : ℚ) (hs : 0<s) (a k l : ℕ) :
    (((k : ℂ)+(s : ℂ)+(a : ℂ))⁻¹)^(l+1) = -((l.factorial : ℂ)⁻¹)*
      iteratedDeriv l (fun z : ℂ => (z-(a : ℂ))⁻¹) (-(k : ℂ)-(s : ℂ)) := by
  have hsR : 0<(s : ℝ) := by exact_mod_cast hs
  rw [← Complex.ofReal_ratCast,iteratedDeriv_inv_negative l hsR a k]
  have hf : (l.factorial : ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero l
  rw [Complex.ofReal_ratCast]
  field_simp
  <;> ring

theorem groupedResidueRow_eq_jet (D : ClassDRationalDesign) (a : ℕ) (q : GroupedResidueLabel D) :
    groupedResidueRow D a q =
      ∑ l : Fin (D.jetOrder+1),groupedResidueCoeff D q l*
        iteratedDeriv l.val (fun z : ℂ => (z-(a : ℂ))⁻¹) (groupedResidueCenter D q) := by
  classical
  let u : Fin (D.jetOrder+1) → ℂ :=
    fun l => (((q.2.1 : ℂ)+((D.pole q.1.val).offset : ℂ)+(a : ℂ))⁻¹)^(l.val+1)
  have hr : groupedResidueRow D a q=groupedGlobalLinear D ⟨q.1,q.2.2⟩ u := rfl
  rw [hr,linearForm_eq_sum_coeff]
  apply Finset.sum_congr rfl
  intro l _
  dsimp [u,groupedResidueCoeff,groupedJetCoeff,groupedResidueCenter]
  rw [normalized_kernel_derivative _ (D.pole q.1.val).offset_pos a q.2.1 l.val]
  ring

theorem groupedResidueCoeff_bound (D : ClassDRationalDesign) :
    ∃ H : ℝ,0≤H ∧ ∀ q : GroupedResidueLabel D,∀ l,‖groupedResidueCoeff D q l‖≤H := by
  classical
  let H : ℝ := 1+∑ h : GroupHelper D,∑ l : Fin (D.jetOrder+1),‖groupedJetCoeff D h l‖
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  intro q l
  let h : GroupHelper D := ⟨q.1,q.2.2⟩
  have hl : ‖groupedJetCoeff D h l‖≤∑ j : Fin (D.jetOrder+1),‖groupedJetCoeff D h j‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  have hh : (∑ j : Fin (D.jetOrder+1),‖groupedJetCoeff D h j‖)≤
      ∑ h : GroupHelper D,∑ j : Fin (D.jetOrder+1),‖groupedJetCoeff D h j‖ :=
    Finset.single_le_sum (f := fun h : GroupHelper D => ∑ j : Fin (D.jetOrder+1),‖groupedJetCoeff D h j‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ h)
  change ‖groupedJetCoeff D h l‖≤H
  dsimp [H]
  linarith

#print axioms groupedResidueRow_eq_jet
#print axioms groupedResidueCoeff_bound
end CatalanCore.Uniform.Decay.Machine.Lowner
