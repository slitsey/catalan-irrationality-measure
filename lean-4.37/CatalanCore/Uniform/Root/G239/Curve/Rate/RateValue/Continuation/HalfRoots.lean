module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.UnitModels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.Identification
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfGeometry
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.FourRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open Set Complex
open scoped BigOperators

noncomputable def halfValues (t : NodeParameter) (i : Fin 3) : ℝ → ℂ := (halfModel t i).value

theorem halfPhysical_primary (u : Fin 3 → ℝ → ℂ) (i : Fin 3) (s : ℝ) :
    halfPhysical u i.castSucc s=chartPhysical i.castSucc (1/2) (5/4) 1 (u i) s := by
  have hi : i.castSucc.val<3 := i.isLt
  simp only [halfPhysical,dif_pos hi]
  have he : (⟨i.castSucc.val,hi⟩ : Fin 3)=i := by ext; rfl
  rw [he]
  unfold chartPhysical
  congr 1
  fin_cases i <;> norm_num [halfReference,Source.physicalReference]

theorem halfPhysical_last (u : Fin 3 → ℝ → ℂ) (s : ℝ) :
    halfPhysical u 3 s=rootSum (infinityPath (1/2) (5/4) 1 s)-∑ i : Fin 3, halfPhysical u i.castSucc s := by
  change rootSum (infinityPath (1/2) (5/4) 1 s)-
    (∑ i : Fin 3, (halfReference i (infinityPath (1/2) (5/4) 1 s)+(s:ℂ)^2*u i s))=_
  congr 1

theorem halfValues_first_quartic (t : NodeParameter) (i : Fin 3) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    (familyData t).G (halfPhysical (halfValues t) i.castSucc s) (infinityPath (1/2) (5/4) 1 s)=0 := by
  rw [halfPhysical_primary]
  exact (halfModel t i).physical (by norm_num) (by norm_num) s hs

theorem halfValues_first_injective (t : NodeParameter) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    Function.Injective (fun i : Fin 3 => halfPhysical (halfValues t) i.castSucc s) := by
  intro i j he
  by_contra hij
  have hmark : infinityMark i.castSucc≠infinityMark j.castSucc := by
    fin_cases i <;> fin_cases j
    all_goals norm_num at hij
    all_goals norm_num [infinityMark,AlgebraicData.a1,AlgebraicData.beta,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
  apply chart_models_ne_of_marks (halfModel t i) (halfModel t j) (by norm_num) (by norm_num) hmark s hs
  simpa only [halfPhysical_primary,halfValues] using he

theorem halfValues_complete (t : NodeParameter) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    (∀ k, (familyData t).G (halfPhysical (halfValues t) k s) (infinityPath (1/2) (5/4) 1 s)=0) ∧
      Function.Injective (fun k => halfPhysical (halfValues t) k s) ∧
      ∀ y, (familyData t).G y (infinityPath (1/2) (5/4) 1 s)=0 →
        ∃ k, y=halfPhysical (halfValues t) k s := by
  let z := infinityPath (1/2) (5/4) 1 s
  let r := fun i : Fin 3 => halfPhysical (halfValues t) i.castSucc s
  have hz : 0<z.im := infinityPath_upper _ (by norm_num) 1 hs
  have hreal (x : ℝ) : z≠(x:ℂ) := by
    intro he
    have hh := hz
    rw [he,Complex.ofReal_im] at hh
    exact (lt_irrefl (0:ℝ)) hh
  have h0 : z≠0 := by simpa using hreal 0
  have h1 : z≠1 := by simpa using hreal 1
  have hm : z≠-1 := by simpa using hreal (-1)
  have hsep := half_path_separable t (5/4) (by norm_num) 1 s hs
  obtain ⟨hroot,hne,hcover⟩ := quartic_three_completion (familyData t) z h0 h1 hm hsep r
    (halfValues_first_injective t s hs) (fun i => halfValues_first_quartic t i s hs)
  have he : halfPhysical (halfValues t) 3 s=rootSum z-∑ i, r i := halfPhysical_last _ s
  rw [← he] at hroot hne hcover
  have hf : (fun k => halfPhysical (halfValues t) k s)=Fin.snoc (α:=fun _ : Fin 4 => ℂ) r (halfPhysical (halfValues t) 3 s) := by
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · change halfPhysical (halfValues t) 3 s=Fin.snoc (α:=fun _ : Fin 4 => ℂ) r (halfPhysical (halfValues t) 3 s) (Fin.last 3)
      rw [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
      rfl
  refine ⟨?_,?_,?_⟩
  · intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · exact hroot
    · exact halfValues_first_quartic t i s hs
  · rw [hf]
    exact Fin.snoc_injective_iff.mpr ⟨halfValues_first_injective t s hs,by
      rintro ⟨i,hi⟩
      exact hne i hi.symm⟩
  · intro y hy
    rcases hcover y hy with he | ⟨i,hi⟩
    · exact ⟨3,he⟩
    · exact ⟨i.castSucc,hi⟩

#print axioms halfValues_complete
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
