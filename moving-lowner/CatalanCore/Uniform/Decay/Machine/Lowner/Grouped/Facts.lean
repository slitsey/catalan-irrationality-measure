module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Geometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class

theorem helper_floor (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) :
    ⌊helperCoordinate D x q⌋=helperInteger D x q := by
  rw [helperCoordinate,Int.floor_intCast_add]
  have ho := keptOffset_range D (groupedResidueHelper D q)
  rw [Int.floor_eq_zero_iff.mpr ⟨by linarith [ho.1],ho.2⟩,add_zero]

theorem helperCoordinate_ne_int (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) (m : ℤ) :
    helperCoordinate D x q≠(m : ℚ) := by
  intro he
  have hi := congrArg (fun r : ℚ => ⌊r⌋) he
  rw [helper_floor,Int.floor_intCast] at hi
  have ho := keptOffset_range D (groupedResidueHelper D q)
  have hz : keptOffset D (groupedResidueHelper D q)=0 := by
    simpa [helperCoordinate,hi] using he
  rw [hz] at ho
  norm_num at ho

theorem helperPoint_ne_nat (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) (m : ℕ) :
    helperPoint D x q≠(m : ℂ) := by
  intro he
  apply helperCoordinate_ne_int D x q (m : ℤ)
  unfold helperPoint at he
  exact_mod_cast he

theorem helperCoordinate_injective (D : ClassDRationalDesign) (x : ℝ) :
    Function.Injective (helperCoordinate D x) := by
  intro q w he
  have hI := congrArg (fun r : ℚ => ⌊r⌋) he
  simp only [helper_floor] at hI
  have hH : keptOffset D (groupedResidueHelper D q)=keptOffset D (groupedResidueHelper D w) := by
    simpa only [helperCoordinate,hI,add_right_inj] using he
  have hs := keptOffset_injective D hH
  have ht : (⟨q.1,q.2.2⟩ : GroupHelper D)=⟨w.1,w.2.2⟩ := groupHelperKept_injective D hs
  have hg : q.1=w.1 := congrArg (fun h : GroupHelper D => h.1) ht
  have hl : q.2.2.val=w.2.2.val := congrArg (fun h : GroupHelper D => h.2.val) ht
  rcases q with ⟨g,k,s⟩
  rcases w with ⟨g',k',s'⟩
  dsimp only at hg hl
  subst g'
  have hss : s=s' := Fin.ext hl
  subst s'
  have hIR := congrArg (fun v : ℤ => (v : ℝ)) hI
  have hkR : (k : ℝ)=(k' : ℝ) := by
    unfold helperInteger at hIR
    split_ifs at hIR <;> push_cast at hIR <;>
      simp only [residueCenter_re] at * <;> nlinarith
  have hk : k=k' := by exact_mod_cast hkR
  subst k'
  rfl

#print axioms helperCoordinate_injective
end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
