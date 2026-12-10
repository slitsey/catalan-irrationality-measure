module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SystemUnion

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set

theorem singleSystem_support (L : AnalyticLeg) (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) :
    (singleSystem L h hh).supp = L.range := by
  simp only [LegSystem.supp,singleSystem,iUnion_const]
  apply union_eq_left.mpr
  intro z hz
  rcases mem_insert_iff.mp hz with he | he
  · exact ⟨0,by norm_num,by simpa using he.symm⟩
  · exact ⟨1,by norm_num,by simpa using (mem_singleton_iff.mp he).symm⟩

theorem unionSystem_support {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : LegSystem ι) (R : LegSystem κ) (hSR hRS) :
    (unionSystem S R hSR hRS).supp = S.supp ∪ R.supp := by
  ext z
  simp [LegSystem.supp,unionSystem]
  tauto

end CatalanCore.Uniform.Decay.Machine.LownerSheet
