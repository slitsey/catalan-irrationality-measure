module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Reflection

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open scoped ComplexConjugate

theorem affine_range_real {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∈ (affineLeg a b hab).range) : z.im = 0 ∧ z.re ∈ Icc a b := by
  obtain ⟨t,ht,rfl⟩ := hz
  simp only [affineLeg,add_im,ofReal_im,mul_im,mul_zero,add_zero,zero_mul,add_re,ofReal_re,mul_re,sub_zero]
  constructor
  · trivial
  · constructor <;> nlinarith [ht.1,ht.2]

theorem affine_arc_real {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∈ (affineLeg a b hab).arc) : z.im = 0 ∧ z.re ∈ Ioo a b := by
  obtain ⟨t,ht,rfl⟩ := hz
  simp only [affineLeg,add_im,ofReal_im,mul_im,mul_zero,add_zero,zero_mul,add_re,ofReal_re,mul_re,sub_zero]
  constructor
  · trivial
  · constructor <;> nlinarith [ht.1,ht.2]

theorem affine_arc_disjoint_range {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsep : b ≤ c ∨ d ≤ a) :
    Disjoint (affineLeg a b hab).arc (affineLeg c d hcd).range := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hs := (affine_arc_real hab hz).2
  have ht := (affine_range_real hcd hw).2
  rcases hsep with h | h <;> linarith [hs.1,hs.2,ht.1,ht.2]

theorem reflectLeg_range (L : AnalyticLeg) : (reflectLeg L).range = conj '' L.range := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨L.γ (t : ℂ),⟨t,ht,rfl⟩,?_⟩
    simp [reflectLeg,conjugateFunction,Function.comp_def]
  · rintro ⟨w,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,by simp [reflectLeg,conjugateFunction,Function.comp_def]⟩

theorem reflectLeg_arc (L : AnalyticLeg) : (reflectLeg L).arc = conj '' L.arc := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨L.γ (t : ℂ),⟨t,ht,rfl⟩,?_⟩
    simp [reflectLeg,conjugateFunction,Function.comp_def]
  · rintro ⟨w,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,by simp [reflectLeg,conjugateFunction,Function.comp_def]⟩

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.affine_arc_disjoint_range
