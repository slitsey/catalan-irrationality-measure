module
public import CatalanCore.Uniform.Decay.Machine.Lowner.BlockPrimitive
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

theorem zero_doublePrimitive (z : ℂ) : (0 : RatFun).doublePrimitive z = 0 := by
  simpa [simpleSum] using simpleSum_doublePrimitive (∅ : Finset Unit) (fun _ => 0) (fun _ => 0) z

theorem stripField_potential (z : ℂ) : stripField.potential z = (2 * Real.pi * |z.im| : ℝ) := by
  simp [EPField.potential, EPField.Vpp, stripField, present_eval, zero_doublePrimitive]

theorem atomField_re (D : ClassDRationalDesign) (pt : ℕ → ℝ) (x : ℝ) :
    ((atomField D).potential (x : ℂ)).re = 2 * (frozen D).potential pt (x : ℂ) := by
  simp only [EPField.potential, EPField.Vpp, atomField, present_eval,
    Rat.cast_zero, zero_mul, add_zero]
  rw [threeBlocks_doublePrimitive]
  simp only [Complex.add_re]
  rw [blockSecond_re _ _ pt, blockSecond_re _ _ pt, blockSecond_re _ _ pt]
  have hadd (A B : PiecewiseMeasure) : (A ++ B).potential pt (x : ℂ) =
      A.potential pt (x : ℂ) + B.potential pt (x : ℂ) := by simp [PiecewiseMeasure.potential]
  simp only [frozen, hadd]
  ring

#print axioms zero_doublePrimitive
#print axioms stripField_potential
#print axioms atomField_re
end CatalanCore.Uniform.Decay.Machine.Lowner

