module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root.Design

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root
open CatalanCore.Uniform.Decay.Class

/-- The four arm endpoints in the EP frame are explicit: the stationary arm
joins x to zero, and the moving arm joins x to -59/232. -/
theorem design_frame (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) (x : ℝ) :
    resolve (design s hs) x 0 = x ∧
    resolve (design s hs) x 1 = min x 0 ∧
    resolve (design s hs) x 2 = min x (-((59/232 : ℚ) : ℝ)) ∧
    resolve (design s hs) x 3 = max x 0 ∧
    resolve (design s hs) x 4 = max x (-((59/232 : ℚ) : ℝ)) := by
  let j0 : Fin (design s hs).poleCount := ⟨0,by rw [design_poleCount]; norm_num⟩
  let j1 : Fin (design s hs).poleCount := ⟨1,by rw [design_poleCount]; norm_num⟩
  have hr0 : ((design s hs).pole j0).headRate = 0 := by
    simpa only [j0,Fin.val_mk,ite_true] using (design_poles s hs j0).2.2.2.1
  have hr1 : ((design s hs).pole j1).headRate = 59/232 := by
    simpa only [j1,Fin.val_mk,show ¬(1 : ℕ)=0 by decide,ite_false] using (design_poles s hs j1).2.2.2.1
  have h0 := resolve_lo (design s hs) x j0
  have h1 := resolve_lo (design s hs) x j1
  have h2 := resolve_hi (design s hs) x j0
  have h3 := resolve_hi (design s hs) x j1
  refine ⟨resolve_crossing _ _,?_,?_,?_,?_⟩
  · simpa only [j0,Fin.val_mk,Nat.reduceAdd,hr0,Rat.cast_zero,neg_zero] using h0
  · simpa only [j1,Fin.val_mk,Nat.reduceAdd,hr1] using h1
  · simpa only [j0,Fin.val_mk,design_poleCount,Nat.reduceAdd,hr0,Rat.cast_zero,neg_zero] using h2
  · simpa only [j1,Fin.val_mk,design_poleCount,Nat.reduceAdd,hr1] using h3

#print axioms design_frame
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root
