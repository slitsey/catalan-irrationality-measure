module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Data
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

/-- Resolve the crossing and the sorted endpoints of each arm in a fixed set of places. -/
noncomputable def resolve (D : ClassDRationalDesign) (x₀ : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then x₀ else
  if hj : l - 1 < D.poleCount then min x₀ (-((D.pole ⟨l - 1, hj⟩).headRate : ℝ)) else
  if hj : l - 1 - D.poleCount < D.poleCount then
    max x₀ (-((D.pole ⟨l - 1 - D.poleCount, hj⟩).headRate : ℝ)) else 0

@[simp] theorem resolve_crossing (D : ClassDRationalDesign) (x₀ : ℝ) : resolve D x₀ 0 = x₀ := by
  simp [resolve]

@[simp] theorem resolve_lo (D : ClassDRationalDesign) (x₀ : ℝ) (j : Fin D.poleCount) :
    resolve D x₀ (1 + j.val) = min x₀ (-((D.pole j).headRate : ℝ)) := by
  simp [resolve, Nat.add_sub_cancel_left, j.isLt]

@[simp] theorem resolve_hi (D : ClassDRationalDesign) (x₀ : ℝ) (j : Fin D.poleCount) :
    resolve D x₀ (1 + D.poleCount + j.val) = max x₀ (-((D.pole j).headRate : ℝ)) := by
  have h0 : 1 + D.poleCount + j.val ≠ 0 := by omega
  have h1 : ¬1 + D.poleCount + j.val - 1 < D.poleCount := by omega
  have h2 : 1 + D.poleCount + j.val - 1 - D.poleCount = j.val := by omega
  simp only [resolve, if_neg h0, dif_neg h1, h2, dif_pos j.isLt]

end CatalanCore.Uniform.Decay.Machine.Lowner
