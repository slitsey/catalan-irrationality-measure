module

public import CatalanCore.Frame.Spec
public import CatalanMeasure.Parametric.Polynomial
public import OAI.NumberTheory.Catalan.Estimates.Contract

@[expose] public section

namespace CatalanCore.GNV

open Polynomial CatalanMeasure.Parametric

/-- The native G family at a design `P` and stride `stride`: members are the
positive multiples `M` of the stride, the polynomial is the Catalan determinant
polynomial at dilation `M / stride`, and the scale is `M` itself (as in the Lai
and Krisman prime-dilation families). -/
noncomputable def gFamily (P : Parameters) (stride : ℕ) : PolyFamily where
  const := OAI.InternalCatalan.catalan
  ι := ℕ
  deg := fun M => P.n (M / stride) - P.g (M / stride)
  Adm := fun M => 0 < M ∧ stride ∣ M
  Q := fun M => deltaPoly P (M / stride)

/-- The G239 design `S₄` at stride four. -/
def g239 : Parameters := ⟨232, 35, 12, 21, 15⟩

noncomputable abbrev g239Family : PolyFamily := gFamily g239 4

theorem gFamily_adm (P : Parameters) {s N : ℕ} (hs : 0 < s) (hN : 0 < N) :
    (gFamily P s).Adm (s * N) :=
  ⟨Nat.mul_pos hs hN, dvd_mul_right _ _⟩

theorem gFamily_evalQ (P : Parameters) {s : ℕ} (hs : 0 < s) (N : ℕ) (x : ℚ) :
    (gFamily P s).evalQ (s * N) x = determinantRat P x N := by
  unfold PolyFamily.evalQ gFamily
  simp only [Nat.mul_div_cancel_left N hs]
  exact eval_deltaPoly P x N

theorem g239_admissible : Admissible g239 := by decide

end CatalanCore.GNV
