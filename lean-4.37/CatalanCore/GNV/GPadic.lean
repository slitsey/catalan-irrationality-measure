module

public import CatalanCore.Krisman.PrimeDilation.KrismanResidueRing
public import OAI.NumberTheory.Catalan.Estimates.PalindromicBlockInverse

@[expose] public section

namespace CatalanCore.GNV

open Polynomial CatalanCore.Krisman.PrimeDilation.Carry
open OAI.InternalCatalan (palindromicRatResidue)

variable {p : ℕ} [hp : Fact p.Prime]

theorem den_not_dvd {x : ℚ} (h : (x.den : ZMod p) ≠ 0) : ¬ p ∣ x.den :=
  fun hd => h ((ZMod.natCast_eq_zero_iff _ _).mpr hd)

theorem padicNorm_den {x : ℚ} (h : (x.den : ZMod p) ≠ 0) : padicNorm p (x.den : ℚ) = 1 :=
  padicNorm_natCast_eq_one (den_not_dvd h)

theorem mem_Zl_of_den {x : ℚ} (h : (x.den : ZMod p) ≠ 0) : x ∈ Zl p := by
  rw [mem_Zl]
  have e : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  rw [e, padicNorm.div, padicNorm_den h, div_one]
  exact padicNorm.of_int _

theorem red_eq_res {x : ℚ} (h : (x.den : ZMod p) ≠ 0) : red p x = palindromicRatResidue p x := by
  have e : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  unfold palindromicRatResidue
  conv_lhs => rw [e]
  rw [red_div (intCast_mem_Zl _) (padicNorm_den h), red_intCast, red_natCast]

open Classical in
/-- A total lift of a rational to `ℤ_[p]` (zero when not `p`-integral). -/
noncomputable def liftZ (p : ℕ) [Fact p.Prime] (x : ℚ) : ℤ_[p] :=
  if h : x ∈ Zl p then toZp p ⟨x, h⟩ else 0

theorem liftZ_map {x : ℚ} (h : x ∈ Zl p) :
    algebraMap ℤ_[p] ℚ_[p] (liftZ p x) = algebraMap ℚ ℚ_[p] x := by
  simp only [liftZ, h, dite_true]
  rfl

theorem liftZ_red {x : ℚ} (h : x ∈ Zl p) : PadicInt.toZMod (liftZ p x) = red p x := by
  rw [red_of_mem h]
  simp only [liftZ, h, dite_true]
  rfl

theorem liftZ_res {x : ℚ} (h : (x.den : ZMod p) ≠ 0) :
    PadicInt.toZMod (liftZ p x) = palindromicRatResidue p x := by
  rw [liftZ_red (mem_Zl_of_den h), red_eq_res h]

end CatalanCore.GNV
