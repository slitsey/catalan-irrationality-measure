module

public import CatalanCore.Uniform.Root.ClassDRow2Measure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Field
public import CatalanCore.Uniform.Decay.Machine.Lowner.KeptSimple

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Shape

/-- The actual rational carrier of the row-2 family, at its physical rank scale. -/
noncomputable abbrev design (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) : ClassDRationalDesign :=
  let data := chiThreeShiftPi2Over9CarrierData s hs
  armRationalCarrier (chiThreeShiftPi2Over9Arm s) data.covers data.lattice

theorem design_family (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    (design s hs).familyOf =
      (armOrderOneCarrier (chiThreeShiftPi2Over9Arm s) (chiThreeShiftPi2Over9CarrierData s hs)).familyOf := rfl

theorem design_scale (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    (design s hs).toClassDDesign.nativeScale =
      (armOrderOneCarrier (chiThreeShiftPi2Over9Arm s) (chiThreeShiftPi2Over9CarrierData s hs)).nativeScale := rfl

/-- Block supports and densities: common [0,1] with step 1; the two border
blocks [1,307/255] with step 2, residues 0 and 1. -/
theorem design_blocks (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    (design s hs).blocks = altGeom (52/255) (by norm_num) := by
  change altGeom _ _ = altGeom _ _
  congr 1
  rcases hs with rfl | rfl <;> decide +kernel

theorem design_stride (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) : (design s hs).stride = 59160 := rfl

theorem design_poleCount (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) : (design s hs).poleCount = 2 := by
  rcases hs with rfl | rfl <;> decide +kernel

/-- Two simple arms: offsets s and 1, weights +1 and -1, head rates 0 and 59/232. -/
theorem design_poles (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    ∀ j : Fin (design s hs).poleCount,
      ((design s hs).pole j).offset = (if j.val = 0 then s else 1) ∧
      ((design s hs).pole j).order = 1 ∧
      ((design s hs).pole j).weight = (if j.val = 0 then 1 else -1) ∧
      ((design s hs).pole j).headRate = (if j.val = 0 then 0 else 59/232) ∧
      ((design s hs).pole j).headError = 0 := by
  have ht : (chiThreeShiftPi2Over9Arm s).collectedTerms = [(s,1,1),(1,1,-1)] := by
    rcases hs with rfl | rfl <;> decide +kernel
  have hmode : armCarrierMode (chiThreeShiftPi2Over9Arm s) =
      ⟨(6032/59160)/(1+6032/59160),[(1,(15045/59160)/(1+6032/59160))]⟩ := rfl
  intro ⟨j,hj⟩
  have hj' : j < 2 := by simpa only [design_poleCount] using hj
  dsimp only [design,armRationalCarrier]
  interval_cases j <;> rcases hs with rfl | rfl
  all_goals norm_num [armCarrierPole,armCarrierTerm,ht,hmode,armModeRankMove,
    CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmMode.moveOf]
theorem design_mass (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    (design s hs).blocks.totalMass = 281/255 := by
  rw [design_blocks]
  decide +kernel

/-- The moving heads are exactly 0 and 15045*r, with no rounding error. -/
theorem design_heads (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) (r : ℕ)
    (j : Fin (design s hs).poleCount) :
    ((design s hs).pole j).head r = if j.val = 0 then 0 else 15045*r := by
  have hh := (design s hs).head_close r j
  rw [(design_poles s hs j).2.2.2.1,(design_poles s hs j).2.2.2.2,design_stride] at hh
  split_ifs with hj
  · simp only [hj,ite_true,Rat.cast_zero,zero_mul,sub_zero,Nat.cast_nonneg,abs_of_nonneg] at hh
    exact_mod_cast (le_antisymm hh (Nat.cast_nonneg _))
  · simp only [hj,ite_false] at hh
    have he := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
    have he' : (((design s hs).pole j).head r : ℝ) = (15045*r : ℕ) := by
      push_cast at he ⊢
      norm_num at he
      nlinarith
    exact_mod_cast he'

/-- The EP has one species and one plane, mass 281/255, unit charges, and
three ordinary grids: two step-1 arms and the step-1 common probe. -/
theorem design_ep_data (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    (ep (design s hs)).nSp = 1 ∧ (ep (design s hs)).nPl = 1 ∧
    ((ep (design s hs)).species 0).mass = 281/255 ∧
    ((ep (design s hs)).species 0).cosets.length = 3 ∧
    ∀ cs ∈ ((ep (design s hs)).species 0).cosets, cs.jetOrd = 0 ∧ cs.step = 1 := by
  refine ⟨rfl,rfl,design_mass s hs,?_,?_⟩
  · have hhead := two_head_injective (design_poleCount s hs) (59/232) (by norm_num)
      (fun j => ((design s hs).pole j).headRate) (fun j => (design_poles s hs j).2.2.2.1)
    have hc : Fintype.card (Helper (design s hs)) = 2 := by
      have hh := sum_keptHelpers_order_one (design s hs)
        (fun j => (design_poles s hs j).2.1) hhead (fun _ => (1 : ℕ))
      simpa [Helper, design_poleCount] using hh
    change (helperCosets (design s hs) ++ probeCosets (design s hs)).length = 3
    simp only [List.length_append, helperCosets, List.length_ofFn, probeCosets, hc]
    rw [design_blocks]
    rfl
  · intro cs hcs
    change cs ∈ helperCosets (design s hs) ++ probeCosets (design s hs) at hcs
    rcases List.mem_append.mp hcs with hcs | hcs
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs
      exact ⟨rfl, rfl⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcs
      constructor
      · rfl
      · change ((design s hs).blocks.common.block i).d = 1
        revert i
        rw [design_blocks]
        intro i _ _
        rfl
/-- The measure consumer keeps exactly the positive-rank members of the same carrier. -/
theorem design_positiveFamily (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    classDPositiveFamily (design s hs).toClassDDesign = classDPositiveFamily
      (armOrderOneCarrier (chiThreeShiftPi2Over9Arm s) (chiThreeShiftPi2Over9CarrierData s hs)) := rfl

/-- Restricting admissibility preserves scaled decay on the same polynomials and scale. -/
theorem scaledDecay_positive (F : ClassDDesign) {d : ℕ} {rate rho : ℝ}
    (h : HasScaledDecayD F.familyOf F.nativeScale d rate rho) :
    HasScaledDecayD (classDPositiveFamily F) F.nativeScale d rate rho := by
  intro eps heps
  obtain ⟨r,hr⟩ := h eps heps
  exact ⟨r,fun i hi => hr i hi.2⟩

/-- Four-decimal constants with a strict margin below the requested measure 8.649. -/
theorem relaxed_constants :
    0 < (40135/10000 : ℝ) - 99832007843881/32339127744000 ∧
    (80129/10000 : ℝ) / ((40135/10000 : ℝ) - 99832007843881/32339127744000) < 8.649 ∧
    (40135/10000 : ℝ) < 869938609069653859/216750000000000000 ∧
    (80126871078091/10000000000000 : ℝ) < 80129/10000 := by norm_num
#print axioms design_family
#print axioms design_blocks
#print axioms design_poles
#print axioms design_heads
#print axioms design_ep_data
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root







