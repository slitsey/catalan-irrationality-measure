module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompileCorrect
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

open MeasureTheory Set Filter

def atomInterior (g : RootAtom) (u : ℝ) : Prop :=
  0 < (g.slope : ℝ) * u + g.intercept ∨
    g.slope = 0 ∧ g.intercept = 0 ∧ g.strict = false

theorem scaledAtom_value (g : RootAtom) (u : ℝ) :
    ((g.toScaledInt).slope : ℝ) * u + (g.toScaledInt).intercept =
      ((g.slope.den : ℝ) * (g.intercept.den : ℝ)) *
        ((g.slope : ℝ) * u + g.intercept) := by
  have hsd : (g.slope.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.slope.den_ne_zero
  have hid : (g.intercept.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.intercept.den_ne_zero
  simp only [RootAtom.toScaledInt, Int.cast_mul, Int.cast_natCast]
  rw [Rat.cast_def g.slope, Rat.cast_def g.intercept]
  field_simp
  <;> ring

theorem scaledAtom_slope_zero (g : RootAtom) : g.toScaledInt.slope = 0 ↔ g.slope = 0 := by
  have hd : (g.intercept.den : ℤ) ≠ 0 := by exact_mod_cast g.intercept.den_ne_zero
  simp [RootAtom.toScaledInt, mul_eq_zero, hd, Rat.num_eq_zero]

theorem scaledAtom_intercept_zero (g : RootAtom) : g.toScaledInt.intercept = 0 ↔ g.intercept = 0 := by
  have hd : (g.slope.den : ℤ) ≠ 0 := by exact_mod_cast g.slope.den_ne_zero
  simp [RootAtom.toScaledInt, mul_eq_zero, hd, Rat.num_eq_zero]

theorem scaledAtom_interior (g : RootAtom) (u : ℝ) :
    g.toScaledInt.interior u ↔ atomInterior g u := by
  have hs : (0 : ℝ) < (g.slope.den : ℝ) * (g.intercept.den : ℝ) :=
    mul_pos (Nat.cast_pos.mpr g.slope.den_pos) (Nat.cast_pos.mpr g.intercept.den_pos)
  unfold RootIntAtom.interior atomInterior
  rw [scaledAtom_value, mul_pos_iff_of_pos_left hs,
    scaledAtom_slope_zero, scaledAtom_intercept_zero]
  rfl

theorem atomInterior_holds (g : RootAtom) (u : ℝ)
    (haway : g.slope = 0 ∨ u ≠ ((-g.intercept / g.slope : ℚ) : ℝ)) :
    atomInterior g u ↔ g.holds u := by
  by_cases hs : g.slope = 0
  · by_cases hi : g.intercept = 0
    · cases ht : g.strict <;> simp [atomInterior, RootAtom.holds, hs, hi, ht]
    · have hiR : (g.intercept : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hi
      have hsign : (0 : ℝ) < g.intercept ↔ (0 : ℝ) ≤ g.intercept :=
        ⟨le_of_lt, fun h => lt_of_le_of_ne h hiR.symm⟩
      cases ht : g.strict <;> simp [atomInterior, RootAtom.holds, hs, hi, ht, hsign]
  · have hu : u ≠ ((-g.intercept / g.slope : ℚ) : ℝ) := haway.resolve_left hs
    have hsR : (g.slope : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hs
    have hv : (g.slope : ℝ) * u + g.intercept ≠ 0 := by
      intro hz
      apply hu
      push_cast
      apply (eq_div_iff hsR).mpr
      nlinarith
    have hsign : 0 < (g.slope : ℝ) * u + g.intercept ↔
        0 ≤ (g.slope : ℝ) * u + g.intercept :=
      ⟨le_of_lt, fun h => lt_of_le_of_ne h hv.symm⟩
    cases ht : g.strict <;> simp [atomInterior, RootAtom.holds, hs, ht, hsign]

theorem scaledAtom_interior_ae (g : RootAtom) :
    ∀ᵐ u : ℝ, g.toScaledInt.interior u ↔ g.holds u := by
  filter_upwards [volume.ae_ne (((-g.intercept / g.slope : ℚ) : ℝ))] with u hu
  exact (scaledAtom_interior g u).trans (atomInterior_holds g u (Or.inr hu))

theorem scaledAtom_interior_inv_ae (g : RootAtom) :
    ∀ᵐ x : ℝ, g.toScaledInt.interior x⁻¹ ↔ g.holds x⁻¹ := by
  filter_upwards [volume.ae_ne (((-g.intercept / g.slope : ℚ) : ℝ)⁻¹)] with x hx
  have hi : x⁻¹ ≠ ((-g.intercept / g.slope : ℚ) : ℝ) := by
    intro he
    apply hx
    simpa only [inv_inv] using congrArg (fun z : ℝ => z⁻¹) he
  exact (scaledAtom_interior g x⁻¹).trans (atomInterior_holds g x⁻¹ (Or.inr hi))

/-- Clipping a finite conjunction is exact for its open interiors. -/
theorem clipFold_mem (gs : List RootAtom) (i : RootIntInterval)
    (hl : 0 < i.lower.den) (hr : 0 < i.upper.den) (u : ℝ) :
    let out := gs.foldl (fun j g => j.restrict g.toScaledInt) i
    u ∈ Ioo (out.lower.toRat : ℝ) (out.upper.toRat : ℝ) ↔
      u ∈ Ioo (i.lower.toRat : ℝ) (i.upper.toRat : ℝ) ∧
        ∀ g ∈ gs, g.toScaledInt.interior u := by
  dsimp only
  induction gs generalizing i with
  | nil => simp
  | cons g gs ih =>
      have hn := i.restrict_bounds g.toScaledInt hl hr
      have hm := i.restrict_mem_iff g.toScaledInt hl hr u
      dsimp only at hm
      rw [List.foldl_cons, ih (i.restrict g.toScaledInt) hn.1 hn.2.1, hm]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact and_assoc

theorem guardedClip_mem (lo hi : ℚ) (gs : List RootAtom) (u : ℝ) :
    u ∈ Ioo ((guardedClip lo hi gs).lower.toRat : ℝ)
      ((guardedClip lo hi gs).upper.toRat : ℝ) ↔
      u ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ ∀ g ∈ gs, g.toScaledInt.interior u := by
  let initial : RootIntInterval := ⟨RootFraction.ofRat lo, RootFraction.ofRat hi⟩
  have hl : 0 < initial.lower.den := by
    change (0 : ℤ) < (lo.den : ℤ)
    exact_mod_cast lo.den_pos
  have hr : 0 < initial.upper.den := by
    change (0 : ℤ) < (hi.den : ℤ)
    exact_mod_cast hi.den_pos
  have h := clipFold_mem gs initial hl hr u
  have hlo : initial.lower.toRat = lo := Rat.num_divInt_den lo
  have hhi : initial.upper.toRat = hi := Rat.num_divInt_den hi
  simpa only [guardedClip, hlo, hhi] using h

/-- The exact guard conjunction and the clipped open interval differ at finitely many seams. -/
theorem guardedClip_mem_ae (lo hi : ℚ) (gs : List RootAtom) :
    ∀ᵐ u : ℝ, (u ∈ Ioo ((guardedClip lo hi gs).lower.toRat : ℝ)
      ((guardedClip lo hi gs).upper.toRat : ℝ)) ↔
      u ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard gs u := by
  have hall : ∀ᵐ u : ℝ, ∀ g ∈ gs, g.toScaledInt.interior u ↔ g.holds u := by
    induction gs with
    | nil => exact Eventually.of_forall (by simp)
    | cons g gs ih =>
        filter_upwards [scaledAtom_interior_ae g, ih] with u hg hgs
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hg
        · exact hgs a ha
  filter_upwards [hall] with u hu
  rw [guardedClip_mem]
  apply and_congr Iff.rfl
  constructor
  · intro h g hg
    exact (hu g hg).mp (h g hg)
  · intro h g hg
    exact (hu g hg).mpr (h g hg)

theorem guardedClip_mem_inv_ae (lo hi : ℚ) (gs : List RootAtom) :
    ∀ᵐ x : ℝ, (x⁻¹ ∈ Ioo ((guardedClip lo hi gs).lower.toRat : ℝ)
      ((guardedClip lo hi gs).upper.toRat : ℝ)) ↔
      x⁻¹ ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard gs x⁻¹ := by
  have hall : ∀ᵐ x : ℝ, ∀ g ∈ gs, g.toScaledInt.interior x⁻¹ ↔ g.holds x⁻¹ := by
    induction gs with
    | nil => exact Eventually.of_forall (by simp)
    | cons g gs ih =>
        filter_upwards [scaledAtom_interior_inv_ae g, ih] with x hg hgs
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hg
        · exact hgs a ha
  filter_upwards [hall] with x hx
  rw [guardedClip_mem]
  apply and_congr Iff.rfl
  constructor
  · intro h g hg
    exact (hx g hg).mp (h g hg)
  · intro h g hg
    exact (hx g hg).mpr (h g hg)

#print axioms guardedClip_mem_ae

end CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
