module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineDigitScaleSound
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineDigitScaleSound

public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

private def affineValueCoeff (linear : Bool) (a : AffineDigit) : ℤ :=
  if linear then a.value.2 else a.value.1

private theorem affineValueCoeff_plus (linear : Bool) (a b : AffineDigit) :
    affineValueCoeff linear (a.plus b) = affineValueCoeff linear a + affineValueCoeff linear b := by
  cases linear <;> rfl

private theorem affineValueCoeff_zero (linear : Bool) :
    affineValueCoeff linear AffineDigit.zero = 0 := by
  cases linear <;> rfl

private theorem dvd_affineValue_fold {α : Type} (linear : Bool) (d : ℤ)
    (digit : α → AffineDigit) (xs : List α)
    (h : ∀ a ∈ xs, d ∣ affineValueCoeff linear (digit a)) (start : AffineDigit)
    (hStart : d ∣ affineValueCoeff linear start) :
    d ∣ affineValueCoeff linear (xs.foldl (fun v a => v.plus (digit a)) start) := by
  induction xs generalizing start with
  | nil => exact hStart
  | cons a as ih =>
    rw [List.foldl_cons]
    refine ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ ?_
    rw [affineValueCoeff_plus]
    exact dvd_add hStart (h a List.mem_cons_self)

private theorem affinePrefix_value_dvd (t : AffineTerm) (n d base b dh j : ℕ)
    (hd : d = base * affineLcmRange b)
    (hPole : ∀ k < n, t.phase.den * k + t.phase.num.natAbs ∣ base)
    (gap : ℤ) (hGap : gap ∣ (affineLcmRange b : ℤ)) (linear : Bool) :
    gap ∣ affineValueCoeff linear ((affinePrefix n d dh t)[j]?.getD AffineDigit.zero) := by
  let a : TwoCoefficients :=
    (t.weight.1.num * (dh / t.weight.1.den : ℕ), t.weight.2.num * (dh / t.weight.2.den : ℕ))
  let step (k : ℕ) : AffineDigit :=
    let f := t.phase.den * k + t.phase.num.natAbs
    ⟨scaleCoeffs ((d / f : ℕ) * t.phase.den) a,
      scaleCoeffs (-((d / (f * f) : ℕ) * t.phase.den ^ 2 : ℤ)) a⟩
  change gap ∣ affineValueCoeff linear
    ((affineScan (fun v k => v.plus (step k)) AffineDigit.zero (List.range n))[j]?.getD AffineDigit.zero)
  rw [affineScan_eq, List.getElem?_scanl, List.length_range]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj, Option.getD_some]
    apply dvd_affineValue_fold
    · intro k hk
      let f := t.phase.den * k + t.phase.num.natAbs
      have hf : f ∣ base := hPole k (List.mem_range.mp (List.mem_of_mem_take hk))
      have hDiv : d / f = affineLcmRange b * (base / f) := by
        rw [hd, Nat.mul_comm base, Nat.mul_div_assoc _ hf]
      have hG : gap ∣ (d / f : ℕ) := by
        rw [hDiv, Nat.cast_mul]
        exact hGap.trans (dvd_mul_right _ _)
      cases linear <;> change gap ∣ (((d / f : ℕ) : ℤ) * t.phase.den * _) <;>
        exact (hG.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    · simp [affineValueCoeff_zero]
  · simp [hj, affineValueCoeff_zero]

/-- The label factor in the strict digit scale survives the pole divisions.
The weighted prefix difference is exactly divisible by each signed gap
with absolute value in the emitted label range. -/
theorem affineWindow_value_gap_dvd (sources : List AffineTerm) (offsets : List ℤ)
    (n d base b dh i j : ℕ) (hd : d = base * affineLcmRange b)
    (hPole : ∀ t ∈ sources, ∀ k < n, t.phase.den * k + t.phase.num.natAbs ∣ base)
    (hIJ : i ≠ j) (hBound : ((j : ℤ) - (i : ℤ)).natAbs ≤ b) (linear : Bool) :
    let ds := (sources.map (affinePrefix n d dh)).zip offsets
    let digit (k : ℕ) := ds.foldl (fun total (src, offset) =>
      total.plus (src[min n ((k : ℤ) + offset).toNat]?.getD AffineDigit.zero)) AffineDigit.zero
    let gap := (j : ℤ) - (i : ℤ)
    gap ∣ affineValueCoeff linear (digit j) - affineValueCoeff linear (digit i) := by
  dsimp only
  let gap : ℤ := (j : ℤ) - (i : ℤ)
  have hpos : 0 < gap.natAbs := Int.natAbs_pos.mpr (by dsimp [gap]; omega)
  have hGap : gap ∣ (affineLcmRange b : ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using dvd_affineLcmRange hpos hBound
  have hAt (k : ℕ) :
      gap ∣ affineValueCoeff linear (((sources.map (affinePrefix n d dh)).zip offsets).foldl
        (fun total (src, offset) => total.plus
          (src[min n ((k : ℤ) + offset).toNat]?.getD AffineDigit.zero)) AffineDigit.zero) := by
    apply dvd_affineValue_fold
    · intro pair hp
      obtain ⟨t, ht, he⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rw [← he]
      exact affinePrefix_value_dvd _ _ _ _ _ _ _ hd (hPole t ht) _ hGap _
    · simp [affineValueCoeff_zero]
  exact dvd_sub (hAt j) (hAt i)

#print axioms affineWindow_value_gap_dvd

end CatalanCore.Uniform.Content.Generic.UR
