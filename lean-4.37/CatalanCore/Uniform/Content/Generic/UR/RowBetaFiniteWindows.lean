module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFiniteModel

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanMeasure.Parametric

/-- The cut of a half-open integer interval on a single residue
tooth, including when the window endpoint is a multiple of `p`. -/
theorem betaCeil_tooth (T p s : ℕ) (hs : s < p) :
    ⌈((T : ℚ) - s) / p⌉ = (T / p : ℕ) + if s < T % p then (1 : ℤ) else 0 := by
  have hp : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hdecomp : (T : ℚ) = ((T / p : ℕ) : ℚ) * p + (T % p : ℕ) := by
    exact_mod_cast (show T = T / p * p + T % p by
      simpa [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div T p).symm)
  have he : ((T : ℚ) - s) / p = ((T / p : ℕ) : ℚ) + (((T % p : ℕ) : ℚ) - s) / p := by
    conv_lhs => rw [hdecomp]
    field_simp [hp.ne']
    ring
  have hr : ((T % p : ℕ) : ℚ) < p := by exact_mod_cast Nat.mod_lt T (show 0 < p by omega)
  have hsq : (s : ℚ) < p := by exact_mod_cast hs
  rw [he, ← Int.cast_natCast, Int.ceil_intCast_add]
  congr 1
  by_cases h : s < T % p
  · rw [if_pos h]
    apply Int.ceil_eq_iff.mpr
    push_cast
    have hq : (s : ℚ) < (T % p : ℕ) := by exact_mod_cast h
    exact ⟨by simpa using div_pos (sub_pos.mpr hq) hp,
      (div_le_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α := ℚ) s])⟩
  · rw [if_neg h]
    apply Int.ceil_eq_iff.mpr
    push_cast
    have hq : ((T % p : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast le_of_not_gt h
    exact ⟨(lt_div_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α := ℚ) (T % p)]),
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) hp.le⟩

def betaToothEndpoint (T p s : ℕ) : ℤ := ⌈((T : ℚ) - s) / p⌉

def betaFiniteExpectedDim (P : Parameters) (p s : ℕ) : ℤ :=
  let E := fun T => betaToothEndpoint T p s
  2 + 2 * E (P.H 1) - E (P.A 1 + 1) - 2 * E (P.L 1) + E (P.b 1) +
    (P.q 1 / p : ℕ) - (P.h 1 / p : ℕ) - ((P.h 1 + (p - 1) / 2) / p : ℕ)

theorem betaFiniteExpectedDim_drops (P : Parameters) {p s : ℕ} (hs : s < p) :
    betaFiniteExpectedDim P p s = betaFiniteChiZero P p +
      (if (P.A 1 + 1) % p ≤ s then (1 : ℤ) else 0) +
      (if P.L 1 % p ≤ s then 2 else 0) -
      (if P.b 1 % p ≤ s then 1 else 0) -
      (if P.H 1 % p ≤ s then 2 else 0) := by
  simp only [betaFiniteExpectedDim, betaFiniteChiZero, betaToothEndpoint, betaCeil_tooth _ _ _ hs]
  split_ifs at * <;> omega

end CatalanCore.Uniform.Content.Generic.UR
