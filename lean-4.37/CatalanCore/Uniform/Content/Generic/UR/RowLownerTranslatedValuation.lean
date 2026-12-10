module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerTranslatedData

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied CatalanCore.Uniform.Content.Generic.HOL

section

variable {K : Type*} [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)} {p : ℕ}

theorem translatedLownerInt_unit (hpv : PAdicVal v p) {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) :
    v (z : K) = 0 := by
  have hz0 : z ≠ 0 := fun e => hz (e ▸ dvd_zero _)
  have hnot : ¬ p ∣ z.natAbs := by
    intro hh
    exact hz (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hh))
  have hval : v (z : K) = v (z.natAbs : K) := by
    rcases Int.natAbs_eq z with h | h
    · have hh := congrArg (fun a : ℤ => (a : K)) h
      exact congrArg v (by simpa only [Int.cast_natCast] using hh)
    · rw [show (z : K) = -(z.natAbs : K) from by exact_mod_cast h, AddValuation.map_neg]
  rw [hval, hpv.nat _ (Int.natAbs_pos.mpr hz0), multiplicity_eq_zero_of_not_dvd hnot]
  rfl

theorem translatedLownerInt_one (hp : p.Prime) (hpv : PAdicVal v p)
    {z : ℤ} (hz : z ≠ 0) (hd : (p : ℤ) ∣ z) (hzp : z.natAbs < p ^ 2) :
    v (z : K) = 1 := by
  refine le_antisymm (v_int_le_one hp hpv hz hzp) ?_
  obtain ⟨a, rfl⟩ := hd
  have hpi : Irreducible p := hp
  rw [Int.cast_mul, Int.cast_natCast, AddValuation.map_mul, hpv.nat p hp.pos, hpi.multiplicity_self]
  exact le_add_of_nonneg_right (hpv.int_nonneg a)

theorem translatedLownerRat_integral (hpv : PAdicVal v p) (q : ℚ)
    (hq : ¬ p ∣ q.den) : 0 ≤ v (q : K) := by
  have hed : v (q.den : K) = 0 := by
    exact (hpv.nat _ q.den_pos).trans (by rw [multiplicity_eq_zero_of_not_dvd hq]; rfl)
  have hform : (q : K) = (q.num : K) / (q.den : K) := by
    exact_mod_cast q.num_div_den.symm
  rw [hform, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hed, neg_zero, add_zero]
  exact hpv.int_nonneg _

theorem translatedLownerInt_sub_val (hp : p.Prime) (hpv : PAdicVal v p)
    {t u : ℤ} (hne : t ≠ u) (hrange : (u - t).natAbs < p ^ 2) :
    v ((u - t : ℤ) : K) = ((if t % p = u % p then 1 else 0 : ℕ) : WithTop ℤ) := by
  by_cases hmod : t % p = u % p
  · simp only [hmod, if_true, Nat.cast_one]
    exact translatedLownerInt_one hp hpv (sub_ne_zero.mpr hne.symm)
      (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod.symm)) hrange
  · simp only [hmod, if_false, Nat.cast_zero]
    exact translatedLownerInt_unit hpv fun h =>
      hmod ((Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)).symm)

theorem translatedLownerListSum_bound (b : WithTop ℤ) (hb : b ≤ 0)
    (xs : List K) (h : ∀ x ∈ xs, b ≤ v x) : b ≤ v xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    exact (le_min (h a List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))).trans
      (v.map_add a as.sum)

theorem translatedLowner_negDebit_add (a b : ℕ) :
    (((-((a + b : ℕ) : ℤ)) : ℤ) : WithTop ℤ) =
      ((-(a : ℤ) : ℤ) : WithTop ℤ) + ((-(b : ℤ) : ℤ) : WithTop ℤ) := by
  rw [← WithTop.coe_add]
  exact congrArg (fun t : ℤ => (t : WithTop ℤ)) (by push_cast; ring)

theorem translatedLowner_negDebit_anti {a b : ℕ} (h : a ≤ b) :
    ((-(b : ℤ) : ℤ) : WithTop ℤ) ≤ ((-(a : ℤ) : ℤ) : WithTop ℤ) :=
  WithTop.coe_le_coe.mpr (neg_le_neg (Int.ofNat_le.mpr h))

end

end CatalanCore.Uniform.Content.Generic.UR
