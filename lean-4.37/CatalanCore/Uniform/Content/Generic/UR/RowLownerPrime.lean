module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerFibre

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- The normalization in the source uses the rational prime itself. -/
theorem lownerPrime_val {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p) :
    v (algebraMap R K (p : R)) = 1 := by
  have hpi : Irreducible p := hp
  rw [map_natCast, hpv.nat p hp.pos, hpi.multiplicity_self]
  rfl

/-- In a compatible DVR the rational prime can replace a chosen
uniformizer without changing the coefficient-field assumptions. -/
theorem lownerPrime_irreducible {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a)) :
    Irreducible (p : R) := by
  have hp1 : v (algebraMap R K (p : R)) = 1 := lownerPrime_val hp hpv
  have hpn : IsLocalRing.residue R (p : R) = 0 := by
    by_contra hne
    have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne
    have hz := v_unit v hvR hu
    rw [hp1] at hz
    exact one_ne_zero hz
  obtain ⟨a, ha⟩ := (residue_ker hϖ _).mp hpn
  have ha0 : v (algebraMap R K a) = 0 := by
    rw [ha, map_mul, AddValuation.map_mul, hP] at hp1
    exact WithTop.add_left_cancel (by simp : (1 : WithTop ℤ) ≠ ⊤) (by simpa using hp1)
  have hau : IsUnit a := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro h
    obtain ⟨b, hb⟩ := (residue_ker hϖ _).mp h
    rw [hb, map_mul, AddValuation.map_mul, hP] at ha0
    have hu : 1 ≤ (1 : WithTop ℤ) + v (algebraMap R K b) := le_add_of_nonneg_right (hvR b)
    exact (not_le_of_gt (by norm_num : (0 : WithTop ℤ) < 1)) (hu.trans_eq ha0)
  rw [ha]
  exact (irreducible_mul_isUnit hau).mpr hϖ

/-- The residue field of the compatible DVR contains the prime field. -/
theorem lownerResidueChar {p : ℕ} (hp : p.Prime) (hpR : Irreducible (p : R)) :
    CharP (IsLocalRing.ResidueField R) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).2
  have h := (residue_ker hpR (p : R)).mpr (dvd_refl _)
  simpa only [map_natCast] using h

end
end CatalanCore.Uniform.Content.Generic.UR
