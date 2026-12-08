module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerDatum

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic CatalanCore.Uniform.Content.Generic.HOL

section

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R}
  {v : AddValuation K (WithTop ℤ)}

/-- The residue of an integral number, using the given valuation ring. -/
noncomputable def lownerResidue
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (z : K) (hz : 0 ≤ v z) : IsLocalRing.ResidueField R :=
  IsLocalRing.residue R ((hR z hz).choose)

theorem lownerResidue_congr
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : x = y) :
    lownerResidue hR x hx = lownerResidue hR y hy := by
  subst y
  rfl

/-- A positive-valuation integral element has zero residue. -/
theorem lownerResidue_zero
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    {z : K} (hz : 0 ≤ v z) (h1 : 1 ≤ v z) :
    lownerResidue hR z hz = 0 := by
  unfold lownerResidue
  by_contra h
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp h
  have hv := v_unit v hvR hu
  rw [(hR z hz).choose_spec] at hv
  rw [hv] at h1
  exact (not_le_of_gt zero_lt_one) h1

theorem lownerFirstDigit_zero
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (κ : ℕ) (hA : ∀ i j, 0 ≤ v (F.normA (algebraMap R K ϖ) κ i j))
    (i j : Fin F.n) (hij : 1 ≤ v (F.normA (algebraMap R K ϖ) κ i j)) :
    lownerFirstDigit hR F κ hA i j = 0 := by
  exact lownerResidue_zero hvR hR (hA i j) hij

/-- A first-digit entry in the shared-node position is the normalized
diagonal digit. -/
theorem lownerFirstDigit_diag
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (κ : ℕ) (hA : ∀ i j, 0 ≤ v (F.normA (algebraMap R K ϖ) κ i j))
    (i j : Fin F.n) (hij : F.xs i = F.ys j)
    (hd : 0 ≤ v ((algebraMap R K ϖ) ^ (κ + 1) * F.d (F.xs i))) :
    lownerFirstDigit hR F κ hA i j =
      lownerResidue hR ((algebraMap R K ϖ) ^ (κ + 1) * F.d (F.xs i)) hd := by
  have he := F.normA_apply (algebraMap R K ϖ) κ i j
  rw [F.lowner_apply_diag i j hij] at he
  unfold lownerFirstDigit lownerIntegralMatrix lownerResidue
  simp only [Matrix.map_apply, Matrix.of_apply]
  exact congrArg (IsLocalRing.residue R) ((IsFractionRing.injective R K)
    ((hR _ (hA i j)).choose_spec.trans (he.trans (hR _ hd).choose_spec.symm)))

/-- The displacement identity on a fibre, before reducing its divided
difference modulo the uniformizer. -/
theorem lownerNormA_fibre [CharZero K] (F : CauchyFrame K) (κ p : ℕ)
    (i j : Fin F.n) (hne : F.xs i ≠ F.ys j)
    (hσ : F.xs i % (p : ℤ) = F.ys j % (p : ℤ)) :
    (((F.ys j / (p : ℤ) - F.xs i / (p : ℤ)) : ℤ) : K) *
        F.normA (p : K) κ i j =
      (p : K) ^ κ * F.f (F.ys j) - (p : K) ^ κ * F.f (F.xs i) := by
  have hxi := Int.emod_add_ediv_mul (F.xs i) (p : ℤ)
  have hyj := Int.emod_add_ediv_mul (F.ys j) (p : ℤ)
  have hdiff : (F.ys j / (p : ℤ) - F.xs i / (p : ℤ)) * (p : ℤ) = F.ys j - F.xs i := by
    rw [sub_mul]
    omega
  have hcast : (((F.ys j / (p : ℤ) - F.xs i / (p : ℤ)) : ℤ) : K) * (p : K) =
      (((F.ys j - F.xs i) : ℤ) : K) := by exact_mod_cast hdiff
  calc
    _ = (p : K) ^ κ * ((((F.ys j / (p : ℤ) - F.xs i / (p : ℤ)) : ℤ) : K) *
          (p : K) * F.lowner i j) := by rw [F.normA_apply, pow_succ]; ring
    _ = _ := by rw [hcast, F.displacement i j hne, mul_sub]

/-- On a fibre, the normalized residue block reads the divided difference
of the two normalized prefix digits at distinct nodes. -/
theorem lownerFirstDigit_fibre [CharZero K]
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (κ p : ℕ) (hp : algebraMap R K ϖ = (p : K))
    (hA : ∀ i j, 0 ≤ v (F.normA (algebraMap R K ϖ) κ i j))
    (i j : Fin F.n) (hne : F.xs i ≠ F.ys j)
    (hσ : F.xs i % (p : ℤ) = F.ys j % (p : ℤ))
    (hi : 0 ≤ v ((p : K) ^ κ * F.f (F.xs i))) (hj : 0 ≤ v ((p : K) ^ κ * F.f (F.ys j))) :
    (((F.ys j / (p : ℤ) - F.xs i / (p : ℤ)) : ℤ) : IsLocalRing.ResidueField R) *
        lownerFirstDigit hR F κ hA i j =
      lownerResidue hR ((p : K) ^ κ * F.f (F.ys j)) hj -
        lownerResidue hR ((p : K) ^ κ * F.f (F.xs i)) hi := by
  let d := F.ys j / (p : ℤ) - F.xs i / (p : ℤ)
  let A := (hR _ (hA i j)).choose
  let X := (hR _ hi).choose
  let Y := (hR _ hj).choose
  have he : (d : R) * A = Y - X := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_intCast, map_sub]
    change (d : K) * algebraMap R K A = algebraMap R K Y - algebraMap R K X
    rw [(hR _ (hA i j)).choose_spec, (hR _ hj).choose_spec, (hR _ hi).choose_spec, hp]
    exact lownerNormA_fibre F κ p i j hne hσ
  change (d : IsLocalRing.ResidueField R) * IsLocalRing.residue R A =
    IsLocalRing.residue R Y - IsLocalRing.residue R X
  simpa using congrArg (IsLocalRing.residue R) he

theorem lownerIntVal_zero {p : ℕ} (hpv : PAdicVal v p) (z : ℤ)
    (hz : ¬ (p : ℤ) ∣ z) : v (z : K) = 0 := by
  have hn : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h => hz (h ▸ dvd_zero (p : ℤ)))
  have hnd : ¬ p ∣ z.natAbs := fun h => hz (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hv : v (z : K) = v ((z.natAbs : ℕ) : K) := by
    rcases Int.natAbs_eq z with he | he
    · have hh : (z : K) = ((z.natAbs : ℕ) : K) := by
        conv_lhs => rw [he]
        simp
      rw [hh]
    · have hh : (z : K) = -((z.natAbs : ℕ) : K) := by
        conv_lhs => rw [he]
        simp
      rw [hh, AddValuation.map_neg]
  rw [hv, hpv.nat _ (Nat.pos_of_ne_zero hn), multiplicity_eq_zero_of_not_dvd hnd]
  rfl

/-- A difference between distinct residue classes is a unit. -/
theorem lownerAcross_val_difference {p : ℕ} (hpv : PAdicVal v p) (x y : ℤ)
    (hσ : x % (p : ℤ) ≠ y % (p : ℤ)) : v (((y - x) : ℤ) : K) = 0 := by
  apply lownerIntVal_zero hpv
  intro hd
  have he : (y - x) % (p : ℤ) = 0 := Int.dvd_iff_emod_eq_zero.mp hd
  exact hσ (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr he).symm

/-- Distinct residue labels have zero coupling in the first digit. -/
theorem lownerFirstDigit_across {p : ℕ} (hpv : PAdicVal v p)
    (hp : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (κ : ℕ) (hκ : F.PolarDepth v (algebraMap R K ϖ) κ)
    (hA : ∀ i j, 0 ≤ v (F.normA (algebraMap R K ϖ) κ i j))
    (i j : Fin F.n) (hσ : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ)) :
    lownerFirstDigit hR F κ hA i j = 0 := by
  apply lownerFirstDigit_zero hvR hR F κ hA i j
  exact F.normA_across hp hκ (r := i) (s := j) (fun e => hσ (congrArg (· % (p : ℤ)) e))
    (lownerAcross_val_difference hpv _ _ hσ)

/-- A bulk fibre displacement in period units is not divisible by p. -/
theorem lownerPeriod_not_dvd {p : ℕ}
    (F : CauchyFrame K) (hB : F.BulkRange p)
    (i j : Fin F.n) (hne : F.xs i ≠ F.ys j)
    (hσ : F.xs i % (p : ℤ) = F.ys j % (p : ℤ)) :
    ¬ (p : ℤ) ∣ (F.ys j / (p : ℤ) - F.xs i / (p : ℤ)) := by
  let d := F.ys j / (p : ℤ) - F.xs i / (p : ℤ)
  have hdep : d * (p : ℤ) = F.ys j - F.xs i := by
    have hxi := Int.emod_add_ediv_mul (F.xs i) (p : ℤ)
    have hyj := Int.emod_add_ediv_mul (F.ys j) (p : ℤ)
    dsimp [d]
    rw [sub_mul]
    omega
  have hdne : d ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hdep
    omega
  intro hd
  have hdn : p ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hdne) hdn
  have hb := hB _ (F.ys_mem_nodes j) _ (F.xs_mem_nodes i)
  rw [← hdep, Int.natAbs_mul, Int.natAbs_natCast, pow_two] at hb
  exact (not_lt_of_ge (Nat.mul_le_mul_right p hle)) hb

private theorem lownerPeriod_residue_ne_zero {p : ℕ} (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (F : CauchyFrame K) (hB : F.BulkRange p)
    (i j : Fin F.n) (hne : F.xs i ≠ F.ys j)
    (hσ : F.xs i % (p : ℤ) = F.ys j % (p : ℤ)) :
    (((F.ys j / (p : ℤ) - F.xs i / (p : ℤ)) : ℤ) : IsLocalRing.ResidueField R) ≠ 0 := by
  let d := F.ys j / (p : ℤ) - F.xs i / (p : ℤ)
  have hnd : ¬ (p : ℤ) ∣ d := lownerPeriod_not_dvd F hB i j hne hσ
  intro hz
  change (d : IsLocalRing.ResidueField R) = 0 at hz
  have hz' : IsLocalRing.residue R (d : R) = 0 := by simpa using hz
  obtain ⟨w, hw⟩ := (residue_ker hϖ _).mp hz'
  have hw' : (d : K) = algebraMap R K ϖ * algebraMap R K w := by
    simpa using congrArg (algebraMap R K) hw
  have hvd := lownerIntVal_zero hpv d hnd
  rw [hw', AddValuation.map_mul, hP] at hvd
  have h1 : (1 : WithTop ℤ) ≤ 1 + v (algebraMap R K w) := le_add_of_nonneg_right (hvR w)
  exact (not_le_of_gt zero_lt_one) (hvd ▸ h1)

/-- The first digit is the block read from the compiled frame's normalized
prefix and diagonal digits, in its actual row and column node order. -/
theorem lownerFirstDigit_read [CharZero K] {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hcast : algebraMap R K ϖ = (p : K))
    (hvR : ∀ a : R, 0 ≤ v (algebraMap R K a))
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (hB : F.BulkRange p) (κ : ℕ) (hκ : F.PolarDepth v (algebraMap R K ϖ) κ)
    (hA : ∀ i j, 0 ≤ v (F.normA (algebraMap R K ϖ) κ i j)) (i j : Fin F.n) :
    let V := fun t (ht : t ∈ F.nodes) =>
      lownerResidue hR ((algebraMap R K ϖ) ^ κ * F.f t) (hκ.1 t ht)
    lownerFirstDigit hR F κ hA i j =
      if hij : F.xs i = F.ys j then
        lownerResidue hR ((algebraMap R K ϖ) ^ (κ + 1) * F.d (F.xs i))
          (hκ.2 _ (by
            simp only [CauchyFrame.R, CauchyFrame.C, Finset.mem_inter, Finset.mem_image,
              Finset.mem_univ, true_and]
            exact ⟨⟨i, rfl⟩, ⟨j, hij.symm⟩⟩))
      else if F.xs i % (p : ℤ) = F.ys j % (p : ℤ) then
        (V (F.ys j) (F.ys_mem_nodes j) - V (F.xs i) (F.xs_mem_nodes i)) /
          (((F.ys j / (p : ℤ) - F.xs i / (p : ℤ)) : ℤ) : IsLocalRing.ResidueField R)
      else 0 := by
  dsimp only
  split_ifs with hij hσ
  · exact lownerFirstDigit_diag hR F κ hA i j hij _
  · apply (eq_div_iff (lownerPeriod_residue_ne_zero hpv hϖ hP hvR F hB i j hij hσ)).2
    have hi := hκ.1 _ (F.xs_mem_nodes i)
    have hj := hκ.1 _ (F.ys_mem_nodes j)
    have he := lownerFirstDigit_fibre hR F κ p hcast hA i j hij hσ
      (by simpa [hcast] using hi) (by simpa [hcast] using hj)
    simpa [hcast, mul_comm] using he
  · exact lownerFirstDigit_across hpv hP hvR hR F κ hκ hA i j hσ

/-- Across two residue classes the normalized entry has a second digit. -/
theorem lownerAcross_integral {p : ℕ} (hpv : PAdicVal v p)
    (hP : v (algebraMap R K ϖ) = 1)
    (F : CauchyFrame K) (κ : ℕ) (hκ : F.PolarDepth v (algebraMap R K ϖ) κ)
    (i j : Fin F.n) (hσ : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ)) :
    0 ≤ v ((algebraMap R K ϖ)⁻¹ * F.normA (algebraMap R K ϖ) κ i j) := by
  have hn : F.xs i ≠ F.ys j := fun e => hσ (congrArg (· % (p : ℤ)) e)
  have hv := lownerAcross_val_difference hpv (F.xs i) (F.ys j) hσ
  have h1 := CauchyFrame.normA_across hP hκ i j hn hv
  rw [← zpow_neg_one, AddValuation.map_mul, v_zpow v hP]
  have h := add_le_add (le_refl ((-1 : ℤ) : WithTop ℤ)) h1
  have hzero : ((-1 : ℤ) : WithTop ℤ) + (1 : WithTop ℤ) = 0 := by
    change ((-1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) = 0
    rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  rwa [hzero] at h

/-- The next digit between distinct classes obeys the divided-difference
identity with the difference of residue labels as denominator. -/
theorem lownerAcross_nextDigit [CharZero K] {p : ℕ}
    (hpv : PAdicVal v p) (hϖ : Irreducible ϖ) (hP : v (algebraMap R K ϖ) = 1)
    (hR : ∀ z : K, 0 ≤ v z → ∃ a : R, algebraMap R K a = z)
    (F : CauchyFrame K) (κ : ℕ) (hκ : F.PolarDepth v (algebraMap R K ϖ) κ)
    (i j : Fin F.n) (hσ : F.xs i % (p : ℤ) ≠ F.ys j % (p : ℤ)) :
    let V := fun t (ht : t ∈ F.nodes) =>
      lownerResidue hR ((algebraMap R K ϖ) ^ κ * F.f t) (hκ.1 t ht)
    (((F.ys j - F.xs i) : ℤ) : IsLocalRing.ResidueField R) *
        lownerResidue hR ((algebraMap R K ϖ)⁻¹ * F.normA (algebraMap R K ϖ) κ i j)
          (lownerAcross_integral hpv hP F κ hκ i j hσ) =
      V (F.ys j) (F.ys_mem_nodes j) - V (F.xs i) (F.xs_mem_nodes i) := by
  let P := algebraMap R K ϖ
  let d := F.ys j - F.xs i
  have ha (t : ℤ) (ht : t ∈ F.nodes) : 0 ≤ v (P ^ κ * F.f t) := hκ.1 t ht
  have hd : 0 ≤ v (P⁻¹ * F.normA P κ i j) := lownerAcross_integral hpv hP F κ hκ i j hσ
  let X := (hR _ (ha _ (F.xs_mem_nodes i))).choose
  let Y := (hR _ (ha _ (F.ys_mem_nodes j))).choose
  let A := (hR _ hd).choose
  have he : (d : R) * A = Y - X := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_intCast, map_sub]
    change (d : K) * algebraMap R K A = algebraMap R K Y - algebraMap R K X
    rw [(hR _ hd).choose_spec, (hR _ (ha _ (F.ys_mem_nodes j))).choose_spec,
      (hR _ (ha _ (F.xs_mem_nodes i))).choose_spec]
    have hn : F.xs i ≠ F.ys j := fun e => hσ (congrArg (· % (p : ℤ)) e)
    have hPn : P ≠ 0 := algebraMap_ne_zero hϖ
    calc
      _ = P ^ κ * ((d : K) * F.lowner i j) := by
        rw [F.normA_apply, pow_succ]
        field_simp
      _ = _ := by rw [F.displacement i j hn, mul_sub]
  change (d : IsLocalRing.ResidueField R) * IsLocalRing.residue R A =
    IsLocalRing.residue R Y - IsLocalRing.residue R X
  simpa using congrArg (IsLocalRing.residue R) he

end
end CatalanCore.Uniform.Content.Generic.UR
