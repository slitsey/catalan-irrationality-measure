module

public import CatalanCore.Uniform.Measure.Window
public import CatalanCore.Uniform.NV.Mech.FrobeniusWindow
public import CatalanCore.Uniform.NV.Mech.PrimeDilationChart
public import CatalanCore.Uniform.NV.Mech.RootFreeFrobenius
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Cyclotomic.Frobenius

@[expose] public section

namespace CatalanCore.Uniform

open Filter IsDedekindDomain NumberField NumberField.Chebotarev Polynomial
open scoped NumberField

/-- The construction at prime dilations, with its actual family, native scale,
fixed finite exclusions and indexed residue charts. A monic integer support
polynomial records the distinct characteristic-zero seed roots. Modulus one
expresses a construction with no progression restriction. -/
structure PrimeDilationDescription (L : Type*) [Field L] [NumberField L] where
  familyOf : PolyFamily
  scale : familyOf.ι → ℕ
  stride : ℕ
  stride_pos : 0 < stride
  bad : Finset ℕ
  k : ℕ
  seeds : Fin k → ℤ[X]
  support : ℤ[X]
  support_monic : support.Monic
  support_splits : ((support.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits
  support_roots : ∀ x : L, x ∈ (support.map (Int.castRingHom ℚ)).rootSet L ↔
    ∃ i, x ∈ ((seeds i).map (Int.castRingHom ℚ)).rootSet L
  unitInputs : List ℤ
  modulus : ℕ
  modulus_pos : 0 < modulus
  residue : ZMod modulus
  primitive : L
  primitive_root : IsPrimitiveRoot primitive modulus
  generated : ∀ σ : L ≃ₐ[ℚ] L,
    (∀ x : (support.map (Int.castRingHom ℚ)).rootSet L, σ (x : L) = x) →
    σ primitive = primitive → σ = 1
  good : ∀ p [Fact p.Prime], p ∉ bad → ¬ p ∣ modulus ∧
    Squarefree (support.map (Int.castRingHom (ZMod p)))
  support_reduction : ∀ p [Fact p.Prime], p ∉ bad → ∀ y : ZMod p,
    (support.map (Int.castRingHom (ZMod p))).eval y = 0 ↔
      ∃ i, ((seeds i).map (Int.castRingHom (ZMod p))).eval y = 0
  member : ℕ → familyOf.ι
  member_adm : ∀ p [Fact p.Prime], p ∉ bad → (p : ZMod modulus) = residue →
    familyOf.Adm (member p)
  member_scale : ∀ p [Fact p.Prime], p ∉ bad → (p : ZMod modulus) = residue →
    scale (member p) = stride * p
  chart : ∀ p [Fact p.Prime], p ∉ bad → (p : ZMod modulus) = residue → ∀ x : ℚ,
    Nonempty (PrimeDilationChart seeds p (familyOf.evalQ (member p) x)) ∨
      Nonempty (PrimeDilationChart (fun i : Fin 0 => i.elim0) p (familyOf.evalQ (member p) x))

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- A conjugacy class in the compositum with the required progression and
no fixed geometric root of the squarefree seed support. -/
def CompatibleSeedClass (D : PrimeDilationDescription L)
    (C : ConjClasses (L ≃ₐ[ℚ] L)) : Prop :=
  letI : NeZero D.modulus := ⟨D.modulus_pos.ne'⟩
  ∃ σ : L ≃ₐ[ℚ] L, ConjClasses.mk σ = C ∧
    (∀ x : (D.support.map (Int.castRingHom ℚ)).rootSet L, σ (x : L) ≠ x) ∧
    (D.primitive_root.autToPow ℚ σ : ZMod D.modulus) = D.residue

private theorem seedClass_prime {D : PrimeDilationDescription L}
    {C : ConjClasses (L ≃ₐ[ℚ] L)} (hC : CompatibleSeedClass D C)
    {p : ℕ} [Fact p.Prime] (hbad : p ∉ D.bad) (hp : HasFrobeniusClass L p C) :
    (p : ZMod D.modulus) = D.residue ∧ SeedReductionsRootFree D.seeds p := by
  letI : NeZero D.modulus := ⟨D.modulus_pos.ne'⟩
  obtain ⟨σ, rfl, hfix, hres⟩ := hC
  obtain ⟨P, hP, hnorm⟩ := hp
  obtain ⟨Q, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hP
  have hm : (D.modulus : 𝓞 ℚ) ∉ P.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hnorm]
    exact (D.good p hbad).1
  have hloc := Rat.HeightOneSpectrum.liesOver_span_absNorm P Q.val
  rw [hnorm] at hloc
  letI : Q.val.LiesOver (Ideal.span {(p : ℤ)}) := hloc
  have hQint := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q.val).mp hQ
  have hfree := (rootFree_iff_frobenius_fixedPointFree D.support_monic
    (D.good p hbad).2 D.support_splits Q.val hQint).2 hfix
  refine ⟨?_, fun i y hz => hfree y ((D.support_reduction p hbad y).2 ⟨i, hz⟩)⟩
  have hx := AlgHom.IsArithFrobAt.autToPow_eq_absNorm D.primitive_root P hm Q.val hQ
  rw [hnorm, hres] at hx
  exact hx.symm

/-- A compatible class supplies all-rational nonvanishing in every positive
relative logarithmic window at the actual native scale of the family. -/
theorem nvWindow_of_prime_dilation (D : PrimeDilationDescription L)
    (C : ConjClasses (L ≃ₐ[ℚ] L)) (hC : CompatibleSeedClass D C)
    {μ a b : ℝ} (ha : 0 < a) (hab : a < b) : NVWindow D.familyOf D.scale μ a b := by
  have hs : 0 < (D.stride : ℝ) := Nat.cast_pos.mpr D.stride_pos
  have h := frobenius_primes_in_relative_window C D.bad
    (div_pos ha hs) ((div_lt_div_iff_of_pos_right hs).mpr hab)
  have ht : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually h] with q hq x _
  obtain ⟨p, hp, hbad, hlo, hhi, hclass⟩ := hq
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hres, hroot⟩ := seedClass_prime hC hbad hclass
  refine ⟨D.member p, D.member_adm p hbad hres, ?_, ?_, ?_⟩
  · rw [D.member_scale p hbad hres, Nat.cast_mul, mul_comm (D.stride : ℝ) (p : ℝ)]
    exact le_of_lt ((div_lt_iff₀ hs).1 (by simpa only [div_mul_eq_mul_div] using hlo))
  · rw [D.member_scale p hbad hres, Nat.cast_mul, mul_comm (D.stride : ℝ) (p : ℝ)]
    exact (le_div_iff₀ hs).1 (by simpa only [div_mul_eq_mul_div] using hhi)
  · obtain hchart | hchart := D.chart p hbad hres ((x : ℚ) / q)
    · obtain ⟨chart⟩ := hchart
      exact chart.ne_zero hroot
    · obtain ⟨chart⟩ := hchart
      exact chart.ne_zero fun i => i.elim0

#print axioms nvWindow_of_prime_dilation

end CatalanCore.Uniform
