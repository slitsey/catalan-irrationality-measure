module

public import CatalanCore.Uniform.NV.Mech.PrimeDilation
import Mathlib.FieldTheory.KummerExtension

@[expose] public section

namespace CatalanCore.Uniform

open IsDedekindDomain NumberField NumberField.Chebotarev Polynomial Ideal
open scoped NumberField

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem inertia_fixes_root {f : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hf : f.Monic) (hsep : (f.map (Int.castRingHom (ZMod p))).Separable)
    (hsplit : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : L ≃ₐ[ℚ] L} (hσ : σ ∈ Q.inertia (L ≃ₐ[ℚ] L))
    (x : (f.map (Int.castRingHom ℚ)).rootSet L) : σ (x : L) = x := by
  classical
  have hspan : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hQ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan Q
  letI : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ inferInstance
  letI := Ideal.Quotient.field Q
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have h : ((p : ℤ) : 𝓞 L) ∈ Q := (mem_of_liesOver Q (span {(p : ℤ)}) _).mp
      (mem_span_singleton_self _)
    exact_mod_cast h
  letI : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact hpQ)
  letI := ZMod.algebra (𝓞 L ⧸ Q) p
  obtain ⟨_, e, he⟩ := TauCeti.NumberField.splits_and_exists_rootSet_equiv_of_separable_map
    hf hsep hsplit (Ideal.Quotient.mk Q)
  letI : Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits) := ⟨hsplit⟩
  let x' := Gal.galActionHom (f.map (Int.castRingHom ℚ)) L
    (Gal.restrict (f.map (Int.castRingHom ℚ)) L σ) x
  have hx : IsIntegral ℤ (x : L) := ⟨f, hf, by
    have h := aeval_eq_zero_of_mem_rootSet x.property
    rwa [aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ L).comp (Int.castRingHom ℚ)) (algebraMap ℤ L)] at h⟩
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 L, algebraMap (𝓞 L) L y = x :=
    ⟨_, IsIntegralClosure.algebraMap_mk' _ _ hx⟩
  have hσy : algebraMap (𝓞 L) L (σ • y) = (x' : L) := by
    rw [NumberField.algebraMap_smul_eq_apply, hy]
    exact (Gal.galActionHom_restrict _ _ σ x).symm
  have hred : Ideal.Quotient.mk Q (σ • y) = Ideal.Quotient.mk Q y :=
    Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hσ y)
  have hxx : x' = x := e.injective (Subtype.ext ((he x' _ hσy).trans (hred.trans (he x y hy).symm)))
  exact (Gal.galActionHom_restrict _ _ σ x).symm.trans (congrArg Subtype.val hxx)

/-- Good reduction of the support and the cyclotomic roots forces trivial
inertia in their compositum. -/
private theorem witness_unramified (D : PrimeDilationDescription L)
    {p : ℕ} [Fact p.Prime] (hsep : (D.support.map (Int.castRingHom (ZMod p))).Separable)
    (hmod : ¬ p ∣ D.modulus) (P : HeightOneSpectrum (𝓞 ℚ))
    (hnorm : Ideal.absNorm P.asIdeal = p) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver P.asIdeal] : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  have hloc := Rat.HeightOneSpectrum.liesOver_span_absNorm P Q
  rw [hnorm] at hloc
  letI : Q.LiesOver (Ideal.span {(p : ℤ)}) := hloc
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := ℚ) Q]
  refine (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ => D.generated σ (fun x =>
    inertia_fixes_root D.support_monic hsep D.support_splits Q hσ x) ?_
  let f : ℤ[X] := X ^ D.modulus - 1
  have hf : f.Monic := monic_X_pow_sub_one D.modulus_pos.ne'
  have hsepf : (f.map (Int.castRingHom (ZMod p))).Separable := by
    have hn : (D.modulus : ZMod p) ≠ 0 :=
      fun hz => hmod ((ZMod.natCast_eq_zero_iff D.modulus p).mp hz)
    simpa [f, map_sub, map_pow, map_X, map_one] using
      (separable_X_pow_sub_C (1 : ZMod p) hn one_ne_zero)
  have hsplitf : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits := by
    simpa [f, map_sub, map_pow, map_X, map_one] using
      (X_pow_sub_C_splits_of_isPrimitiveRoot D.primitive_root (one_pow D.modulus : (1 : L) ^ _ = 1))
  have hroot : D.primitive ∈ (f.map (Int.castRingHom ℚ)).rootSet L := by
    rw [mem_rootSet_of_ne (hf.map _).ne_zero]
    simp [f, D.primitive_root.pow_eq_one]
  exact inertia_fixes_root hf hsepf hsplitf Q hσ ⟨D.primitive, hroot⟩

/-- The only per-instance witness data are a rational prime and two Bézout
identities, or the constant support in the unrestricted progression. -/
inductive PrimeDilationDescription.Witness (D : PrimeDilationDescription L) where
  | prime (p : ℕ) (derivativeLeft derivativeRight fieldLeft fieldRight : ℤ[X])
  | constant

def PrimeDilationDescription.WitnessChecks (D : PrimeDilationDescription L) (p : ℕ) [Fact p.Prime]
    (a b c d : ℤ[X]) : Prop :=
  let red := Polynomial.map (Int.castRingHom (ZMod p))
  let f := red D.support
  ¬ p ∣ D.modulus ∧ (p : ZMod D.modulus) = D.residue ∧
    D.unitInputs.all (fun u => decide (¬ (p : ℤ) ∣ u)) = true ∧
    f.natDegree = D.support.natDegree ∧
    red a * f + red b * f.derivative = 1 ∧
    red c * f + red d * (X ^ p - X) = 1

/-- Finite verification against the actual support polynomial and progression.
The theorem `verifyWitness_prime_iff` lets a certificate supply independently
checked polynomial identities without reducing a monolithic decision procedure. -/
noncomputable def PrimeDilationDescription.verifyWitness (D : PrimeDilationDescription L) : D.Witness → Bool
  | .constant => decide (D.support = 1 ∧ D.modulus = 1)
  | .prime p a b c d =>
      if hp : p.Prime then
        letI : Fact p.Prime := ⟨hp⟩
        haveI : Decidable (D.WitnessChecks p a b c d) := by
          unfold PrimeDilationDescription.WitnessChecks
          infer_instance
        decide (D.WitnessChecks p a b c d)
      else false

theorem PrimeDilationDescription.verifyWitness_prime_iff (D : PrimeDilationDescription L)
    {p : ℕ} [Fact p.Prime] (a b c d : ℤ[X]) :
    D.verifyWitness (.prime p a b c d) = true ↔ D.WitnessChecks p a b c d := by
  simp [PrimeDilationDescription.verifyWitness, (Fact.out : p.Prime)]

private theorem compatible_of_prime_witness (D : PrimeDilationDescription L)
    {p : ℕ} (hp : p.Prime) (a b c d : ℤ[X])
    (h : letI : Fact p.Prime := ⟨hp⟩; D.WitnessChecks p a b c d) :
    ∃ C, HasFrobeniusClass L p C ∧ CompatibleSeedClass D C := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero D.modulus := ⟨D.modulus_pos.ne'⟩
  let f := D.support.map (Int.castRingHom (ZMod p))
  obtain ⟨hmod, hres, _, _, hbez, hfield⟩ := h
  have hsep : f.Separable := (separable_def' _).mpr ⟨_, _, hbez⟩
  have hfree : ∀ y, f.eval y ≠ 0 := by
    intro y hy
    change (D.support.map (Int.castRingHom (ZMod p))).eval y = 0 at hy
    have hzero : (X ^ p - X : (ZMod p)[X]).eval y = 0 := by
      have hpow := FiniteField.pow_card y
      rw [ZMod.card] at hpow
      simp [hpow]
    have he := congrArg (Polynomial.eval y) hfield
    simp [hy, hzero] at he
  obtain ⟨P, hnorm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  obtain ⟨Q⟩ := P.asIdeal.nonempty_primesOver (S := 𝓞 L)
  have hQne : Q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q.val
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt ℚ Q.val hQne
  have hloc := Rat.HeightOneSpectrum.liesOver_span_absNorm P Q.val
  rw [hnorm] at hloc
  letI : Q.val.LiesOver (Ideal.span {(p : ℤ)}) := hloc
  have hgood : P ∈ frobeniusPrimeSet ℚ L (ConjClasses.mk σ) :=
    mem_frobeniusPrimeSet_mk_of_isArithFrobAt
      (fun R _ _ => witness_unramified D hsep hmod P hnorm R) Q.val hσ
  have hm : (D.modulus : 𝓞 ℚ) ∉ P.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hnorm]
    exact hmod
  have hσint := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q.val).mp hσ
  refine ⟨ConjClasses.mk σ, ⟨P, hgood, hnorm⟩, σ, rfl, (rootFree_iff_frobenius_fixedPointFree D.support_monic
    hsep.squarefree D.support_splits Q.val hσint).1 hfree, ?_⟩
  rw [AlgHom.IsArithFrobAt.autToPow_eq_absNorm D.primitive_root P hm Q.val hσ, hnorm, hres]

/-- A verified finite witness supplies the class and the same window theorem. -/
theorem nv_prime_dilation_witness (D : PrimeDilationDescription L) (w : D.Witness)
    (hw : D.verifyWitness w = true) {μ a b : ℝ} (ha : 0 < a) (hab : a < b) :
    NVWindow D.familyOf D.scale μ a b := by
  letI : NeZero D.modulus := ⟨D.modulus_pos.ne'⟩
  cases w with
  | constant =>
      have h : D.support = 1 ∧ D.modulus = 1 := of_decide_eq_true hw
      haveI : Subsingleton (ZMod D.modulus) := h.2.symm ▸ (inferInstance : Subsingleton (ZMod 1))
      refine nvWindow_of_prime_dilation D (ConjClasses.mk 1)
        ⟨1, rfl, ?_, Subsingleton.elim _ _⟩ ha hab
      intro x
      have hx := x.property
      simp [h.1] at hx
  | prime p sa sb ra rb =>
      by_cases hp : p.Prime
      · letI : Fact p.Prime := ⟨hp⟩
        have h := (D.verifyWitness_prime_iff sa sb ra rb).mp hw
        obtain ⟨C, _, hC⟩ := compatible_of_prime_witness D hp sa sb ra rb h
        exact nvWindow_of_prime_dilation D C hC ha hab
      · simp [PrimeDilationDescription.verifyWitness, hp] at hw

#print axioms nv_prime_dilation_witness

end CatalanCore.Uniform
