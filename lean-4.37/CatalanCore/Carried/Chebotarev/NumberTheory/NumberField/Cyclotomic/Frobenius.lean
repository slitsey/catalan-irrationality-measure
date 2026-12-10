/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Frobenius
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.AutomorphismAction
public import CatalanCore.Carried.Chebotarev.RingTheory.RootsOfUnity.PrimitiveRoots
import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.DecompositionGroup
import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.Norm.AbsNorm

set_option autoImplicit true

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace AlgHom.IsArithFrobAt

open NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- **An arithmetic Frobenius raises a root of unity to the norm of the prime below it.** Let `ζ`
be an `m`-th root of unity in an extension field `F` of a number field `K`, let `𝔭` be a
height-one prime of `𝓞 K` not dividing `m`, and let `σ` be an arithmetic Frobenius at an ideal
`Q` of `𝓞 F` lying over `𝔭`.
Then `σ ζ = ζ ^ 𝔑𝔭`.

The exponent is the absolute norm of `𝔭`, not its inverse: over `ℚ` this is `ζ_m ↦ ζ_m ^ p`. -/
theorem apply_eq_pow_absNorm_of_pow_eq_one {m : ℕ} {ζ : F} (hζ : ζ ^ m = 1)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.LiesOver 𝔭.asIdeal]
    {σ : F ≃ₐ[K] F} (hσ : _root_.IsArithFrobAt (𝓞 K) σ Q) :
    σ ζ = ζ ^ Ideal.absNorm 𝔭.asIdeal := by
  -- `m ≠ 0`: otherwise `(m : 𝓞 K)` is `0`, which lies in every ideal.
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ hm (by simp [h])
  -- A root of unity is an algebraic integer: `ζ ^ m` is `1`, which is integral, and `m > 0`.
  have hζmem : ζ ∈ integralClosure ℤ F :=
    IsIntegral.of_pow hm0 (by rw [hζ]; exact isIntegral_one)
  -- `𝔭` is the contraction of `Q`, so `𝔭 ∤ m` says exactly that `m` avoids `Q`.
  have hmQ : (m : 𝓞 F) ∉ Q := fun hmem ↦
    hm ((Ideal.mem_of_liesOver Q 𝔭.asIdeal (m : 𝓞 K)).mpr (by rwa [map_natCast]))
  -- The residue cardinality that `IsArithFrobAt` powers by is the absolute norm of `𝔭`.
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Ideal.absNorm 𝔭.asIdeal := by
    rw [← Q.over_def 𝔭.asIdeal, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  -- Name the algebraic integer carrying `ζ`, so the rewrites below see an opaque element.
  obtain ⟨z, hval⟩ : ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = ζ :=
    ⟨⟨ζ, hζmem⟩, RingOfIntegers.map_mk ζ hζmem⟩
  have hpow : z ^ m = 1 := RingOfIntegers.ext (by simp only [map_pow, hval, map_one]; exact hζ)
  -- Compute in `𝓞 F` on that integer, then push the identity down to `F`.
  have key := hσ.apply_of_pow_eq_one hpow hmQ
  rw [hcard] at key
  have hact : algebraMap (𝓞 F) F (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 F) σ z) = σ ζ := by
    rw [MulSemiringAction.toAlgHom_apply, algebraMap_smul_eq_apply, hval]
  -- The two sides of `key` map to the two sides of the goal.
  have hmap := congrArg (algebraMap (𝓞 F) F) key
  rwa [map_pow, hval, hact] at hmap

/-- **The cyclotomic character of an arithmetic Frobenius is the norm.** Let `ζ` be a primitive
`m`-th root of unity in an extension field `F` of a number field `K`, let `𝔭` be a height-one
prime of `𝓞 K` not dividing `m`, and let `σ` be an arithmetic Frobenius at an ideal `Q` of `𝓞 F`
lying over `𝔭`. Then the cyclotomic character `IsPrimitiveRoot.autToPow` sends `σ` to the residue
of `𝔑𝔭` modulo `m`.

This is `apply_eq_pow_absNorm_of_pow_eq_one` read through the character: over `ℚ` it says that
the Frobenius at `p` corresponds to `p mod m`, not to its inverse. -/
theorem autToPow_eq_absNorm {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.LiesOver 𝔭.asIdeal]
    {σ : F ≃ₐ[K] F} (hσ : _root_.IsArithFrobAt (𝓞 K) σ Q) :
    (hζ.autToPow K σ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
  -- Both exponents send `ζ` to `σ ζ`, so they agree modulo the order `m` of `ζ`.
  have h := hσ.apply_eq_pow_absNorm_of_pow_eq_one hζ.pow_eq_one 𝔭 hm Q
  rw [← hζ.autToPow_spec K σ, (hζ.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq,
    ← hζ.eq_orderOf] at h
  rw [← ZMod.natCast_zmod_val (hζ.autToPow K σ : ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

end AlgHom.IsArithFrobAt

namespace TauCeti.NumberField

open Ideal IsCyclotomicExtension
open scoped _root_.NumberField


variable {n : ℕ} [NeZero n] {F : Type*} [Field F] [NumberField F]
  [IsCyclotomicExtension {n} ℚ F]


variable {p : ℕ} [Fact p.Prime]



end TauCeti.NumberField
