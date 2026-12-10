/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import CatalanCore.Carried.Chebotarev.NumberTheory.Cyclotomic.Adjoin
public import CatalanCore.Carried.Chebotarev.RingTheory.RootsOfUnity.PrimitiveRoots

set_option autoImplicit true

public section

open IntermediateField

/-- **The fixers of `K(μ_m)` are the kernel of the cyclotomic character.**

Use it to move between a condition on `Gal(M/K(μ_m))` and one on the cyclotomic character, which
is the form a Galois splitting presents. -/
theorem IsPrimitiveRoot.fixingSubgroup_adjoin_nth_roots_eq_ker_autToPow
    {K M : Type*} [Field K] [Field M] [Algebra K M] {m : ℕ} [NeZero m] {ζ : M}
    (hζ : IsPrimitiveRoot ζ m) :
    (adjoin K {b : M | b ^ m = 1}).fixingSubgroup = (hζ.autToPow K).ker := by
  ext x
  -- `K(μ_m) = K(ζ)`, so fixing the whole root-of-unity set is fixing the single generator.
  rw [MonoidHom.mem_ker, hζ.autToPow_eq_one_iff, ← hζ.adjoin_singleton_eq_adjoin_nth_roots,
    IntermediateField.mem_fixingSubgroup_iff]
  simp only [← AlgEquiv.smul_def]
  rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
  simp [AlgEquiv.smul_def]



namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]




end IntermediateField
