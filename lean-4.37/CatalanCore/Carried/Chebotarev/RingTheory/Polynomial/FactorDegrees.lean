/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import CatalanCore.Carried.Chebotarev.RingTheory.Polynomial.Factors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit true

public section
noncomputable section

open UniqueFactorizationMonoid

namespace Polynomial

/-- The multiset of degrees of the monic irreducible factors of the reduction of an integral
polynomial modulo a prime. Repeated factors occur with their multiplicities. -/
noncomputable def factorDegrees (f : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    Multiset ℕ :=
  Multiset.map Polynomial.natDegree
    (normalizedFactors (f.map (Int.castRingHom (ZMod p))))

/-- A convenient defining equation for `Polynomial.factorDegrees`. -/
theorem factorDegrees_def (f : ℤ[X]) (p : ℕ) [Fact p.Prime] :
    f.factorDegrees p = Multiset.map Polynomial.natDegree
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))) :=
  (rfl)
















end Polynomial
