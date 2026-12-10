module

public import CatalanCore.GNV.GPadic
public import CatalanCore.GNV.GTheoremK
public import CatalanCore.Uniform.NV.Mech.PrimeDilationSeedResidueModel
public import CatalanCore.Uniform.NV.Mech.PrimeDilationLocalUnits

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric CatalanCore.Krisman.PrimeDilation.Carry
open OAI.InternalCatalan (palindromicRatResidue rational_residue_mul rational_residue_sum)

/-- The `N = 1` rational base matrix of the paper (auxiliary row included). -/
noncomputable def baseB (P : Parameters) (r : ℕ) (k : Fin P.n0) : ℚ :=
  filteredEntryRat P 0 1 r k.val

/-- The `N = 1` displacement matrix of the paper (auxiliary row included). -/
noncomputable def baseL (P : Parameters) (r : ℕ) (k : Fin P.n0) : ℚ :=
  filteredCatalanCoeffRat P 1 r k.val

/-- The fixed pencil `B_σ + Y Λ_σ` of the paper (rows `B_r + σ B_{r+1}`). -/
noncomputable def seedMatrix (P : Parameters) (σ : ℤ) : Matrix (Fin P.n0) (Fin P.n0) ℚ[X] :=
  Matrix.of fun r k => C (baseB P r.val k + σ * baseB P (r.val + 1) k) +
    X * C (baseL P r.val k + σ * baseL P (r.val + 1) k)

/-- The seed polynomial `f_σ(Y) = det(B_σ + Y Λ_σ)`. -/
noncomputable def gSeed (P : Parameters) (σ : ℤ) : ℚ[X] := (seedMatrix P σ).det

/-- The three seeds, in the order `σ = 0, +1, -1`. -/
noncomputable def gSeeds (P : Parameters) : Fin 3 → ℚ[X] := ![gSeed P 0, gSeed P 1, gSeed P (-1)]

variable {P : Parameters} {p : ℕ} [hp : Fact p.Prime]

theorem baseB_den (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (r : ℕ) (k : Fin P.n0) :
    ((baseB P r k).den : ZMod p) ≠ 0 := by
  unfold baseB filteredEntryRat
  apply (rational_residue_sum (Finset.range (P.q 1 + 1)) _ (fun v hv => ?_)).1
  have hv' : v ≤ P.q 1 := by have := Finset.mem_range.mp hv; omega
  have hk := k.isLt
  refine (rational_residue_mul (filterCoeff_den P 1 v)
    (baseRawEntry_den hp2 hH r (P.b 1 + k.val + v) ?_)).1
  simp only [Parameters.H, Parameters.C, Parameters.L, Parameters.n, Parameters.b,
    Parameters.q, Parameters.g, Parameters.h, Nat.mul_one] at hH hv' ⊢
  omega

theorem baseL_den (hp2 : p ≠ 2) (r : ℕ) (k : Fin P.n0) :
    ((baseL P r k).den : ZMod p) ≠ 0 :=
  (filtered_expand P hp2 1 r k.val).1

theorem baseB_mem (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (r : ℕ) (k : Fin P.n0) :
    baseB P r k ∈ Zl p := mem_Zl_of_den (baseB_den hp2 hH r k)

theorem baseL_mem (hp2 : p ≠ 2) (r : ℕ) (k : Fin P.n0) :
    baseL P r k ∈ Zl p := mem_Zl_of_den (baseL_den hp2 r k)

/-- The `p`-adic integral model of the pencil `B_σ + Y Λ_σ`. -/
noncomputable def seedZpMatrix (P : Parameters) (p : ℕ) [Fact p.Prime] (σ : ℤ) :
    Matrix (Fin P.n0) (Fin P.n0) ℤ_[p][X] :=
  Matrix.of fun r k => C (liftZ p (baseB P r.val k + σ * baseB P (r.val + 1) k)) +
    X * C (liftZ p (baseL P r.val k + σ * baseL P (r.val + 1) k))

noncomputable def seedZp (P : Parameters) (p : ℕ) [Fact p.Prime] (σ : ℤ) : ℤ_[p][X] :=
  (seedZpMatrix P p σ).det

theorem seed_entry_mem (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (σ : ℤ) (r : ℕ) (k : Fin P.n0) :
    (baseB P r k + σ * baseB P (r + 1) k) ∈ Zl p ∧ (baseL P r k + σ * baseL P (r + 1) k) ∈ Zl p :=
  ⟨add_mem (baseB_mem hp2 hH r k) (mul_mem (intCast_mem_Zl σ) (baseB_mem hp2 hH _ k)),
   add_mem (baseL_mem hp2 r k) (mul_mem (intCast_mem_Zl σ) (baseL_mem hp2 _ k))⟩

theorem seedZp_map_padic (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (σ : ℤ) :
    (seedZp P p σ).map (algebraMap ℤ_[p] ℚ_[p]) = (gSeed P σ).map (algebraMap ℚ ℚ_[p]) := by
  have h1 := RingHom.map_det (Polynomial.mapRingHom (algebraMap ℤ_[p] ℚ_[p])) (seedZpMatrix P p σ)
  have h2 := RingHom.map_det (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p])) (seedMatrix P σ)
  change (seedZp P p σ).map _ = (gSeed P σ).map _
  unfold seedZp gSeed
  rw [Polynomial.coe_mapRingHom] at h1 h2
  rw [h1, h2]
  congr 1
  ext r k
  have e := seed_entry_mem hp2 hH σ r.val k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, seedZpMatrix, seedMatrix, Matrix.of_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, liftZ_map e.1, liftZ_map e.2]

theorem seedZp_map_residue (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (σ : ℤ) :
    (seedZp P p σ).map PadicInt.toZMod = resSeed P p (σ : ZMod p) := by
  have h1 := RingHom.map_det (Polynomial.mapRingHom (PadicInt.toZMod (p := p))) (seedZpMatrix P p σ)
  unfold seedZp resSeed
  rw [Polynomial.coe_mapRingHom] at h1
  rw [h1]
  refine congrArg Matrix.det (Matrix.ext fun r k => ?_)
  have e := seed_entry_mem hp2 hH σ r.val k
  have hb : ∀ r' : ℕ, bres P p r' k = red p (baseB P r' k) := fun r' =>
    (red_eq_res (baseB_den hp2 hH r' k)).symm
  have hl : ∀ r' : ℕ, lres P p r' k = red p (baseL P r' k) := fun r' =>
    (red_eq_res (baseL_den hp2 r' k)).symm
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, seedZpMatrix, resSeedMatrix,
    Matrix.of_apply, Polynomial.coe_mapRingHom]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
    liftZ_red e.1, liftZ_red e.2, hb r.val, hb (r.val + 1), hl r.val, hl (r.val + 1)]
  rw [red_add (baseB_mem hp2 hH _ k) (mul_mem (intCast_mem_Zl σ) (baseB_mem hp2 hH _ k)),
    red_mul (intCast_mem_Zl σ) (baseB_mem hp2 hH _ k), red_intCast,
    red_add (baseL_mem hp2 _ k) (mul_mem (intCast_mem_Zl σ) (baseL_mem hp2 _ k)),
    red_mul (intCast_mem_Zl σ) (baseL_mem hp2 _ k), red_intCast]

end CatalanCore.GNV
