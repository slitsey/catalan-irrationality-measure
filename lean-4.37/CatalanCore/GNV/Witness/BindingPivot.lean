module

public import CatalanCore.GNV.Witness.Binding

/-!
# Binding certificate with a row permutation

`BindingCert` plus a row permutation `pi` of the base matrix: `B.submatrix pi id = LB * UB` with
`LB`, `UB` triangular (a pivoted `LU`), and `b0 = sign pi * (prod LB_ii) * (prod UB_ii)`.  Generic
in `P, p, σ, stored`; no seed data.
-/

@[expose] public section

open Polynomial Matrix
open CatalanMeasure.Parametric CatalanCore.GNV.Witness.PencilW

namespace CatalanCore.GNV.Witness


/-- `BindingCert` with a row permutation `pi` for the pivoted `LU` factorisation of `B`
(`B` itself has a zero leading minor at this seed). -/
structure BindingCertP (P : Parameters) (p : ℕ) [Fact p.Prime] (σ : ZMod p) (k : ℕ)
    (stored : (ZMod p)[X]) where
  hsize : k + 1 = P.n0 - P.g0
  B : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  L : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  hB : ∀ r c, B r c = bres P p r.val c + σ * bres P p (r.val + 1) c
  hL : ∀ r c, L r c = lres P p r.val c + σ * lres P p (r.val + 1) c
  U : Matrix (Fin P.n0) (Fin (k + 1)) (ZMod p)
  S : Matrix (Fin P.n0) (Fin (k + 1)) (ZMod p)
  V : Matrix (Fin (k + 1)) (Fin P.n0) (ZMod p)
  hUV : L = U * V
  hS : B * S = -U
  T : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)
  coeff : Fin (k + 1) → ZMod p
  hsim : (V * S) * T = T * companion coeff
  pi : Equiv.Perm (Fin P.n0)
  LB : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  UB : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)
  hLB : ∀ i j, i < j → LB i j = 0
  hUB : ∀ i j, j < i → UB i j = 0
  hBLU : B.submatrix pi id = LB * UB
  b0 : ZMod p
  hb0 : (((Equiv.Perm.sign pi : ℤˣ) : ℤ) : ZMod p) * ((∏ i, LB i i) * ∏ i, UB i i) = b0
  LT : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)
  UT : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p)
  hLT : ∀ i j, i < j → LT i j = 0
  hUT : ∀ i j, j < i → UT i j = 0
  hTLU : T = LT * UT
  hTunit : (∏ i, LT i i) * (∏ i, UT i i) ≠ 0
  hstored : stored = C b0 *
    ((X : (ZMod p)[X]) ^ (k + 1) + ∑ i : Fin (k + 1), C (coeff i) * X ^ i.val).reverse

theorem BindingCertP.resSeed_eq {P : Parameters} {p : ℕ} [Fact p.Prime] {σ : ZMod p} {k : ℕ}
    {stored : (ZMod p)[X]} (cert : BindingCertP P p σ k stored) : resSeed P p σ = stored := by
  have hk : k + 1 ≤ P.n0 := by have := cert.hsize; omega
  have hT : cert.T.det ≠ 0 := by
    rw [det_of_LU cert.T cert.LT cert.UT cert.hLT cert.hUT cert.hTLU]
    exact cert.hTunit
  have h1 := thin_pencil_to_companion hk cert.B cert.L cert.U cert.S cert.V cert.T cert.coeff
    cert.hUV cert.hS hT cert.hsim
  have h2 : cert.B.det = cert.b0 := by
    have hd := Matrix.det_permute cert.pi cert.B
    rw [cert.hBLU, det_of_LU (cert.LB * cert.UB) cert.LB cert.UB cert.hLB
      cert.hUB rfl] at hd
    rw [← cert.hb0]
    rcases Int.units_eq_one_or (Equiv.Perm.sign cert.pi) with h | h
    · rw [h] at hd ⊢
      simpa using hd.symm
    · rw [h] at hd ⊢
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hd ⊢
      linear_combination hd
  have hm : resSeedMatrix P p σ = cert.B.map C + (X : (ZMod p)[X]) • cert.L.map C := by
    ext r c
    simp only [resSeedMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, cert.hB, cert.hL, map_add, map_mul]
  unfold resSeed
  rw [hm, h1, h2]
  exact cert.hstored.symm

end CatalanCore.GNV.Witness
