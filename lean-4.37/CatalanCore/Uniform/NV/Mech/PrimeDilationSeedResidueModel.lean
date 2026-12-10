module

public import CatalanCore.Uniform.NV.Mech.PrimeDilationLocalUnits
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace CatalanCore.Uniform

open Polynomial

/-- The residue seed is a unit multiple of its monic integer model with a
unit scaling of the residue parameter. -/
theorem seed_residue_comp_integral_model {p : ℕ} [Fact p.Prime]
    (f : ℚ[X]) (P : ℤ_[p][X]) (g : ℤ[X]) (m : ℤ)
    (hP : P.map (algebraMap ℤ_[p] ℚ_[p]) = f.map (algebraMap ℚ ℚ_[p]))
    (hG : g.map (Int.castRingHom ℚ) = (f * C f.leadingCoeff⁻¹).scaleRoots (m : ℚ))
    (hL : IsUnit P.leadingCoeff) (hm : (m : ZMod p) ≠ 0) :
    P.map PadicInt.toZMod =
      C (PadicInt.toZMod P.leadingCoeff / (m : ZMod p) ^ P.natDegree) *
        (g.map (Int.castRingHom (ZMod p))).comp (C (m : ZMod p) * X) := by
  let ψ := algebraMap ℤ_[p] ℚ_[p]
  let η := algebraMap ℚ ℚ_[p]
  let μ := PadicInt.toZMod (p := p)
  let u := hL.unit
  let U := P * C (↑u⁻¹ : ℤ_[p])
  change P.map ψ = f.map η at hP
  have hUm : U.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hL.unit_spec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  have hlf : η f.leadingCoeff = ψ (u : ℤ_[p]) := by
    have hc := congrArg leadingCoeff hP
    rw [leadingCoeff_map_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]),
      leadingCoeff_map_of_injective η.injective] at hc
    rw [hL.unit_spec]
    exact hc.symm
  have hli : ψ (↑u⁻¹ : ℤ_[p]) = (η f.leadingCoeff)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [hlf, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hU : U.map ψ = (f * C f.leadingCoeff⁻¹).map η := by
    simp only [U, Polynomial.map_mul, map_C, hP, hli, map_inv₀]
  have hgU : g.map (Int.castRingHom ℤ_[p]) = U.scaleRoots (m : ℤ_[p]) := by
    apply map_injective ψ (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [map_map, map_scaleRoots U _ ψ (by simp [hUm.leadingCoeff]), hU]
    have hfm : (f * C f.leadingCoeff⁻¹).Monic := by
      have hfn : f ≠ 0 := by
        intro hz
        have he : η f.leadingCoeff = 0 := by simp [hz]
        exact (u.isUnit.map ψ).ne_zero (hlf.symm.trans he)
      exact monic_mul_leadingCoeff_inv hfn
    have hmp : ψ (m : ℤ_[p]) = η (m : ℚ) := by rw [map_intCast, map_intCast]
    rw [hmp, ← map_scaleRoots (f * C f.leadingCoeff⁻¹) (m : ℚ) η (by simp [hfm.leadingCoeff]),
      ← hG, map_map]
    congr 1
  have hGmod : g.map (Int.castRingHom (ZMod p)) = (U.map μ).scaleRoots (m : ZMod p) := by
    have h := congrArg (mapRingHom μ) hgU
    simp only [coe_mapRingHom, map_map, map_scaleRoots U _ μ (by simp [hUm.leadingCoeff]),
      map_intCast] at h
    have he : μ.comp (Int.castRingHom ℤ_[p]) = Int.castRingHom (ZMod p) := by ext; simp
    rwa [he] at h
  let V := P.map μ
  let c := μ (u : ℤ_[p])
  have hc : c ≠ 0 := (u.isUnit.map μ).ne_zero
  have hci : μ (↑u⁻¹ : ℤ_[p]) = c⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul μ, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hV : (U.map μ) = V * C c⁻¹ := by
    simp only [U, V, Polynomial.map_mul, map_C, hci]
  have hd : (U.map μ).natDegree = P.natDegree := by
    rw [hUm.natDegree_map]
    exact natDegree_mul_C_of_isUnit (u⁻¹).isUnit P
  have hcomp := scaleRoots_eval₂_mul (p := U.map μ) (C : ZMod p →+* (ZMod p)[X])
    (X : (ZMod p)[X]) (m : ZMod p)
  change ((U.map μ).scaleRoots (m : ZMod p)).comp (C (m : ZMod p) * X) =
    C (m : ZMod p) ^ (U.map μ).natDegree * (U.map μ).comp X at hcomp
  rw [← hGmod, comp_X, hd, hV] at hcomp
  rw [← hL.unit_spec]
  change V = C (c / (m : ZMod p) ^ P.natDegree) * _
  rw [hcomp, ← map_pow]
  have hscalar : C (c / (m : ZMod p) ^ P.natDegree) * C ((m : ZMod p) ^ P.natDegree) *
      C c⁻¹ = 1 := by
    rw [← map_mul, ← map_mul, ← map_one C]
    congr 1
    field_simp
  calc
    V = (C (c / (m : ZMod p) ^ P.natDegree) * C ((m : ZMod p) ^ P.natDegree) *
        C c⁻¹) * V := by rw [hscalar, one_mul]
    _ = _ := by ring

#print axioms seed_residue_comp_integral_model

end CatalanCore.Uniform
