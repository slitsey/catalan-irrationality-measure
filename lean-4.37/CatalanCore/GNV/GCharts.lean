module

public import CatalanCore.GNV.GPencilDeg
public import CatalanCore.GNV.GFamily
public import CatalanCore.Uniform.NV.Mech.PrimeDilationValuation

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric CatalanCore.Uniform
open OAI.InternalCatalan (palindromicTransitionMatrix det_palindromicTransitionMatrix_ne_zero)

/-- Integral and reciprocal charts from an integral pencil whose reduction has the
product shape and the exact degree. -/
theorem charts_of_integral_pencil {p : ℕ} [Fact p.Prime] {value : ℚ} {k : ℕ}
    (g : Fin k → ℤ[X]) (Pz : ℤ_[p][X]) (D : ℕ) (hdeg : Pz.natDegree ≤ D)
    (y m : ℚ_[p]) (hm : m ≠ 0)
    (he : algebraMap ℚ ℚ_[p] value = m * Pz.eval₂ (algebraMap ℤ_[p] ℚ_[p]) y)
    (u : (ZMod p)ˣ) (slope : Fin k → (ZMod p)ˣ) (exponent : Fin k → ℕ)
    (hred : Pz.map PadicInt.toZMod = C (u : ZMod p) *
      ∏ i : Fin k, (((g i).map (Int.castRingHom (ZMod p))).comp
        (C (slope i : ZMod p) * X + C 0)) ^ exponent i)
    (hlead : (Pz.map PadicInt.toZMod).coeff D ≠ 0) :
    Nonempty (PrimeDilationChart g p value) ∨
      Nonempty (PrimeDilationChart (fun i : Fin 0 => i.elim0) p value) := by
  by_cases hy : ‖y‖ ≤ 1
  · let z : ℤ_[p] := ⟨y, hy⟩
    refine Or.inl ⟨{
      polynomial := Pz
      coordinate := z
      multiplier := m
      multiplier_ne_zero := hm
      evaluation := ?_
      residueUnit := u
      slope := slope
      offset := fun _ => 0
      exponent := exponent
      reduction := hred
    }⟩
    rw [he]
    change m * Pz.eval₂ (algebraMap ℤ_[p] ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p] z) =
      m * algebraMap ℤ_[p] ℚ_[p] (Pz.eval z)
    rw [eval₂_at_apply]
  · have hc : Pz.coeff D ≠ 0 := by
      intro h
      apply hlead
      rw [coeff_map, h, map_zero]
    have hnd : Pz.natDegree = D :=
      le_antisymm hdeg (le_natDegree_of_ne_zero hc)
    have hLead : IsUnit Pz.leadingCoeff := by
      apply padicInt_isUnit_of_residue_ne_zero
      rw [leadingCoeff, hnd, ← coeff_map]
      exact hlead
    exact Or.inr (nonintegralPrimeDilationChart Pz y (lt_of_not_ge hy) m hm hLead he)

/-- The product reshaping of the three residue seeds into the chart format. -/
theorem seedProduct_models_G {p : ℕ} [Fact p.Prime]
    (f : Fin 3 → (ZMod p)[X]) (g : Fin 3 → ℤ[X]) (m : Fin 3 → ℤ)
    (phase : ZMod p) (hphase : phase ≠ 0) (hm : ∀ i, (m i : ZMod p) ≠ 0)
    (hseed : ∀ i, ∃ u : (ZMod p)ˣ,
      f i = C (u : ZMod p) * ((g i).map (Int.castRingHom (ZMod p))).comp (C (m i : ZMod p) * X))
    (a : (ZMod p)ˣ) (exponent : Fin 3 → ℕ) :
    ∃ (u : (ZMod p)ˣ) (slope : Fin 3 → (ZMod p)ˣ),
      C (a : ZMod p) * (∏ i, ((f i).comp (C phase * X)) ^ exponent i) =
        C (u : ZMod p) * ∏ i,
          (((g i).map (Int.castRingHom (ZMod p))).comp (C (slope i : ZMod p) * X + C 0)) ^ exponent i := by
  classical
  choose u hu using hseed
  let slope (i : Fin 3) : (ZMod p)ˣ := Units.mk0 ((m i : ZMod p) * phase) (mul_ne_zero (hm i) hphase)
  let c := (a : ZMod p) * ∏ i, (u i : ZMod p) ^ exponent i
  have hc : c ≠ 0 := mul_ne_zero a.ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (u i).ne_zero))
  let G (i : Fin 3) := ((g i).map (Int.castRingHom (ZMod p))).comp (C (slope i : ZMod p) * X + C 0)
  have he (i : Fin 3) : (f i).comp (C phase * X) = C (u i : ZMod p) * G i := by
    rw [hu i, mul_comp, C_comp, comp_assoc]
    simp only [mul_comp, C_comp, X_comp, G, map_zero, add_zero, slope, Units.val_mk0]
    rw [← mul_assoc, ← map_mul]
  refine ⟨Units.mk0 c hc, slope, ?_⟩
  change C (a : ZMod p) * (∏ i, ((f i).comp (C phase * X)) ^ exponent i) =
    C c * ∏ i, (G i) ^ exponent i
  simp only [he, mul_pow, Finset.prod_mul_distrib, c, map_mul, map_prod, map_pow, mul_assoc]

end CatalanCore.GNV
