module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenLowerLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RootReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator Classical

/-- The elementary opening remaining after the frozen lower lens is removed. -/
def lowerResidualOpening (P : Parameters) (D : Lenses) (k : Fin 6) (j : ℕ)
    (t : ℂ) (o : Offset P) (z : ℂ) : ℂ :=
  if k = 1 then if z ∈ D.left then Beta.z₂ z^(2*(Beta.tuple P j o).g) else 0
  else if star z ∈ bandOpening D k then 0 else -(rawOpeningWeight P k j t o z)⁻¹

def lowerRawOpening (P : Parameters) (D : Lenses) (k : Fin 6) (j : ℕ)
    (t : ℂ) (o : Offset P) (z : ℂ) : ℂ :=
  if k = 1 then if z ∈ D.left then Beta.z₂ z^(2*(Beta.tuple P j o).g) else 0
  else if star z ∈ bandOpening D k then (rawOpeningWeight P k j t o z)⁻¹ else 0

theorem lower_signedOpening {V : Set ℂ} (hV : V ⊆ {z : ℂ | 0 < z.im})
    {z : ℂ} (him : z.im < 0) (v : ℂ) :
    signedOpening V v z = if star z ∈ V then v⁻¹ else 0 := by
  have hz : z ∉ V := by intro hh; have h := hV hh; exact (not_lt_of_ge him.le) h
  simp only [signedOpening, hz, ite_false]

set_option maxHeartbeats 1200000 in
theorem lower_lens_factor {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) {z : ℂ}
    (him : z.im < 0) (hfirst : firstLensRegion D k z)
    (hinactive : ∀ i : Fin 3, openingIndex k ≠ some i → (starRingEnd ℂ) z ∉ closure (openingSet D i)) :
    lensMatrix P D j t χ o z = frozenLowerFirst P k j χ o z *
      (1 + Matrix.single (activeFirst k) (activeSecond k) (lowerRawOpening P D k j t o z)) := by
  have hn (i : Fin 3) (hi : openingIndex k ≠ some i) : (starRingEnd ℂ) z ∉ openingSet D i :=
    fun h => hinactive i hi (subset_closure h)
  have hq : reflectedScalar Beta.z₂ z = Beta.z₂ z := by
    simp only [reflectedScalar, ContourProof.z₂_star_nonreal him.ne, star_star]
  fin_cases k
  · have hl : z ∈ D.left := hfirst.1
    have hr : (starRingEnd ℂ) z ∉ D.rowRight := hn 1 (by norm_num [openingIndex])
    have hc : (starRingEnd ℂ) z ∉ D.column := hn 2 (by norm_num [openingIndex])
    simp [lensMatrix, lower_signedOpening hD.rowLeft_upper him, lower_signedOpening hD.rowRight_upper him,
      lower_signedOpening hD.column_upper him, hl, hr, hc, frozenLowerFirst, firstCoupling, hq,
      activeFirst, activeSecond, lowerRawOpening, rawOpeningWeight, bandOpening]
  · have hr : z ∉ D.right := fun h => hfirst (subset_closure h)
    have hlr : (starRingEnd ℂ) z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hrr : (starRingEnd ℂ) z ∉ D.rowRight := hn 1 (by norm_num [openingIndex])
    have hc : (starRingEnd ℂ) z ∉ D.column := hn 2 (by norm_num [openingIndex])
    by_cases hl : z ∈ D.left <;>
      simp [lensMatrix, lower_signedOpening hD.rowLeft_upper him, lower_signedOpening hD.rowRight_upper him,
        lower_signedOpening hD.column_upper him, hl, hr, hlr, hrr, hc, frozenLowerFirst, firstCoupling,
        activeFirst, activeSecond, lowerRawOpening]
  · have hl : z ∉ D.left := fun h => hfirst.1 (subset_closure h)
    have hr : z ∉ D.right := fun h => hfirst.2 (subset_closure h)
    have hlr : (starRingEnd ℂ) z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hrr : (starRingEnd ℂ) z ∉ D.rowRight := hn 1 (by norm_num [openingIndex])
    simp [lensMatrix, lower_signedOpening hD.rowLeft_upper him, lower_signedOpening hD.rowRight_upper him,
      lower_signedOpening hD.column_upper him, hl, hr, hlr, hrr, frozenLowerFirst, firstCoupling,
      activeFirst, activeSecond, lowerRawOpening, rawOpeningWeight, bandOpening, Seams.columnProduct]
  · have hl : z ∉ D.left := fun h => hfirst.1 (subset_closure h)
    have hr : z ∉ D.right := fun h => hfirst.2 (subset_closure h)
    have hlr : (starRingEnd ℂ) z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hrr : (starRingEnd ℂ) z ∉ D.rowRight := hn 1 (by norm_num [openingIndex])
    simp [lensMatrix, lower_signedOpening hD.rowLeft_upper him, lower_signedOpening hD.rowRight_upper him,
      lower_signedOpening hD.column_upper him, hl, hr, hlr, hrr, frozenLowerFirst, firstCoupling,
      activeFirst, activeSecond, lowerRawOpening, rawOpeningWeight, bandOpening, Seams.columnProduct]
  · have hr : z ∈ D.right := hfirst.1
    have hl : z ∉ D.left := fun h => hfirst.2 (subset_closure h)
    have hlr : (starRingEnd ℂ) z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hc : (starRingEnd ℂ) z ∉ D.column := hn 2 (by norm_num [openingIndex])
    simp [lensMatrix, lower_signedOpening hD.rowLeft_upper him, lower_signedOpening hD.rowRight_upper him,
      lower_signedOpening hD.column_upper him, hl, hr, hlr, hc, frozenLowerFirst, firstCoupling, hq,
      activeFirst, activeSecond, lowerRawOpening, rawOpeningWeight, bandOpening]
  · have hr : z ∈ D.right := hfirst.1
    have hl : z ∉ D.left := fun h => hfirst.2 (subset_closure h)
    have hlr : (starRingEnd ℂ) z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hc : (starRingEnd ℂ) z ∉ D.column := hn 2 (by norm_num [openingIndex])
    simp [lensMatrix, lower_signedOpening hD.rowLeft_upper him, lower_signedOpening hD.rowRight_upper him,
      lower_signedOpening hD.column_upper him, hl, hr, hlr, hc, frozenLowerFirst, firstCoupling, hq,
      activeFirst, activeSecond, lowerRawOpening, rawOpeningWeight, bandOpening]

theorem frozenLowerBand_residual (P : Parameters) (D : Lenses) (k : Fin 6) (j : ℕ)
    (t : ℂ) (o : Offset P) (z : ℂ) :
    frozenLowerBand P k j t o z *
      (1 + Matrix.single (activeFirst k) (activeSecond k) (lowerResidualOpening P D k j t o z)) =
      1 + Matrix.single (activeFirst k) (activeSecond k) (lowerRawOpening P D k j t o z) := by
  by_cases hk : k = 1
  · simp [frozenLowerBand, lowerResidualOpening, lowerRawOpening, hk]
  · by_cases ho : (starRingEnd ℂ) z ∈ bandOpening D k <;>
      simp [frozenLowerBand, lowerResidualOpening, lowerRawOpening, hk, ho]
    all_goals ext r a
    all_goals fin_cases k <;> norm_num at hk
    all_goals fin_cases r <;> fin_cases a <;> simp [activeFirst, activeSecond, Matrix.mul_apply,
      Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_succ, ho]

theorem lower_frozen_lens_cancel {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) {z : ℂ}
    (him : z.im < 0) (hfirst : firstLensRegion D k z)
    (hinactive : ∀ i : Fin 3, openingIndex k ≠ some i → (starRingEnd ℂ) z ∉ closure (openingSet D i)) :
    (frozenLowerLens P k j t χ o z)⁻¹ * lensMatrix P D j t χ o z =
      1 + Matrix.single (activeFirst k) (activeSecond k) (lowerResidualOpening P D k j t o z) := by
  have hf : lensMatrix P D j t χ o z = frozenLowerLens P k j t χ o z *
      (1 + Matrix.single (activeFirst k) (activeSecond k) (lowerResidualOpening P D k j t o z)) := by
    rw [lower_lens_factor hD k j t χ o him hfirst hinactive, ← frozenLowerBand_residual P D k j t o z]
    simp only [frozenLowerLens, Matrix.mul_assoc]
  rw [hf, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (frozenLowerLens_unit P k j t χ o z)), Matrix.one_mul]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd


