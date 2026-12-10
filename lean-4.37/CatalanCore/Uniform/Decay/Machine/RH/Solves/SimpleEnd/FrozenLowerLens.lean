module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawWeightAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpenedFrame
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def frozenLowerFirst (P : Parameters) (k : Fin 6) (j : ℕ) (χ : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  1+Matrix.single 1 0 (reflectedScalar Beta.z₂ z^(2*(Beta.tuple P j o).g)*firstCoupling k χ)

def frozenLowerBand (P : Parameters) (k : Fin 6) (j : ℕ) (t : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  1+Matrix.single (activeFirst k) (activeSecond k) (if k = 1 then 0 else (rawOpeningWeight P k j t o z)⁻¹)

def frozenLowerLens (P : Parameters) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  frozenLowerFirst P k j χ o z*frozenLowerBand P k j t o z

theorem frozenLowerLens_unit (P : Parameters) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) (z : ℂ) :
    IsUnit (frozenLowerLens P k j t χ o z) := by
  apply (unit_elementary 1 0 (by norm_num) _).mul
  apply unit_elementary
  fin_cases k <;> norm_num [activeFirst,activeSecond]

theorem frozenLowerFirst_analytic (P : Parameters) (k : Fin 6) (j : ℕ) (χ : ℂ) (o : Offset P) {z : ℂ}
    (hs : firstCoupling k χ ≠ 0 → AnalyticAt ℂ Beta.z₂ (star z)) :
    AnalyticAt ℂ (frozenLowerFirst P k j χ o) z := by
  by_cases hc : firstCoupling k χ = 0
  · have he : frozenLowerFirst P k j χ o = fun _ => (1 : Mat) := by
      funext w
      simp [frozenLowerFirst,hc]
    rw [he]
    exact analyticAt_const
  · apply ContourProof.elementary_analyticAt
    exact ((analytic_reflection_at (hs hc)).fun_zpow
      (by simpa [reflectedScalar] using star_ne_zero.mpr (Beta.z₂_ne_zero (star z)))).mul analyticAt_const

theorem frozenLowerBand_analytic (P : Parameters) (k : Fin 6) (j : ℕ) (o : Offset P) {t z : ℂ}
    (hr : k ≠ 1 → AnalyticAt ℂ (rawOpeningWeight P k j t o) z ∧ rawOpeningWeight P k j t o z ≠ 0) :
    AnalyticAt ℂ (frozenLowerBand P k j t o) z := by
  apply ContourProof.elementary_analyticAt
  by_cases hk : k = 1
  · simpa only [hk,ite_true] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  · simpa only [hk,ite_false] using (hr hk).1.fun_inv (hr hk).2

def expectedLowerRaw {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k)
    (j : ℕ) (t χ : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  finiteOpenedLower E j t o z*(frozenLowerLens P k j t χ o z)⁻¹

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
