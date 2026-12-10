module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem place_one (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) : place e (1 : Mat2) 1 = 1 := by
  simp [place,Matrix.fromBlocks_one]

theorem place_inverse (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) {A B : Mat2} (hA : IsUnit A) (hB : IsUnit B) :
    (place e A B)⁻¹ = place e A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [place_mul, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hA),
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB), place_one]

def placeLinear (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) : (Mat2 × Mat2) →ₗ[ℂ] Mat where
  toFun := fun p => place e p.1 p.2
  map_add' := by
    intro A B
    ext r a
    change (Matrix.fromBlocks (A.1+B.1) 0 0 (A.2+B.2)) (e r) (e a) =
      (Matrix.fromBlocks A.1 0 0 A.2) (e r) (e a)+(Matrix.fromBlocks B.1 0 0 B.2) (e r) (e a)
    cases e r <;> cases e a <;> simp [Matrix.fromBlocks]
  map_smul' := by
    intro c A
    ext r a
    change (Matrix.fromBlocks (c • A.1) 0 0 (c • A.2)) (e r) (e a) =
      c * (Matrix.fromBlocks A.1 0 0 A.2) (e r) (e a)
    cases e r <;> cases e a <;> simp [Matrix.fromBlocks]

theorem uniform_place {ι α : Type*} {l : Filter ι} {K : Set α} {A B : ι → α → Mat2} {a b : α → Mat2}
    (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (hA : TendstoUniformlyOn A a l K)
    (hB : TendstoUniformlyOn B b l K) :
    TendstoUniformlyOn (fun j z => place e (A j z) (B j z))
      (fun z => place e (a z) (b z)) l K := by
  have hp := (placeLinear e).toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn (hA.prodMk hB)
  have hd : Tendsto (fun j : ι => (j,j)) l (l ×ˢ l) := tendsto_id.prodMk tendsto_id
  intro u hu
  exact hd.eventually (hp u hu)

set_option maxHeartbeats 800000 in
theorem placed_free (k : Fin 6) (κ : ℂ) :
    place (sheetPlacement k) (activeFree k κ) (spectatorFree k κ) =
      Matrix.diagonal (![1,κ⁻¹,1,1] : Fin 4 → ℂ) := by
  ext r a
  change (Matrix.fromBlocks _ 0 0 _) (sheetPlacement k r) (sheetPlacement k a) = _
  fin_cases k <;> fin_cases r <;> fin_cases a <;>
    norm_num [sheetPlacement,activeFree,spectatorFree,finSumFinEquiv,Fin.addCases,
      Equiv.swap_apply_def,Matrix.fromBlocks,Matrix.diagonal_apply]

set_option maxHeartbeats 800000 in
theorem placed_exp (k : Fin 6) (v : Fin 4 → ℂ) :
    place (sheetPlacement k) (expPair (v (activeSecond k)) (v (activeFirst k)))
      (expPair (v (passiveSheet k 0)) (v (passiveSheet k 1))) =
      Matrix.diagonal (fun a => exp (v a)) := by
  ext r a
  change (Matrix.fromBlocks _ 0 0 _) (sheetPlacement k r) (sheetPlacement k a) = _
  fin_cases k <;> fin_cases r <;> fin_cases a <;>
    norm_num [sheetPlacement,expPair,activeFirst,activeSecond,passiveSheet,finSumFinEquiv,
      Fin.addCases,Equiv.swap_apply_def,Matrix.fromBlocks,Matrix.diagonal_apply]

theorem outer_factor_upper {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    outer C j z = Matrix.diagonal (fun a => exp ((P.n0*j : ℝ)*C.g a z)) *
      Matrix.diagonal (![1,(gapPhase C j)⁻¹,1,1] : Fin 4 → ℂ) := by
  rw [Matrix.diagonal_mul_diagonal]
  simp only [outer,phase,hz,ite_true,Seams.freePhase_eq_gapPhase_inv]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

