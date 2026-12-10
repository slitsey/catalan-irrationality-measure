module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OffRealFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

noncomputable def germRawRow (p : Beta.Tuple) (t : ℂ) (right : Bool) (S : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(Real.pi*Complex.I)*(if right then t/2 else 1)*
    ((1-1/z)^p.h*z^(-p.C)*(z+S z)^(-p.g))/S z

noncomputable def germLens (P : Parameters) (I : Fin 9) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (upper : Bool) (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  let p := Beta.tuple P j o
  let s : ℂ := if upper then -1 else 1
  let c := (z+S z)^(2*p.g)*ρ k
  let r := if I = 1 then s*(germRawRow p t false S z)⁻¹
    else if I = 7 then s*(germRawRow p t true S z)⁻¹ else 0
  let b := if I = 4 then s*(Seams.columnProduct p z)⁻¹ else 0
  (1+single 1 0 c)*(1+single 2 0 r)*(1+single 3 2 b)

theorem germRawRow_ne (p : Beta.Tuple) (t : ℂ) (right : Bool) (S : ℂ → ℂ) {z : ℂ}
    (ht : t ≠ 0) (hz : z ≠ 0) (h1 : z ≠ 1) (hS : S z ≠ 0) (hQ : z+S z ≠ 0) :
    germRawRow p t right S z ≠ 0 := by
  have hf : (if right then t/2 else 1 : ℂ) ≠ 0 := by cases right <;> simp [ht]
  unfold germRawRow
  exact div_ne_zero (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero)) hf)
    (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (Weights.one_sub_inv_ne_zero hz h1))
      (zpow_ne_zero _ hz)) (zpow_ne_zero _ hQ))) hS

theorem germRawRow_analyticAt (p : Beta.Tuple) (t : ℂ) (right : Bool) {S : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ 0) (h1 : z ≠ 1) (hS : AnalyticAt ℂ S z) (hS0 : S z ≠ 0) (hQ : z+S z ≠ 0) :
    AnalyticAt ℂ (germRawRow p t right S) z := by
  unfold germRawRow
  exact ((analyticAt_const.mul analyticAt_const).mul
    ((((analyticAt_const.sub (analyticAt_const.div analyticAt_id hz)).zpow
      (Weights.one_sub_inv_ne_zero hz h1)).mul (analyticAt_id.zpow hz)).mul
        ((analyticAt_id.add hS).zpow hQ))).div hS hS0

theorem germLens_unit (P : Parameters) (I : Fin 9) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (upper : Bool) (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) :
    IsUnit (germLens P I ρ S upper j t k o z) :=
  ((unit_elementary 1 0 (by norm_num) _).mul (unit_elementary 2 0 (by norm_num) _)).mul
    (unit_elementary 3 2 (by norm_num) _)

theorem germLens_analyticAt (P : Parameters) (I : Fin 9) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (upper : Bool) (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ}
    (ht : t ≠ 0) (hz : z ≠ 0) (h1 : z ≠ 1) (hS : AnalyticAt ℂ S z)
    (hS0 : S z ≠ 0) (hQ : z+S z ≠ 0) : AnalyticAt ℂ (germLens P I ρ S upper j t k o) z := by
  have hc : AnalyticAt ℂ (fun w => (w+S w)^(2*(Beta.tuple P j o).g)*ρ k) z :=
    ((analyticAt_id.add hS).zpow hQ).mul analyticAt_const
  have hr (right : Bool) : AnalyticAt ℂ (fun w => (if upper then (-1 : ℂ) else 1)*(germRawRow (Beta.tuple P j o) t right S w)⁻¹) z :=
    analyticAt_const.mul ((germRawRow_analyticAt _ t right hz h1 hS hS0 hQ).inv
      (germRawRow_ne _ t right S ht hz h1 hS0 hQ))
  have hb : AnalyticAt ℂ (fun w => (if upper then (-1 : ℂ) else 1)*(Seams.columnProduct (Beta.tuple P j o) w)⁻¹) z := by
    have ha : AnalyticAt ℂ (fun w : ℂ => w^(Beta.tuple P j o).b*(1-w)^(Beta.tuple P j o).q) z :=
      (analyticAt_id.zpow hz (n := (Beta.tuple P j o).b)).mul
      ((analyticAt_const.sub analyticAt_id).zpow (sub_ne_zero.mpr (Ne.symm h1)) (n := (Beta.tuple P j o).q))
    exact analyticAt_const.mul (ha.inv (mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1)))))
  unfold germLens
  apply AnalyticAt.mul
  · apply AnalyticAt.mul (elementary_analyticAt 1 0 hc)
    by_cases hi : I = 1
    · simpa only [hi,ite_true] using elementary_analyticAt 2 0 (hr false)
    · by_cases hi7 : I = 7
      · simpa [hi,hi7] using elementary_analyticAt 2 0 (hr true)
      · simp only [hi,hi7,ite_false]
        exact elementary_analyticAt 2 0 analyticAt_const
  · by_cases hi : I = 4
    · simpa only [hi,ite_true] using elementary_analyticAt 3 2 hb
    · simp only [hi,ite_false]
      exact elementary_analyticAt 3 2 analyticAt_const

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

