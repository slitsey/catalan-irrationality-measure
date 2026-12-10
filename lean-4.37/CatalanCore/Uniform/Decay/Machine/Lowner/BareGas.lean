module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GasLink
import all CatalanCore.Uniform.Decay.Class.ClassDB1
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open scoped ENNReal BigOperators

noncomputable def barePolynomialGasTerm (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n p : ℕ) {k : ℕ} (S : Finset Site) (u : Fin k → Site) : ℝ≥0∞ :=
  ENNReal.ofReal (unitGasTerm Prod.fst (fun _ => 1) (atomDensity D pt ρ n) S u)*
    ∏ j,ENNReal.ofReal ((1+‖(u j).1‖)^p)

theorem mixedDensity_nonneg (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ) (n : ℕ) (s : Site) :
    0≤mixedDensity D pt ρ n s := by
  unfold mixedDensity
  split_ifs <;> simp only [atomDensity,continuumDensity] <;> positivity

theorem barePolynomialGasTerm_measurable (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n p k : ℕ) (S : Finset Site) : Measurable (barePolynomialGasTerm D pt ρ n p (k := k) S) := by
  classical
  unfold barePolynomialGasTerm
  apply Measurable.mul
  · exact ENNReal.measurable_ofReal.comp (measurable_unitGasTerm Prod.fst _ _ measurable_fst measurable_const S)
  · exact Finset.measurable_prod _ fun j _ =>
      ((measurable_const.add (measurable_fst.comp (measurable_pi_apply j)).norm).pow_const p).ennreal_ofReal

theorem polynomialGasTerm_density_factor (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n p : ℕ) {k : ℕ} (S : Finset Site) (u : Fin k → Site) :
    polynomialGasTerm D pt ρ n p S u =
      (∏ j,ENNReal.ofReal (mixedDensity D pt ρ n (u j)))*barePolynomialGasTerm D pt ρ n p S u := by
  classical
  have hp : 0≤∏ j,mixedDensity D pt ρ n (u j) :=
    Finset.prod_nonneg fun j _ => mixedDensity_nonneg D pt ρ n (u j)
  have he : unitGasTerm Prod.fst (mixedDensity D pt ρ n) (atomDensity D pt ρ n) S u =
      (∏ j,mixedDensity D pt ρ n (u j))*unitGasTerm Prod.fst (fun _ => 1) (atomDensity D pt ρ n) S u := by
    unfold unitGasTerm
    simp only [Finset.prod_const_one, mul_one]
    ac_rfl
  rw [polynomialGasTerm,he,ENNReal.ofReal_mul hp,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => mixedDensity_nonneg D pt ρ n (u j)),barePolynomialGasTerm]
  ac_rfl

theorem barePolynomialGasTerm_collision (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n p : ℕ) {k : ℕ} (S : Finset Site) (u : Fin k → Site) {i j : Fin k}
    (hij : i≠j) (hu : u i=u j) : barePolynomialGasTerm D pt ρ n p S u=0 := by
  classical
  letI : DecidableEq Site := Classical.decEq _
  have hzero := unit_interaction_eq_zero (Prod.fst ∘ Sum.elim u (Subtype.val : S → Site))
    (i := Sum.inl i) (j := Sum.inl j) (fun h => hij (Sum.inl.inj h).symm)
    (congrArg Prod.fst hu)
  unfold barePolynomialGasTerm unitGasTerm
  simp only [hzero,mul_zero,ENNReal.ofReal_zero,zero_mul]

end CatalanCore.Uniform.Decay.Machine.Lowner
