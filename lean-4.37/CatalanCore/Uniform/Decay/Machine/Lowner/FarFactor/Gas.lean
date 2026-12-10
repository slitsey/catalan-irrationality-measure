module

public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Kernel

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open MeasureTheory Filter
open CatalanCore.Uniform.Decay.Class
open scoped ENNReal BigOperators Classical

 theorem unitGasTerm_polynomial_factor {X : Type} [MeasurableSpace X] [Nonempty X]
    (μ : Measure X) [SigmaFinite μ] (point : X → ℂ) (hpoint : Measurable point)
    (V : ℂ → ℝ) (hV : Continuous V) (n K p : ℕ) (B : ℝ) (hB : 0≤B)
    (hpoly : ∀ P : Polynomial ℂ,P.natDegree≤K*n →
      (∫⁻ x,ENNReal.ofReal ((1+‖point x‖)^p*polynomialField V n P (point x)) ∂μ)≤
        ENNReal.ofReal B*(∫⁻ x,ENNReal.ofReal (polynomialField V n P (point x)) ∂μ))
    (k : ℕ) (w : X → ℝ) (hw : ∀ x,0≤w x) (S : Finset X) (hcount : k+S.card≤K*n) :
    (∫⁻ u : Fin k → X,ENNReal.ofReal (unitGasTerm point
      (fun x=>Real.exp (-(n:ℝ)*V (point x))) w S u)*(∏ j,ENNReal.ofReal ((1+‖point (u j)‖)^p))
      ∂Measure.pi (fun _=>μ))≤
    (ENNReal.ofReal B)^k*(∫⁻ u : Fin k → X,ENNReal.ofReal (unitGasTerm point
      (fun x=>Real.exp (-(n:ℝ)*V (point x))) w S u) ∂Measure.pi (fun _=>μ)) := by
  let F : (Fin k → X) → ℝ≥0∞ := fun u=>ENNReal.ofReal (unitGasTerm point
    (fun x=>Real.exp (-(n:ℝ)*V (point x))) w S u)
  let W : X → ℝ≥0∞ := fun x=>ENNReal.ofReal ((1+‖point x‖)^p)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (measurable_unitGasTerm point _ w hpoint (by fun_prop) S)
  have hW : Measurable W := by dsimp [W];fun_prop
  have hcond : ∀ i : Fin k,∀ u : Fin k → X,
      (∫⁻ x,F (Function.update u i x)*W x ∂μ)≤
        ENNReal.ofReal B*(∫⁻ x,F (Function.update u i x) ∂μ) := by
    intro i u
    obtain ⟨P,C,hC,hdeg,he⟩ := unitGasTerm_coordinate_polynomial point V n k w hw S u i
    have hp := hpoly P (hdeg.trans hcount)
    have hfield : Measurable (fun x=>ENNReal.ofReal (polynomialField V n P (point x))) :=
      ENNReal.measurable_ofReal.comp ((polynomialField_continuous V hV n P).measurable.comp hpoint)
    have hweighted : Measurable (fun x=>ENNReal.ofReal ((1+‖point x‖)^p*polynomialField V n P (point x))) := by
      apply ENNReal.measurable_ofReal.comp
      exact ((measurable_const.add hpoint.norm).pow_const p).mul ((polynomialField_continuous V hV n P).measurable.comp hpoint)
    change (∫⁻ x,ENNReal.ofReal (unitGasTerm point _ w S (Function.update u i x))*W x ∂μ)≤
      ENNReal.ofReal B*(∫⁻ x,ENNReal.ofReal (unitGasTerm point _ w S (Function.update u i x)) ∂μ)
    simp_rw [he,ENNReal.ofReal_mul hC]
    have hleft : (fun x=>ENNReal.ofReal C*ENNReal.ofReal (polynomialField V n P (point x))*W x)=
        (fun x=>ENNReal.ofReal C*ENNReal.ofReal ((1+‖point x‖)^p*polynomialField V n P (point x))) := by
      funext x
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤(1+‖point x‖)^p)]
      dsimp [W]
      ac_rfl
    rw [hleft,lintegral_const_mul _ hweighted,lintegral_const_mul _ hfield]
    have hh := mul_le_mul (le_refl (ENNReal.ofReal C)) hp bot_le bot_le
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
  simpa only [Fintype.card_fin] using product_weight_remove μ F hF W hW (ENNReal.ofReal B) ENNReal.ofReal_ne_top hcond

 theorem factor_budget_eventually (A J H : ℝ) (p : ℕ) (hA : 1≤A) (hJ : 0≤J) (hH : 0≤H)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ k : ℕ,(k:ℝ)≤H*n →
      ((1+A*(n:ℝ))^p+J)^k≤Real.exp (ε*(n:ℝ)^2) := by
  let C : ℝ := (1+A)^p+J+1
  have hA0 : 0≤A := by linarith
  have hC : 1≤C := by dsimp [C];have := pow_nonneg (show (0:ℝ)≤1+A by positivity) p;linarith
  filter_upwards [Pointwise.source_error_eventually C H 0 p hC hH (le_refl 0) hε,eventually_gt_atTop 0]
    with n hn hn0 k hk
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn0
  have hp : (1:ℝ)≤(n:ℝ)^p := one_le_pow₀ hn1
  have hbase : (1+A*(n:ℝ))^p+J≤C*(n:ℝ)^p := by
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤1+A*n by positivity) (show 1+A*(n:ℝ)≤(1+A)*n by linarith) p
    rw [mul_pow] at hh
    have hJ' := mul_le_mul_of_nonneg_left hp hJ
    dsimp [C]
    nlinarith
  have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(1+A*(n:ℝ))^p+J) hbase k
  exact hh.trans (by simpa using hn k hk)

#print axioms unitGasTerm_polynomial_factor
#print axioms factor_budget_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor

