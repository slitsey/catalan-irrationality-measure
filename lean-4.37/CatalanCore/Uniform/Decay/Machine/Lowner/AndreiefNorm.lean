module
public import CatalanLambda.Decay.AndreiefGeneric
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory
open scoped BigOperators

/-- Integrability of the absolute Andréief integrand follows from its pair moments. -/
theorem integrable_andreief_term {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {k : ℕ} (w : X → ℂ) (f g : Fin k → X → ℂ)
    (h : ∀ i j, Integrable (fun z => w z * f i z * g j z) μ) :
    Integrable (fun q : Fin k → X => (∏ l, ‖w (q l)‖) *
      ‖(Matrix.of fun i l => f i (q l)).det‖ * ‖(Matrix.of fun j l => g j (q l)).det‖)
      (Measure.pi fun _ => μ) := by
  classical
  let v (σ : Equiv.Perm (Fin k)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let F (q : Fin k → X) : ℂ := (∏ l, w (q l)) *
    (Matrix.of fun i l => f i (q l)).det * (Matrix.of fun j l => g j (q l)).det
  have he : F = fun q => ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      (v σ * v τ) * ∏ l, (w (q l) * f (σ l) (q l) * g (τ l) (q l)) := by
    funext q
    unfold F
    rw [Matrix.det_apply, Matrix.det_apply]
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [Finset.prod_mul_distrib, v]
    ring
  have hi : Integrable F (Measure.pi fun _ => μ) := by
    rw [he]
    exact integrable_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ =>
      (Integrable.fintype_prod (f := fun l z => w z * f (σ l) z * g (τ l) z)
        fun l => h (σ l) (τ l)).const_mul _))
  refine hi.norm.congr (Filter.Eventually.of_forall fun q => ?_)
  simp [F, norm_prod]

end CatalanCore.Uniform.Decay.Machine.Lowner
