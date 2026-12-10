module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.ClockGerms
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology
namespace FiniteEnd
variable {W : ℂ → ℂ} {c : ℂ} {X : Type*} [TopologicalSpace X]
  {E : Ends W X} {e : Fin 3} {A : LevelArc c E e} (F : FiniteEnd A)

structure AnalyticLift where
  map : ℂ → ℂ
  domain : Set ℂ
  open_domain : IsOpen domain
  contains : ∀ σ ∈ Icc (0:ℝ) 1, (σ:ℂ) ∈ domain
  analytic : AnalyticOnNhd ℂ map domain
  real_eq : ∀ σ ∈ Icc (0:ℝ) 1, map (σ:ℂ)=F.lift σ

 theorem exists_analyticLift (hc : 0<c.im) (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hord : analyticOrderAt W c=3) (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) :
    Nonempty F.AnalyticLift := by
  obtain ⟨v,U,hU,hI,hv,he⟩ := F.exists_analytic_lift hc hhol hord hreg
  exact ⟨⟨v,U,hU,hI,hv,he⟩⟩

 theorem time_hasDerivAt (σ : ℝ) : HasDerivAt F.time (3*F.bound*σ^2) σ := by
  change HasDerivAt (fun y : ℝ => F.bound*y^3) (3*F.bound*σ^2) σ
  convert ((hasDerivAt_id σ).pow 3).const_mul F.bound using 1 <;> simp [id_eq] <;> ring

 theorem time_strictMono : StrictMonoOn F.time (Icc (0:ℝ) 1) := by
  intro σ hσ τ hτ hστ
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hστ hσ.1 (by norm_num : (3:ℕ)≠0)) F.positive

 theorem time_nonnegative {σ : ℝ} (hσ : 0≤σ) : 0≤F.time σ := mul_nonneg F.positive.le (pow_nonneg hσ 3)

namespace AnalyticLift
variable {F} (L : F.AnalyticLift)

 theorem tip : L.map 0=c := by simpa only [Complex.ofReal_zero,F.lift_zero] using L.real_eq 0 (by norm_num)
 theorem endpoint : L.map 1=F.point := by simpa only [Complex.ofReal_one,F.lift_one] using L.real_eq 1 (by norm_num)
 theorem interior_eq {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : L.map (σ:ℂ)=F.inner σ :=
    (L.real_eq σ (Ioo_subset_Icc_self hσ)).trans (F.lift_inner hσ)
 theorem upper {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : 0<(L.map (σ:ℂ)).im := by
  rw [L.interior_eq hσ]
  exact (A.map (F.time σ)).property.1
 theorem level {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    W (L.map (σ:ℂ))=(F.time σ:ℂ)*I := by
  rw [L.interior_eq hσ,inner,A.level _ (F.time_mem hσ)]

 theorem derivative (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    deriv L.map (σ:ℂ) =
      ((deriv W (A.map (F.time σ)).val)⁻¹*I)*(3*F.bound*σ^2:ℝ) := by
  have hInner : HasDerivAt F.inner
      (((deriv W (A.map (F.time σ)).val)⁻¹*I)*(3*F.bound*σ^2:ℝ)) σ := by
    change HasDerivAt (fun x : ℝ => (A.map (F.time x)).val) _ σ
    simpa only [Function.comp_def,Complex.real_smul,mul_comm] using
      (A.hasDerivAt hhol hreg (F.time_mem hσ)).scomp σ (F.time_hasDerivAt σ)
  have heq : (fun x : ℝ => L.map (x:ℂ)) =ᶠ[𝓝 σ] F.inner := by
    filter_upwards [isOpen_Ioo.mem_nhds hσ] with x hx
    exact L.interior_eq hx
  exact ((L.analytic _ (L.contains σ (Ioo_subset_Icc_self hσ))).differentiableAt.hasDerivAt.comp_ofReal).unique
    (hInner.congr_of_eventuallyEq heq)

 theorem derivative_ne_zero (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    deriv L.map (σ:ℂ) ≠ 0 := by
  rw [L.derivative hhol hreg hσ]
  have hclock : 0<3*F.bound*σ^2 := mul_pos (mul_pos (by norm_num) F.positive) (sq_pos_of_pos hσ.1)
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hreg _ (A.map (F.time σ)).property)) I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hclock.ne')

 theorem nonzero {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) (hc : c ≠ 0) (hend : F.point ≠ 0) :
    L.map (σ:ℂ) ≠ 0 := by
  by_cases hz : σ=0
  · subst σ; simpa only [Complex.ofReal_zero,L.tip] using hc
  by_cases ho : σ=1
  · subst σ; simpa only [Complex.ofReal_one,L.endpoint] using hend
  have hi : σ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hσ.1 (Ne.symm hz),lt_of_le_of_ne hσ.2 ho⟩
  intro he
  have hp := L.upper hi
  rw [he,Complex.zero_im] at hp
  exact lt_irrefl _ hp
end AnalyticLift
end FiniteEnd
#print axioms FiniteEnd.AnalyticLift.derivative
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc


