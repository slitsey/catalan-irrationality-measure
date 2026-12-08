module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Lift
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.TimeInverse
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Differential
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology
open CatalanCore.Uniform.Decay.Machine.Lowner.Arc
namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A) (b : Bool)

namespace AnalyticLift
variable {F} {b : Bool} (L : F.AnalyticLift b)
 theorem derivative (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    deriv L.map (σ:ℂ) =
      ((deriv W (A.map (F.time b σ)).val)⁻¹*I)*(clockDensity b F.bound σ:ℝ) := by
  have hInner : HasDerivAt (F.inner b)
      (((deriv W (A.map (F.time b σ)).val)⁻¹*I)*(clockDensity b F.bound σ:ℝ)) σ := by
    change HasDerivAt (fun x : ℝ => (A.map (F.time b x)).val) _ σ
    simpa only [Function.comp_def,Complex.real_smul,mul_comm] using
      (A.hasDerivAt hhol hreg (F.time_mem b hσ)).scomp σ (clock_hasDerivAt b F.bound σ)
  have heq : (fun x : ℝ => L.map (x:ℂ)) =ᶠ[𝓝 σ] F.inner b := by
    filter_upwards [isOpen_Ioo.mem_nhds hσ] with x hx
    exact L.interior_eq hx
  exact ((L.analytic _ (L.contains σ (Ioo_subset_Icc_self hσ))).differentiableAt.hasDerivAt.comp_ofReal).unique
    (hInner.congr_of_eventuallyEq heq)

 theorem derivative_ne_zero (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    deriv L.map (σ:ℂ) ≠ 0 := by
  rw [L.derivative hhol hreg hσ]
  have hclock : 0<clockDensity b F.bound σ := clockDensity_positive b F.positive hσ
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hreg _ (A.map (F.time b σ)).property)) I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hclock.ne')

end AnalyticLift

 theorem lift_upper_Ico {σ : ℝ} (hσ : σ ∈ Ico (0:ℝ) 1) : 0<(F.lift b σ).im := by
  by_cases hz : σ=0
  · subst σ; rw [F.lift_zero b]; norm_num
  · rw [F.lift_inner b ⟨lt_of_le_of_ne hσ.1 (Ne.symm hz),hσ.2⟩]
    exact (A.map (F.time b σ)).property.1

 theorem lift_level_Ico (hW0 : W I=0) {σ : ℝ} (hσ : σ ∈ Ico (0:ℝ) 1) :
    W (F.lift b σ)=(F.time b σ:ℂ)*I := by
  by_cases hz : σ=0
  · subst σ; simp [F.lift_zero b,hW0,time,clock_zero]
  · rw [F.lift_inner b ⟨lt_of_le_of_ne hσ.1 (Ne.symm hz),hσ.2⟩,inner,
      A.level _ (F.time_mem b ⟨lt_of_le_of_ne hσ.1 (Ne.symm hz),hσ.2⟩)]

 theorem project_simple_Ico {ξ η : ℝ} (hη : 0<η) (hW0 : W I=0)
    (hodd : ∀ w ∈ CoverAux.upper, W (CoverAux.deck w) = -W w) :
    InjOn (fun σ => CoverAux.projection ξ η (F.lift b σ)) (Ico (0:ℝ) 1) := by
  intro σ hσ τ hτ heq
  have hσc : σ ∈ Icc (0:ℝ) 1 := ⟨hσ.1,hσ.2.le⟩
  have hτc : τ ∈ Icc (0:ℝ) 1 := ⟨hτ.1,hτ.2.le⟩
  have hpf : project ξ η ⟨F.lift b σ,F.lift_upper_Ico b hσ⟩ = project ξ η ⟨F.lift b τ,F.lift_upper_Ico b hτ⟩ := by
    simpa only [project,CoverAux.projection,Complex.ofReal_div,Complex.ofReal_ofNat] using heq
  have htime : F.time b σ=F.time b τ := by
    rcases (project_eq_iff hη.ne' _ _).mp hpf with hs|hs
    · have hh := congrArg W (congrArg UpperHalfPlane.coe hs)
      rw [F.lift_level_Ico b hW0 hσ,F.lift_level_Ico b hW0 hτ] at hh
      simpa using congrArg Complex.im hh
    · have hh : W (F.lift b σ) = -W (F.lift b τ) := by
        calc
          _ = W (deck (⟨F.lift b τ,F.lift_upper_Ico b hτ⟩ : UpperHalfPlane)) := congrArg W (congrArg UpperHalfPlane.coe hs)
          _ = _ := by simpa only [coe_deck,CoverAux.deck] using hodd (F.lift b τ) (F.lift_upper_Ico b hτ)
      rw [F.lift_level_Ico b hW0 hσ,F.lift_level_Ico b hW0 hτ] at hh
      have hi := congrArg Complex.im hh
      simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add] at hi
      have hs0 : 0≤F.time b σ := (clock_mem_Icc b F.positive hσc).1
      have ht0 : 0≤F.time b τ := (clock_mem_Icc b F.positive hτc).1
      linarith
  exact (clock_strictMono b F.positive).injOn hσc hτc htime

 theorem project_simple {ξ η : ℝ} (hη : 0<η) (hW0 : W I=0)
    (hodd : ∀ w ∈ CoverAux.upper, W (CoverAux.deck w) = -W w)  :
    InjOn (fun σ => CoverAux.projection ξ η (F.lift b σ)) (Icc (0:ℝ) 1) := by
  have hreal : (CoverAux.projection ξ η (F.lift b 1)).im=0 := by
    rw [F.lift_one b,CoverAux.projection_im,Complex.ofReal_im]
    simp
  intro σ hσ τ hτ heq
  by_cases hs1 : σ=1
  · subst σ
    by_cases ht1 : τ=1
    · exact ht1.symm
    · have hup := CoverAux.projection_mem_upper ξ hη (F.lift_upper_Ico b ⟨hτ.1,lt_of_le_of_ne hτ.2 ht1⟩)
      change 0<(CoverAux.projection ξ η (F.lift b τ)).im at hup
      have hh := congrArg Complex.im heq
      dsimp only at hh
      rw [hreal] at hh
      linarith
  by_cases ht1 : τ=1
  · subst τ
    have hup := CoverAux.projection_mem_upper ξ hη (F.lift_upper_Ico b ⟨hσ.1,lt_of_le_of_ne hσ.2 hs1⟩)
    change 0<(CoverAux.projection ξ η (F.lift b σ)).im at hup
    have hh := congrArg Complex.im heq
    dsimp only at hh
    rw [hreal] at hh
    linarith
  exact F.project_simple_Ico b hη hW0 hodd ⟨hσ.1,lt_of_le_of_ne hσ.2 hs1⟩
    ⟨hτ.1,lt_of_le_of_ne hτ.2 ht1⟩ heq

 theorem AnalyticLift.project_deriv_ne_zero {ξ η : ℝ} (L : F.AnalyticLift b) (hη : 0<η)
    (hW0 : W I=0) (hhol : ∀ z, 0<z.im → AnalyticAt ℂ W z)
    (hreg : ∀ z ∈ PositiveLocus W, deriv W z ≠ 0) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) :
    deriv (fun z => CoverAux.projection ξ η (L.map z)) (σ:ℂ) ≠ 0 := by
  have hi : L.map (σ:ℂ) ≠ I := by
    intro he
    have hh := L.level hσ
    rw [he,hW0] at hh
    have him := congrArg Complex.im hh
    have hp : 0<F.time b σ := by have h := F.time_mem b hσ; rw [F.duration] at h; exact h.1
    simp only [Complex.zero_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add] at him
    linarith
  have hp := (CoverAux.hasDerivAt_projection ξ η (L.upper hσ)).comp (σ:ℂ)
    (L.analytic _ (L.contains σ (Ioo_subset_Icc_self hσ))).differentiableAt.hasDerivAt
  rw [show (fun z => CoverAux.projection ξ η (L.map z)) = CoverAux.projection ξ η ∘ L.map from rfl,hp.deriv]
  exact mul_ne_zero (CoverAux.zPrime_ne_zero hη (L.upper hσ) hi) (L.derivative_ne_zero hhol hreg hσ)
end FiniteEnd
#print axioms FiniteEnd.project_simple
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc




