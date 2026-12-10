module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXLau

@[expose] public section

/-!# DF05 fp-x: a parameter family of Laurent integrands on a fixed circle

`CircleFam` is the abstract input: a family `body x` holomorphic on the disc `|ζ| ≤ R` whose values on the circle
`|ζ| = R` are differentiable in the parameter `x` within a compact convex set `C` with jointly continuous
derivative, and a differentiable point `τs x` with `|τs x| ≤ R/2`. Everything the finite part needs (the
Cauchy coefficients, the Laurent coefficients `a_m`, the regular part `A`) is a circle integral over the FIXED
circle, so it is differentiable within `C`, with the derivative computed under the integral sign.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset Complex

theorem hasFDerivWithinAt_comp_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℂ → ℂ} {h' : ℂ}
    {g : E → ℂ} {g' : E →L[ℝ] ℂ} {s : Set E} {x : E} (hh : HasDerivAt h h' (g x))
    (hg : HasFDerivWithinAt g g' s x) : HasFDerivWithinAt (fun y => h (g y)) (h' • g') s x := by
  have := (hh.hasFDerivAt.restrictScalars ℝ).comp_hasFDerivWithinAt x hg
  refine HasFDerivWithinAt.congr_fderiv this ?_
  ext v
  simp <;> ring

structure CircleFam (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  C : Set E
  R : ℝ
  body : E → ℂ → ℂ
  body' : E → ℂ → E →L[ℝ] ℂ
  τs : E → ℂ
  τs' : E → E →L[ℝ] ℂ
  hC : IsCompact C
  hCv : Convex ℝ C
  hR : 0 < R
  hbodyC : ∀ x ∈ C, ContinuousOn (body x) (Metric.closedBall 0 R)
  hbodyD : ∀ x ∈ C, DifferentiableOn ℂ (body x) (Metric.ball 0 R)
  hbodyF : ∀ x ∈ C, ∀ ζ : ℂ, ‖ζ‖ = R → HasFDerivWithinAt (fun y => body y ζ) (body' x ζ) C x
  hbodyJ : ContinuousOn (fun p : E × ℂ => body p.1 p.2) (C ×ˢ Metric.sphere 0 R)
  hbodyJ' : ContinuousOn (fun p : E × ℂ => body' p.1 p.2) (C ×ˢ Metric.sphere 0 R)
  hτ0 : ∀ x ∈ C, τs x ≠ 0
  hτR : ∀ x ∈ C, ‖τs x‖ ≤ R / 2
  hτF : ∀ x ∈ C, HasFDerivWithinAt τs (τs' x) C x
  hτJ : ContinuousOn τs C
  hτJ' : ContinuousOn τs' C

namespace CircleFam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : CircleFam E)

/-- Short names for the circle point. -/
noncomputable abbrev z (F : CircleFam E) (θ : ℝ) : ℂ := circleMap 0 F.R θ

theorem norm_z (θ : ℝ) : ‖F.z θ‖ = F.R := norm_circleMap_R F.hR θ

theorem z_ne (θ : ℝ) : F.z θ ≠ 0 := circleMap_ne_zero F.hR θ

theorem z_mem_sphere (θ : ℝ) : F.z θ ∈ Metric.sphere (0 : ℂ) F.R := by
  rw [mem_sphere_zero_iff_norm]; exact F.norm_z θ

theorem contZ : Continuous F.z := continuous_circleMap 0 F.R

/-- Composition of a circle-continuous function with the circle parametrisation. -/
theorem cont_circle {β : Type*} [TopologicalSpace β] {g : E × ℂ → β}
    (hg : ContinuousOn g (F.C ×ˢ Metric.sphere 0 F.R)) :
    ContinuousOn (fun p : E × ℝ => g (p.1, F.z p.2)) (F.C ×ˢ Set.Icc 0 (2 * Real.pi)) :=
  hg.comp (continuous_fst.prodMk (F.contZ.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, F.z_mem_sphere p.2⟩)

/-- The `j`-th Cauchy coefficient of `body x`. -/
noncomputable def coeff (x : E) (j : ℕ) : ℂ := circleCoeff F.R (F.body x) j

noncomputable def coeff' (x : E) (j : ℕ) : E →L[ℝ] ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ • ∫ θ in Set.Icc 0 (2 * Real.pi), (F.z θ ^ j)⁻¹ • F.body' x (F.z θ)

theorem hasFDerivWithinAt_coeff {x : E} (hx : x ∈ F.C) (j : ℕ) :
    HasFDerivWithinAt (fun y => F.coeff y j) (F.coeff' x j) F.C x := by
  have hcont : ∀ y ∈ F.C, ContinuousOn (fun θ => F.body y (F.z θ) * (F.z θ ^ j)⁻¹)
      (Set.Icc 0 (2 * Real.pi)) := fun y hy =>
    (circle_continuousOn F.hR (F.hbodyC y hy)).mul
      ((F.contZ.pow j).continuousOn.inv₀ (fun θ _ => pow_ne_zero _ (F.z_ne θ)))
  have hcont' : ContinuousOn (fun p : E × ℝ => (F.z p.2 ^ j)⁻¹ • F.body' p.1 (F.z p.2))
      (F.C ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    ((F.contZ.comp continuous_snd).pow j).continuousOn.inv₀ (fun p _ => pow_ne_zero _ (F.z_ne _))
      |>.smul (F.cont_circle F.hbodyJ')
  have h := hasFDerivWithinAt_integral (volume : Measure ℝ) isCompact_Icc F.hC F.hCv
    (f := fun y θ => F.body y (F.z θ) * (F.z θ ^ j)⁻¹)
    (f' := fun y θ => (F.z θ ^ j)⁻¹ • F.body' y (F.z θ))
    (fun θ _ y hy => (F.hbodyF y hy (F.z θ) (F.norm_z θ)).mul_const _) hcont hcont' hx
  exact h.const_smul (2 * (Real.pi : ℂ))⁻¹

/-! ### The regular part `A` as a circle integral -/

/-- The circle integrand of the regular part. -/
noncomputable def aInt (q : ℕ) (x : E) (ρ θ : ℝ) : ℂ :=
  F.τs x * (F.z θ * (F.z θ ^ q)⁻¹ * F.body x (F.z θ) * (F.z θ - (ρ : ℂ) * F.τs x)⁻¹)

noncomputable def aInt' (q : ℕ) (x : E) (ρ θ : ℝ) : E →L[ℝ] ℂ :=
  (F.τs x * (F.z θ * (F.z θ ^ q)⁻¹) * F.body x (F.z θ) * ((ρ : ℂ) * ((F.z θ - (ρ : ℂ) * F.τs x) ^ 2)⁻¹)) •
      F.τs' x +
    (F.τs x * (F.z θ - (ρ : ℂ) * F.τs x)⁻¹ * (F.z θ * (F.z θ ^ q)⁻¹)) • F.body' x (F.z θ) +
    (F.z θ * (F.z θ ^ q)⁻¹ * F.body x (F.z θ) * (F.z θ - (ρ : ℂ) * F.τs x)⁻¹) • F.τs' x

noncomputable def cA (q : ℕ) (x : E) (ρ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Set.Icc 0 (2 * Real.pi), F.aInt q x ρ θ

noncomputable def cA' (q : ℕ) (x : E) (ρ : ℝ) : E →L[ℝ] ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ • ∫ θ in Set.Icc 0 (2 * Real.pi), F.aInt' q x ρ θ

theorem sub_ne {x : E} (hx : x ∈ F.C) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    F.z θ - (ρ : ℂ) * F.τs x ≠ 0 := by
  refine circleMap_sub_ne_zero (R := F.R) ?_ θ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1]
  have h1 : ρ * ‖F.τs x‖ ≤ 1 * ‖F.τs x‖ := mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg _)
  have h2 := F.hτR x hx
  have h3 := F.hR
  linarith

theorem hasFDerivWithinAt_aInt (q : ℕ) {x : E} (hx : x ∈ F.C) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (θ : ℝ) : HasFDerivWithinAt (fun y => F.aInt q y ρ θ) (F.aInt' q x ρ θ) F.C x := by
  have hu := F.sub_ne hx hρ θ
  have hT := F.hτF x hx
  have hB := F.hbodyF x hx (F.z θ) (F.norm_z θ)
  have hU : HasFDerivWithinAt (fun y => (F.z θ - (ρ : ℂ) * F.τs y)⁻¹)
      (((ρ : ℂ) * ((F.z θ - (ρ : ℂ) * F.τs x) ^ 2)⁻¹) • F.τs' x) F.C x := by
    have h1 : HasDerivAt (fun τ : ℂ => F.z θ - (ρ : ℂ) * τ) (-(ρ : ℂ)) (F.τs x) := by
      simpa using ((hasDerivAt_id (F.τs x)).const_mul (ρ : ℂ)).const_sub (F.z θ)
    have h2 := h1.inv hu
    have h3 : HasDerivAt (fun τ : ℂ => (F.z θ - (ρ : ℂ) * τ)⁻¹)
        ((ρ : ℂ) * ((F.z θ - (ρ : ℂ) * F.τs x) ^ 2)⁻¹) (F.τs x) := by
      exact h2.congr_deriv (by rw [neg_neg, div_eq_mul_inv])
    exact hasFDerivWithinAt_comp_C (h := fun τ : ℂ => (F.z θ - (ρ : ℂ) * τ)⁻¹) (g := F.τs) h3 hT
  have hkB := hB.const_mul (F.z θ * (F.z θ ^ q)⁻¹)
  have hprod := (hT.mul ((hkB.mul hU)))
  refine hprod.congr_fderiv ?_
  ext v
  simp only [aInt', add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-! ### Continuity of the circle integrands -/

theorem contOn_aInt (q : ℕ) :
    ContinuousOn (fun p : (E × ℝ) × ℝ => F.aInt q p.1.1 p.1.2 p.2)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  have hz : Continuous (fun p : (E × ℝ) × ℝ => F.z p.2) := F.contZ.comp continuous_snd
  have hτ : ContinuousOn (fun p : (E × ℝ) × ℝ => F.τs p.1.1)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    F.hτJ.comp (continuous_fst.comp continuous_fst).continuousOn (fun p hp => hp.1.1)
  have hρ : Continuous (fun p : (E × ℝ) × ℝ => ((p.1.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)
  have hB : ContinuousOn (fun p : (E × ℝ) × ℝ => F.body p.1.1 (F.z p.2))
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    F.hbodyJ.comp ((continuous_fst.comp continuous_fst).prodMk hz).continuousOn
      (fun p hp => ⟨hp.1.1, F.z_mem_sphere _⟩)
  have hu : ContinuousOn (fun p : (E × ℝ) × ℝ => (F.z p.2 - (p.1.2 : ℂ) * F.τs p.1.1)⁻¹)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (hz.continuousOn.sub (hρ.continuousOn.mul hτ)).inv₀ (fun p hp => F.sub_ne hp.1.1 hp.1.2 p.2)
  have hk : Continuous (fun p : (E × ℝ) × ℝ => F.z p.2 * (F.z p.2 ^ q)⁻¹) :=
    hz.mul ((hz.pow q).inv₀ (fun p => pow_ne_zero _ (F.z_ne _)))
  exact hτ.mul ((hk.continuousOn.mul hB).mul hu)

theorem contOn_aInt' (q : ℕ) :
    ContinuousOn (fun p : (E × ℝ) × ℝ => F.aInt' q p.1.1 p.1.2 p.2)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  have hz : Continuous (fun p : (E × ℝ) × ℝ => F.z p.2) := F.contZ.comp continuous_snd
  have hτ : ContinuousOn (fun p : (E × ℝ) × ℝ => F.τs p.1.1)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    F.hτJ.comp (continuous_fst.comp continuous_fst).continuousOn (fun p hp => hp.1.1)
  have hτ' : ContinuousOn (fun p : (E × ℝ) × ℝ => F.τs' p.1.1)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    F.hτJ'.comp (continuous_fst.comp continuous_fst).continuousOn (fun p hp => hp.1.1)
  have hρ : Continuous (fun p : (E × ℝ) × ℝ => ((p.1.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)
  have hB : ContinuousOn (fun p : (E × ℝ) × ℝ => F.body p.1.1 (F.z p.2))
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    F.hbodyJ.comp ((continuous_fst.comp continuous_fst).prodMk hz).continuousOn
      (fun p hp => ⟨hp.1.1, F.z_mem_sphere _⟩)
  have hB' : ContinuousOn (fun p : (E × ℝ) × ℝ => F.body' p.1.1 (F.z p.2))
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    F.hbodyJ'.comp ((continuous_fst.comp continuous_fst).prodMk hz).continuousOn
      (fun p hp => ⟨hp.1.1, F.z_mem_sphere _⟩)
  have hd : ContinuousOn (fun p : (E × ℝ) × ℝ => F.z p.2 - (p.1.2 : ℂ) * F.τs p.1.1)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    hz.continuousOn.sub (hρ.continuousOn.mul hτ)
  have hd0 : ∀ p ∈ (F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi),
      F.z p.2 - (p.1.2 : ℂ) * F.τs p.1.1 ≠ 0 := fun p hp => F.sub_ne hp.1.1 hp.1.2 p.2
  have hu : ContinuousOn (fun p : (E × ℝ) × ℝ => (F.z p.2 - (p.1.2 : ℂ) * F.τs p.1.1)⁻¹)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) := hd.inv₀ hd0
  have hu2 : ContinuousOn (fun p : (E × ℝ) × ℝ => ((F.z p.2 - (p.1.2 : ℂ) * F.τs p.1.1) ^ 2)⁻¹)
      ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (hd.pow 2).inv₀ (fun p hp => pow_ne_zero _ (hd0 p hp))
  have hk : Continuous (fun p : (E × ℝ) × ℝ => F.z p.2 * (F.z p.2 ^ q)⁻¹) :=
    hz.mul ((hz.pow q).inv₀ (fun p => pow_ne_zero _ (F.z_ne _)))
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
  · exact ((hτ.mul hk.continuousOn |>.mul hB).mul (hρ.continuousOn.mul hu2)).smul hτ'
  · exact ((hτ.mul hu).mul hk.continuousOn).smul hB'
  · exact (((hk.continuousOn.mul hB).mul hu)).smul hτ'

theorem contOn_cA (q : ℕ) :
    ContinuousOn (fun p : E × ℝ => F.cA q p.1 p.2) (F.C ×ˢ Set.Icc (0 : ℝ) 1) := by
  have h := continuousOn_integral (volume : Measure ℝ) (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (F.hC.prod isCompact_Icc) (g := fun (p : E × ℝ) (θ : ℝ) => F.aInt q p.1 p.2 θ) (F.contOn_aInt q)
  exact continuousOn_const.mul h

theorem contOn_cA' (q : ℕ) :
    ContinuousOn (fun p : E × ℝ => F.cA' q p.1 p.2) (F.C ×ˢ Set.Icc (0 : ℝ) 1) := by
  have h := continuousOn_integral (volume : Measure ℝ) (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (F.hC.prod isCompact_Icc) (g := fun (p : E × ℝ) (θ : ℝ) => F.aInt' q p.1 p.2 θ) (F.contOn_aInt' q)
  exact (continuousOn_const (c := (2 * (Real.pi : ℂ))⁻¹)).smul h

theorem hasFDerivWithinAt_cA (q : ℕ) {x : E} (hx : x ∈ F.C) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    HasFDerivWithinAt (fun y => F.cA q y ρ) (F.cA' q x ρ) F.C x := by
  have hcont : ∀ y ∈ F.C, ContinuousOn (fun θ => F.aInt q y ρ θ) (Set.Icc 0 (2 * Real.pi)) := by
    intro y hy
    have hmap : ContinuousOn (fun θ : ℝ => (((y, ρ) : E × ℝ), θ)) (Set.Icc 0 (2 * Real.pi)) :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact ContinuousOn.comp (g := fun p : (E × ℝ) × ℝ => F.aInt q p.1.1 p.1.2 p.2) (F.contOn_aInt q) hmap
      (fun θ hθ => ⟨⟨hy, hρ⟩, hθ⟩)
  have hcont' : ContinuousOn (fun p : E × ℝ => F.aInt' q p.1 ρ p.2) (F.C ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hmap : ContinuousOn (fun p : E × ℝ => ((p.1, ρ), p.2)) (F.C ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
    have hmaps : Set.MapsTo (fun p : E × ℝ => ((p.1, ρ), p.2)) (F.C ×ˢ Set.Icc 0 (2 * Real.pi))
        ((F.C ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      fun p hp => Set.mk_mem_prod (Set.mk_mem_prod hp.1 hρ) hp.2
    have h2 := (F.contOn_aInt' q).comp hmap hmaps
    exact h2
  have h := hasFDerivWithinAt_integral (volume : Measure ℝ) isCompact_Icc F.hC F.hCv
    (f := fun y θ => F.aInt q y ρ θ) (f' := fun y θ => F.aInt' q y ρ θ)
    (fun θ _ y hy => F.hasFDerivWithinAt_aInt q hy hρ θ) hcont hcont' hx
  exact h.const_smul (2 * (Real.pi : ℂ))⁻¹

/-! ### The Laurent coefficients -/

noncomputable def lcoef (q : ℕ) (x : E) (m : ℕ) : ℂ := lauCoefA q (F.coeff x) (F.τs x) m

noncomputable def lcoef' (q : ℕ) (x : E) (m : ℕ) : E →L[ℝ] ℂ :=
  ((F.τs x ^ m)⁻¹) • F.coeff' x (q - 1 - m) +
    (F.coeff x (q - 1 - m) * (-((m : ℂ) * F.τs x ^ (m - 1)) / (F.τs x ^ m) ^ 2)) • F.τs' x

theorem hasFDerivWithinAt_lcoef (q : ℕ) {x : E} (hx : x ∈ F.C) (m : ℕ) :
    HasFDerivWithinAt (fun y => F.lcoef q y m) (F.lcoef' q x m) F.C x := by
  have hc := F.hasFDerivWithinAt_coeff hx (q - 1 - m)
  have h2 : HasDerivAt (fun τ : ℂ => (τ ^ m)⁻¹) (-((m : ℂ) * F.τs x ^ (m - 1)) / (F.τs x ^ m) ^ 2) (F.τs x) :=
    (hasDerivAt_pow m (F.τs x)).inv (pow_ne_zero m (F.hτ0 x hx))
  have hd := hasFDerivWithinAt_comp_C (h := fun τ : ℂ => (τ ^ m)⁻¹) (g := F.τs) h2 (F.hτF x hx)
  have hp := hc.mul hd
  refine hp.congr_fderiv ?_
  ext v
  simp only [lcoef', add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-- The Laurent decomposition of the integrand: `lauG = ∑ a_m ρ^{-(m+1)} + A`. -/
theorem lauG_decomp (q : ℕ) {x : E} (hx : x ∈ F.C) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    lauG q (F.body x) (F.τs x) ρ =
      (∑ m ∈ range q, F.lcoef q x m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + F.cA q x ρ := by
  rw [lau_split le_rfl (F.coeff x) (F.body x) (F.hτ0 x hx) hρ]
  congr 1
  unfold lauA
  rw [Finset.Ico_self, Finset.sum_empty, zero_add]
  exact lauR_circle (F.hbodyC x hx) (F.hbodyD x hx) (F.hτ0 x hx) (F.hτR x hx) hρ hρ1 q

end CircleFam

end CatalanCore.Uniform.Decay.Machine.Eval
