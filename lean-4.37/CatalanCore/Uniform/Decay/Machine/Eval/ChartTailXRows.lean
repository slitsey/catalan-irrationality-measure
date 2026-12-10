module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXFam
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartCov
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartByParts

@[expose] public section

/-!# DF05 fp-x rows (g3, 6 Dec): the finite part of a pulled-back chart integrand, differentiable in `x`

Curve-free. Everything here is stated for a `CircleFam` `F` (a holomorphic body on `|ζ| ≤ R`, `C¹` in the
parameter on the circle, and a point `τs x`). For `x ∈ F.C` and a function `h` on the tail with
`h t = ρ'(t) · lauG q (F.body x) (F.τs x) (ρ t)` (`ρ = tailRho e c`), the Hadamard finite part of
`ε ↦ ∫_{t₁}^{1-ε} h` exists with the EXPLICIT principal polynomial and constant
`fpConst F q e c x = lauConst - (lauLogCoeff / e) log c - ∫_0^1 cA`, and `x ↦ fpConst` is differentiable within
`F.C` with the derivative of `hasFDerivWithinAt_finitePartConst`. -/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral Finset Complex

/-- `finitePart_decomp` with the principal polynomial and the logarithm coefficient written out. -/
theorem finitePart_decomp' {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {q : ℕ} (a : ℕ → ℂ) {A : ℝ → ℂ}
    (hAc : ContinuousOn A (Set.Ioc 0 1)) (hAi : IntervalIntegrable A volume 0 1) {I : ℝ → ℂ}
    (hI : ∀ ε : ℝ, 0 < ε → ε < c → I ε = -∫ ρ in (((ε / c) ^ ((e : ℝ)⁻¹)))..1,
      ((∑ m ∈ range q, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + A ρ)) :
    HasFinitePartE e I
      (-((lauPoly q a).comp (Polynomial.C (((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) * Polynomial.X)))
      (lauLogCoeff q a / e)
      (lauConst q a - (lauLogCoeff q a / e) * (Real.log c : ℂ) - ∫ ρ in (0 : ℝ)..1, A ρ) := by
  set Φ : ℝ → ℂ := fun δ => ∫ ρ in δ..1, ((∑ m ∈ range q, a m * (((ρ : ℂ)) ^ (m + 1))⁻¹) + A ρ)
    with hΦdef
  have hΦ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Φ δ - (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) -
      (-lauLogCoeff q a) * (Real.log δ : ℂ) = -lauConst q a + ∫ ρ in δ..1, A ρ := by
    intro δ hδ hδ1
    simp only [hΦdef]
    rw [lau_identity a hAc hδ hδ1, lauPoly_eval]
    ring
  have hlim : Tendsto (fun δ : ℝ => Φ δ - (lauPoly q a).eval ((δ⁻¹ : ℝ) : ℂ) -
      (-lauLogCoeff q a) * (Real.log δ : ℂ)) (𝓝[>] 0)
      (𝓝 ((∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a)) := by
    have h1 := (lau_tendsto hAi).const_add (-lauConst q a)
    rw [show (-lauConst q a + ∫ ρ in (0 : ℝ)..1, A ρ) = (∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a by ring]
      at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
    exact (hΦ δ hδ.1 hδ.2.le).symm
  have hfp := hasFinitePartE_of_delta he hc (I := I) (Φ := Φ) (lauPoly q a) (lauPoly_coeff_zero q a)
    (-lauLogCoeff q a) _ (fun ε hε0 hεc => hI ε hε0 hεc) hlim
  have hv : lauConst q a - (lauLogCoeff q a / e) * (Real.log c : ℂ) - ∫ ρ in (0 : ℝ)..1, A ρ =
      -((∫ ρ in (0 : ℝ)..1, A ρ) - lauConst q a) + ((-lauLogCoeff q a) / e) * (Real.log c : ℂ) := by
    ring
  have hr : lauLogCoeff q a / e = -(-lauLogCoeff q a) / e := by ring
  rw [hv, hr]
  exact hfp

namespace CircleFam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : CircleFam E)

/-- The pulled-back integrand is continuous on `(0, 1]`. -/
theorem lauG_cont (q : ℕ) {x : E} (hx : x ∈ F.C) :
    ContinuousOn (lauG q (F.body x) (F.τs x)) (Set.Ioc 0 1) := by
  have hτ := F.hτ0 x hx
  have hR2 := F.hτR x hx
  have hR := F.hR
  have hcont : ContinuousOn (fun ρ : ℝ => F.body x ((ρ : ℂ) * F.τs x)) (Set.Icc 0 1) := by
    refine (F.hbodyC x hx).comp (by fun_prop : Continuous fun ρ : ℝ => (ρ : ℂ) * F.τs x).continuousOn
      (fun ρ hρ => ?_)
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1]
    have : ρ * ‖F.τs x‖ ≤ 1 * ‖F.τs x‖ := mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg _)
    linarith
  have hinv : ContinuousOn (fun ρ : ℝ => (((ρ : ℂ) * F.τs x) ^ q)⁻¹) (Set.Ioc 0 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) (fun ρ hρ => ?_)
    exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hρ.1.ne') hτ)
  exact (continuousOn_const.mul hinv).mul (hcont.mono Set.Ioc_subset_Icc_self)

theorem cA_cont (q : ℕ) {x : E} (hx : x ∈ F.C) : ContinuousOn (F.cA q x) (Set.Icc 0 1) := by
  have h := F.contOn_cA q
  have hmap : ContinuousOn (fun ρ : ℝ => ((x, ρ) : E × ℝ)) (Set.Icc 0 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact h.comp hmap (fun ρ hρ => ⟨hx, hρ⟩)

/-- The constant of the finite part. -/
noncomputable def fpConst (q e : ℕ) (c : ℝ) (x : E) : ℂ :=
  lauConst q (F.lcoef q x) - (lauLogCoeff q (F.lcoef q x) / e) * (Real.log c : ℂ) -
    ∫ ρ in (0 : ℝ)..1, F.cA q x ρ

/-- The principal polynomial of the finite part. -/
noncomputable def fpPoly (q e : ℕ) (c : ℝ) (x : E) : Polynomial ℂ :=
  -((lauPoly q (F.lcoef q x)).comp (Polynomial.C (((c ^ ((e : ℝ)⁻¹) : ℝ) : ℂ)) * Polynomial.X))

/-- THE finite part of a pulled-back tail integral, existence with explicit data. -/
theorem fp_pullback (q : ℕ) {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {x : E}
    (hx : x ∈ F.C) {h : ℝ → ℂ}
    (hh : ∀ t ∈ Set.Ico t₁ 1, h t =
      (tailRhoD e c t : ℂ) * lauG q (F.body x) (F.τs x) (tailRho e c t)) :
    HasFinitePartE e (fun ε : ℝ => ∫ t in t₁..(1 - ε), h t) (F.fpPoly q e c x)
      (lauLogCoeff q (F.lcoef q x) / e) (F.fpConst q e c x) := by
  have hAc : ContinuousOn (F.cA q x) (Set.Ioc 0 1) := (F.cA_cont q hx).mono Set.Ioc_subset_Icc_self
  have hAi : IntervalIntegrable (F.cA q x) volume 0 1 := (F.cA_cont q hx).intervalIntegrable_of_Icc zero_le_one
  refine finitePart_decomp' he hc (F.lcoef q x) hAc hAi ?_
  intro ε hε0 hεc
  have hcov := tail_cov he hc hct (F.lauG_cont q hx) hh hε0 hεc
  rw [hcov]
  congr 1
  have hδ0 : 0 < (ε / c) ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos (div_pos hε0 hc) _
  have hδ1 : (ε / c) ^ ((e : ℝ)⁻¹) ≤ 1 :=
    Real.rpow_le_one (div_pos hε0 hc).le ((div_le_one hc).2 hεc.le) (by positivity)
  refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
  rw [Set.uIcc_of_le hδ1] at hρ
  exact F.lauG_decomp q hx (lt_of_lt_of_le hδ0 hρ.1) hρ.2

theorem finitePart_pullback (q : ℕ) {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {x : E}
    (hx : x ∈ F.C) {h : ℝ → ℂ}
    (hh : ∀ t ∈ Set.Ico t₁ 1, h t =
      (tailRhoD e c t : ℂ) * lauG q (F.body x) (F.τs x) (tailRho e c t)) :
    finitePart (fun ε : ℝ => ∫ t in t₁..(1 - ε), h t) = F.fpConst q e c x :=
  finitePart_eqE he (F.fp_pullback q he hc hct hx hh)

/-- The derivative of the constant. -/
theorem fpConst_hasFDerivWithinAt (q e : ℕ) (c : ℝ) {x : E} (hx : x ∈ F.C) :
    HasFDerivWithinAt (fun y => F.fpConst q e c y)
      ((∑ m ∈ Ico 1 q, ((m : ℂ))⁻¹ • F.lcoef' q x m) -
        ((1 / (e : ℂ)) * (Real.log c : ℂ)) • (if 0 < q then F.lcoef' q x 0 else 0) -
        ∫ ρ in (0 : ℝ)..1, F.cA' q x ρ) F.C x :=
  hasFDerivWithinAt_finitePartConst F.hC F.hCv hx q e c (a := F.lcoef q) (a' := F.lcoef' q)
    (fun y hy m => F.hasFDerivWithinAt_lcoef q hy m) (A := F.cA q) (A' := F.cA' q)
    (fun ρ hρ y hy => F.hasFDerivWithinAt_cA q hy hρ) (fun y hy => F.cA_cont q hy) (F.contOn_cA' q)

theorem fpConst_differentiableWithinAt (q e : ℕ) (c : ℝ) {x : E} (hx : x ∈ F.C) :
    DifferentiableWithinAt ℝ (fun y => F.fpConst q e c y) F.C x :=
  (F.fpConst_hasFDerivWithinAt q e c hx).differentiableWithinAt

end CircleFam

end CatalanCore.Uniform.Decay.Machine.Eval
