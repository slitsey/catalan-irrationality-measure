module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXFam
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXRoot
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXSmooth
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartBranch
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTail

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 fp-x branch (g3, 6 Dec): the regular chart branch as a `CircleFam`

Curve data (no `Assemble`). For a family of blown-up polynomials `Q` over a compact convex parameter set `B`, with
a unique simple root `w x τ` in a compact `W` for every `|τ| ≤ R`, the body
`τ^extra · cx x · bn(x, τ, w) / bd(x, τ, w)` is a `CircleFam` over `B`: holomorphic in `τ` (`chart_taylor_root`,
`body_analytic`), and `C¹` jointly on `B × circle` by ONE application of `stable_root_section` with
parameters `p = (x, ζ)` on the circle. -/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

theorem branchFam {n : ℕ} (Q bn bd : CurvePoly n) {B : Set (Fin n → ℝ)} (hB : IsCompact B)
    (hBc : Convex ℝ B) {R : ℝ} (hR : 0 < R) {Wset : Set ℂ} (hW : IsCompact Wset) {Mw : ℝ}
    (hMw : ∀ v ∈ Wset, ‖v‖ ≤ Mw)
    (hT : ∀ x ∈ B, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∃! v, v ∈ Wset ∧ Q.eval x τ v = 0)
    (hsimple : ∀ x ∈ B, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ Wset, Q.eval x τ v = 0 →
      (Q.pder .y).eval x τ v ≠ 0)
    (hbd0 : ∀ x ∈ B, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ Wset, Q.eval x τ v = 0 →
      bd.eval x τ v ≠ 0)
    (extra : ℕ) (cx : (Fin n → ℝ) → ℂ) (hcx : ContDiff ℝ 1 cx)
    (τs : (Fin n → ℝ) → ℂ) (τs' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℂ)
    (hτ0 : ∀ x ∈ B, τs x ≠ 0) (hτR : ∀ x ∈ B, ‖τs x‖ ≤ R / 2)
    (hτF : ∀ x ∈ B, HasFDerivWithinAt τs (τs' x) B x) (hτJ : ContinuousOn τs B)
    (hτJ' : ContinuousOn τs' B) :
    ∃ (w : (Fin n → ℝ) → ℂ → ℂ) (F : CircleFam (Fin n → ℝ)), F.C = B ∧ F.R = R ∧ F.τs = τs ∧
      (∀ x ∈ B, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, w x τ ∈ Wset ∧ Q.eval x τ (w x τ) = 0) ∧
      (∀ x τ, F.body x τ = τ ^ extra * cx x * (bn.eval x τ (w x τ) / bd.eval x τ (w x τ))) := by
  classical
  let w : (Fin n → ℝ) → ℂ → ℂ := fun x τ =>
    if h : ∃ v, v ∈ Wset ∧ Q.eval x τ v = 0 then h.choose else 0
  have hw : ∀ x ∈ B, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, w x τ ∈ Wset ∧ Q.eval x τ (w x τ) = 0 := by
    intro x hx τ hτ
    have h : ∃ v, v ∈ Wset ∧ Q.eval x τ v = 0 := (hT x hx τ hτ).exists
    simp only [w, dif_pos h]
    exact h.choose_spec
  have hwu : ∀ x ∈ B, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ Wset, Q.eval x τ v = 0 → v = w x τ :=
    fun x hx τ hτ v hv h0 => (hT x hx τ hτ).unique ⟨hv, h0⟩ (hw x hx τ hτ)
  let M : Set ((Fin n → ℝ) × ℂ) := B ×ˢ Metric.sphere (0 : ℂ) R
  have hMc : IsCompact M := hB.prod (isCompact_sphere 0 R)
  have hMb : ∀ p ∈ M, p.1 ∈ B ∧ p.2 ∈ Metric.closedBall (0 : ℂ) R := fun p hp =>
    ⟨hp.1, Metric.sphere_subset_closedBall hp.2⟩
  -- continuity of the root on the circle family
  have hΦc : Continuous Q.evalHat := Q.contDiff_evalHat.continuous
  have hrc : ContinuousOn (fun p : (Fin n → ℝ) × ℂ => w p.1 p.2) M := by
    refine continuousOn_root (X := (Fin n → ℝ) × ℂ) (C := M) (Wset := Wset) hW (Φ := Q.evalHat)
      hΦc.continuousOn (v := fun p => w p.1 p.2) (fun p hp => (hw _ (hMb p hp).1 _ (hMb p hp).2).1)
      (fun p hp => (hw _ (hMb p hp).1 _ (hMb p hp).2).2) ?_
    intro p hp u hu h0
    exact hwu _ (hMb p hp).1 _ (hMb p hp).2 u hu h0
  have hPyc : Continuous ((Q.pder .y).evalHat) := (Q.pder .y).contDiff_evalHat.continuous
  obtain ⟨Wo, r', hWo, hMW, hr'M, hrW, hC1⟩ := stable_root_section
    (fun q => Q.evalHat q) (fun q => (Q.pder .y).evalHat q) Q.contDiff_evalHat hPyc
    (fun q => Q.hasDerivAt_eval_y q.1.1 q.1.2 q.2) hMc hrc
    (fun p hp => (hw _ (hMb p hp).1 _ (hMb p hp).2).2)
    (fun p hp => hsimple _ (hMb p hp).1 _ (hMb p hp).2 _ (hw _ (hMb p hp).1 _ (hMb p hp).2).1
      (hw _ (hMb p hp).1 _ (hMb p hp).2).2)
  have hr'c : ContinuousOn r' Wo := hC1.continuousOn
  have hdc : ContinuousOn (fun p : (Fin n → ℝ) × ℂ => bd.evalHat (p, r' p)) Wo :=
    bd.contDiff_evalHat.continuous.comp_continuousOn (continuousOn_id.prodMk hr'c)
  let Wo' : Set ((Fin n → ℝ) × ℂ) := Wo ∩ (fun p : (Fin n → ℝ) × ℂ => bd.evalHat (p, r' p)) ⁻¹' {0}ᶜ
  have hWo' : IsOpen Wo' := hdc.isOpen_inter_preimage hWo isOpen_ne
  have hr'M' : ∀ p ∈ M, r' p = w p.1 p.2 := hr'M
  have hMWo' : M ⊆ Wo' := by
    intro p hp
    refine ⟨hMW hp, ?_⟩
    show bd.evalHat (p, r' p) ≠ 0
    rw [hr'M' p hp]
    exact hbd0 _ (hMb p hp).1 _ (hMb p hp).2 _ (hw _ (hMb p hp).1 _ (hMb p hp).2).1
      (hw _ (hMb p hp).1 _ (hMb p hp).2).2
  let H : (Fin n → ℝ) × ℂ → ℂ := fun p => p.2 ^ extra * cx p.1 *
    (bn.evalHat (p, r' p) / bd.evalHat (p, r' p))
  have hnC : ContDiffOn ℝ 1 (fun p : (Fin n → ℝ) × ℂ => bn.evalHat (p, r' p)) Wo :=
    bn.contDiff_evalHat.comp_contDiffOn (contDiffOn_id.prodMk hC1)
  have hdC : ContDiffOn ℝ 1 (fun p : (Fin n → ℝ) × ℂ => bd.evalHat (p, r' p)) Wo :=
    bd.contDiff_evalHat.comp_contDiffOn (contDiffOn_id.prodMk hC1)
  have hH : ContDiffOn ℝ 1 H Wo' := by
    have hinv : ContDiffOn ℝ 1 (fun p : (Fin n → ℝ) × ℂ => (bd.evalHat (p, r' p))⁻¹) Wo' := fun p hp =>
      (contDiffAt_inv ℝ hp.2).comp_contDiffWithinAt p ((hdC.mono Set.inter_subset_left) p hp)
    have h1 : ContDiffOn ℝ 1 (fun p : (Fin n → ℝ) × ℂ => bn.evalHat (p, r' p) / bd.evalHat (p, r' p)) Wo' :=
      ((hnC.mono Set.inter_subset_left).mul hinv).congr (fun p _ => by simp [div_eq_mul_inv])
    have h2 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × ℂ => p.2 ^ extra * cx p.1) :=
      (contDiff_snd.pow extra).mul (hcx.comp contDiff_fst)
    exact h2.contDiffOn.mul h1
  have hbodyEq : ∀ p ∈ M, H p = p.2 ^ extra * cx p.1 *
      (bn.eval p.1 p.2 (w p.1 p.2) / bd.eval p.1 p.2 (w p.1 p.2)) := by
    intro p hp
    simp only [H, CurvePoly.evalHat, hr'M' p hp]
  -- per-x holomorphy
  have hper : ∀ x ∈ B, ContinuousOn (fun τ => τ ^ extra * cx x *
        (bn.eval x τ (w x τ) / bd.eval x τ (w x τ))) (Metric.closedBall 0 R) ∧
      DifferentiableOn ℂ (fun τ => τ ^ extra * cx x *
        (bn.eval x τ (w x τ) / bd.eval x τ (w x τ))) (Metric.ball 0 R) := by
    intro x hx
    obtain ⟨w', b, hw', huniq', hwc, hwd, hwt, -⟩ := chart_taylor_root Q x hR hW hMw (hT x hx)
      (hsimple x hx)
    have hww : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, w x τ = w' τ := fun τ hτ =>
      huniq' τ hτ _ (hw x hx τ hτ).1 (hw x hx τ hτ).2
    have hbd : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, bd.eval x τ (w' τ) ≠ 0 := fun τ hτ =>
      hbd0 x hx τ hτ _ (hw' τ hτ).1 (hw' τ hτ).2
    obtain ⟨hbc, hbdd, -, -⟩ := body_analytic x bn bd (Polynomial.C (cx x) * Polynomial.X ^ extra) hR hwc hwd
      hwt hbd
    have hfeq : ∀ τ ∈ Metric.closedBall (0 : ℂ) R, τ ^ extra * cx x *
        (bn.eval x τ (w x τ) / bd.eval x τ (w x τ)) =
        (Polynomial.C (cx x) * Polynomial.X ^ extra).eval τ *
          (bn.eval x τ (w' τ) / bd.eval x τ (w' τ)) := by
      intro τ hτ
      rw [hww τ hτ]; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    exact ⟨hbc.congr fun τ hτ => hfeq τ hτ,
      hbdd.congr fun τ hτ => hfeq τ (Metric.ball_subset_closedBall hτ)⟩
  refine ⟨w, ?_⟩
  refine ⟨CircleFam.mk B R (fun x τ => τ ^ extra * cx x * (bn.eval x τ (w x τ) / bd.eval x τ (w x τ)))
    (fun x ζ => (fderiv ℝ H (x, ζ)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℂ)) τs τs' hB hBc hR
    (fun x hx => (hper x hx).1) (fun x hx => (hper x hx).2) ?_ ?_ ?_ hτ0 hτR hτF hτJ hτJ',
    rfl, rfl, rfl, hw, fun x τ => rfl⟩
  · intro x hx ζ hζ
    have hp : (x, ζ) ∈ M := ⟨hx, by simpa using hζ⟩
    have hHd : HasFDerivAt H (fderiv ℝ H (x, ζ)) (x, ζ) :=
      ((hH.differentiableOn one_ne_zero (x, ζ) (hMWo' hp)).differentiableAt
        (hWo'.mem_nhds (hMWo' hp))).hasFDerivAt
    have hcomp := hHd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x ζ)
    refine hcomp.hasFDerivWithinAt.congr (fun y hy => ?_) ?_
    · have hpy : (y, ζ) ∈ M := ⟨hy, by simpa using hζ⟩
      simpa using (hbodyEq (y, ζ) hpy).symm
    · have := hbodyEq (x, ζ) hp
      simpa using this.symm
  · have hc : ContinuousOn H M := hH.continuousOn.mono hMWo'
    refine hc.congr (fun p hp => ?_)
    exact (hbodyEq p hp).symm
  · have hF : ContinuousOn (fun p : (Fin n → ℝ) × ℂ => fderiv ℝ H p) Wo' :=
      hH.continuousOn_fderiv_of_isOpen hWo' le_rfl
    have hg := hF.mono hMWo'
    exact ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℂ) ℂ).flip
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℂ)).continuous.comp_continuousOn hg

end CatalanCore.Uniform.Decay.Machine
