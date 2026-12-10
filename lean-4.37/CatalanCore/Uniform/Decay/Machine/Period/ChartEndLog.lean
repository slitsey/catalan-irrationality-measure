module

public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndLogGen
public import CatalanCore.Uniform.Decay.Machine.Eval.TailLogUniform

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative, E2: `dF / F` at a chord end

The finite part of `∫_{t₁}^{1-ε} F'/F dz` is differentiable in the parameters. For `x` near `x₀`, the ratio
`F_x / F_{x₀}` stays in the right half plane on the whole tail (uniformly: a uniform rate at the end `ρ → 0`
from the computed check, joint continuity away from it), so the two integrals differ by the logarithmic variation
of the ratio, which has the limit `Log (a x / a x₀)` at the end (`a x` the leading coefficient of `ρ^p F`) and
`Log (F_x(t₁) / F_{x₀}(t₁))` at the start. -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

theorem ratio_close {z w : ℂ} {m : ℝ} (hm : 0 < m) (hw : m ≤ ‖w‖) (h : ‖z - w‖ ≤ m / 2) :
    ‖z / w - 1‖ ≤ 1 / 2 := by
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw; linarith
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have : z / w - 1 = (z - w) / w := by field_simp
  rw [this, norm_div, div_le_iff₀ hwn]
  nlinarith

set_option maxHeartbeats 6400000 in
/-- The chord end, differential `dF / F`, from the uniform germ data `(p, m, K, a)` of the computed check. -/
theorem chord_end_log_core {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (h00 : (0 : ℝ) ≤ tail.t₀) (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S ((s x).y t))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y tail.t₁) (ParamDiff.pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (ParamDiff.pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (ParamDiff.pbox b) x)
    (p : ℕ) (m K : ℝ) (hm : 0 < m) (hK : 0 ≤ K)
    (hgerm : ∀ x, b.Mem x → ∃ a : ℂ, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      m ≤ ‖(ρ : ℂ) ^ p * (s x).phase (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ)‖ ∧
        ‖(ρ : ℂ) ^ p * (s x).phase (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ) - a‖ ≤ K * ρ)
    (hfin : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        f.density x ClosedFormDifferential.logarithmicPhaseDerivative (l.at x) (s x) t) P r L)
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x' ClosedFormDifferential.logarithmicPhaseDerivative (l.at x') (s x') t)
      (ParamDiff.pbox b) x₀ := by
  classical
  obtain ⟨hZ, hY, hshape, -⟩ := EndChart.tauStar?_sound hS (CertifiedParameters.toBalls_contains hS hx₀) htd.2
  have hint : ∀ x, (l.at x).interior = Set.Ioo 0 1 := fun x =>
    Leg.interior_of_ne_ray (by simpa [LegSpec.at] using hshape)
  have hsc : ∀ x, b.Mem x → ContinuousOn (s x).y (Set.Ioo (tail.t₀ : ℝ) 1) := fun x hx =>
    ((hadm x hx).1).mono (by rw [hint]; exact Set.Ioo_subset_Ioo_left h00)
  have hs : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1,
      f.poly.eval x ((l.at x).point t) ((s x).y t) = 0 ∧
        (f.poly.pder .y).eval x ((l.at x).point t) ((s x).y t) ≠ 0 := fun x hx t ht =>
    ⟨((hadm x hx).2.1 t (by rw [hint]; exact ⟨lt_of_le_of_lt h00 ht.1, ht.2⟩)).1,
      ((hadm x hx).2.1 t (by rw [hint]; exact ⟨lt_of_le_of_lt h00 ht.1, ht.2⟩)).2.1⟩
  obtain ⟨B, F, q, hBmem, hBsub, hx₀B, hFC, he0, hvel, hpt, hid⟩ :=
    chart_family hS f st b htd hvalid ht01 ht1 htube s hsc hs hdisc hx₀ (hyt x₀ hx₀)
  set c : ℝ := 1 - (tail.t₁ : ℝ) with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hct : c = 1 - (tail.t₁ : ℝ) := rfl
  have h0t : ∀ t : ℝ, (tail.t₁ : ℝ) ≤ t → 0 < t := fun t ht => lt_of_lt_of_le (lt_of_le_of_lt h00 ht01) ht
  have hBc : IsCompact B := hFC ▸ F.hC
  let G : CircleFam (Fin n → ℝ) := F.mulPoly (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) ch.e 1
    (fun x _ => hasFDerivWithinAt_const (0 : ℂ) x F.C) (fun x _ => hasFDerivWithinAt_const (1 : ℂ) x F.C)
    continuousOn_const continuousOn_const
  have hGC : G.C = B := hFC
  have hGτ : G.τs = F.τs := rfl
  have hGbody : ∀ x, G.body x = fun ζ => F.body x ζ * ((0 : ℂ) + 1 * ζ ^ ch.e) ^ 1 := fun x => rfl
  -- the germ data
  choose! a ha using hgerm
  -- per-parameter facts on the tail
  have hvalD : ∀ x ∈ B, ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1, HasDerivAt (s x).value
      (f.secondDerivative.value x ((l.at x).point t) ((s x).y t) * (l.at x).velocity) t := fun x hx t ht =>
    (hadm x (hBsub hx)).2.2.1 t (by rw [hint]; exact ⟨h0t t ht.1.le, ht.2⟩)
  have hvalC : ∀ x ∈ B, ContinuousOn (s x).value (Set.Ico (tail.t₁ : ℝ) 1) := by
    intro x hx t ht
    have : HasDerivAt (s x).value (f.secondDerivative.value x ((l.at x).point t) ((s x).y t) *
        (l.at x).velocity) t := (hadm x (hBsub hx)).2.2.1 t (by rw [hint]; exact ⟨h0t t ht.1, ht.2⟩)
    exact this.continuousAt.continuousWithinAt
  have hphD : ∀ x ∈ B, ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1,
      HasDerivAt (s x).phase ((s x).value t * (l.at x).velocity) t := fun x hx t ht =>
    (hadm x (hBsub hx)).2.2.2 t (by rw [hint]; exact ⟨h0t t ht.1.le, ht.2⟩)
  have hphC : ∀ x ∈ B, ContinuousOn (s x).phase (Set.Ico (tail.t₁ : ℝ) 1) := by
    intro x hx t ht
    have : HasDerivAt (s x).phase ((s x).value t * (l.at x).velocity) t :=
      (hadm x (hBsub hx)).2.2.2 t (by rw [hint]; exact ⟨h0t t ht.1, ht.2⟩)
    exact this.continuousAt.continuousWithinAt
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hw : ∀ x ∈ B, cpt x ch.kap * F.τs x ^ ch.e = -(l.at x).velocity * (c : ℂ) := by
    intro x hx
    rw [hvel x hx]
    field_simp
  have hVp : ∀ x ∈ B, ContinuousOn (fun ρ => (s x).value (tOf ch.e c ρ)) (Set.Ioc 0 1) ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => (s x).value (tOf ch.e c ρ))
        (lauG q (F.body x) (F.τs x) ρ) ρ) ∧
      (s x).value (tOf ch.e c 1) = (s x).value (tail.t₁ : ℝ) := fun x hx =>
    chord_pull_ode he0 hc hct (hvalC x hx) (hvalD x hx) (hid x hx)
  have hPp : ∀ x ∈ B, ContinuousOn (fun ρ => (s x).phase (tOf ch.e c ρ)) (Set.Ioc 0 1) ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => (s x).phase (tOf ch.e c ρ))
        ((s x).value (tOf ch.e c ρ) *
          (cpt x ch.kap * F.τs x ^ ch.e * ((ch.e : ℤ) : ℂ) * (ρ : ℂ) ^ ((ch.e : ℤ) - 1))) ρ) ∧
      (s x).phase (tOf ch.e c 1) = (s x).phase (tail.t₁ : ℝ) := fun x hx =>
    chord_pull_ode he0 hc hct (hphC x hx) (hphD x hx)
      (G := fun ρ => (s x).value (tOf ch.e c ρ) *
        (cpt x ch.kap * F.τs x ^ ch.e * ((ch.e : ℤ) : ℂ) * (ρ : ℂ) ^ ((ch.e : ℤ) - 1)))
      (fun t ht => chord_pull_density he0 hc hct (hw x hx) (s x).value t ht)
  -- joint continuity of the pulled-back phase
  have hV1c : ContinuousOn (fun x => (s x).value (tail.t₁ : ℝ)) B := fun x hx =>
    ((hut x (hBsub hx)).mono hBsub).continuousWithinAt
  have hΨ1c : ContinuousOn (fun x => (s x).phase (tail.t₁ : ℝ)) B := fun x hx =>
    ((hvt x (hBsub hx)).mono hBsub).continuousWithinAt
  have hτc : ContinuousOn F.τs B := by rw [← hFC]; exact F.hτJ
  have hWc : ContinuousOn (fun x => cpt x ch.kap * F.τs x ^ ch.e) B :=
    (((ParamDiff.contDiff_cpt ch.kap).differentiable one_ne_zero).continuous.continuousOn).mul (hτc.pow ch.e)
  have hVrep : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (s x).value (tOf ch.e c ρ) =
      (s x).value (tail.t₁ : ℝ) - ∫ r in ρ..1, lauG q (F.body x) (F.τs x) r := by
    intro x hx ρ hρ
    have hxF : x ∈ F.C := hFC ▸ hx
    have h1 : (s x).value (tOf ch.e c ρ) = (s x).value (tOf ch.e c 1) -
        ∫ r in ρ..1, lauG q (F.body x) (F.τs x) r :=
      prim_rep (hVp x hx).1 (hVp x hx).2.1 (F.lauG_cont q hxF) hρ
    rw [h1, (hVp x hx).2.2]
  have hΨrep : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (s x).phase (tOf ch.e c ρ) =
      (s x).phase (tail.t₁ : ℝ) - ∫ r in ρ..1, (s x).value (tOf ch.e c r) *
        ((cpt x ch.kap * F.τs x ^ ch.e) * ((ch.e : ℤ) : ℂ) * (r : ℂ) ^ ((ch.e : ℤ) - 1)) := by
    intro x hx ρ hρ
    have hρc : ∀ r ∈ Set.Ioc (0 : ℝ) 1, (r : ℂ) ≠ 0 := fun r hr => by exact_mod_cast hr.1.ne'
    have hUpc : ContinuousOn (fun r : ℝ => (cpt x ch.kap * F.τs x ^ ch.e) * ((ch.e : ℤ) : ℂ) *
        (r : ℂ) ^ ((ch.e : ℤ) - 1)) (Set.Ioc 0 1) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun r hr => Or.inl (hρc r hr))
    have h1 : (s x).phase (tOf ch.e c ρ) = (s x).phase (tOf ch.e c 1) -
        ∫ r in ρ..1, (s x).value (tOf ch.e c r) *
          ((cpt x ch.kap * F.τs x ^ ch.e) * ((ch.e : ℤ) : ℂ) * (r : ℂ) ^ ((ch.e : ℤ) - 1)) :=
      prim_rep (hPp x hx).1 (hPp x hx).2.1 ((hVp x hx).1.mul hUpc) hρ
    rw [h1, (hPp x hx).2.2]
  have hjoint : ∀ ρ0 : ℝ, 0 < ρ0 → ContinuousOn (fun p : (Fin n → ℝ) × ℝ => (s p.1).phase (tOf ch.e c p.2))
      (B ×ˢ Set.Icc ρ0 1) := fun ρ0 hρ0 =>
    phase_joint_cont F (s := (ch.e : ℤ)) (q := q) hFC (fun x ρ => (s x).value (tOf ch.e c ρ))
      (fun x ρ => (s x).phase (tOf ch.e c ρ)) (fun x => (s x).value (tail.t₁ : ℝ))
      (fun x => (s x).phase (tail.t₁ : ℝ)) (fun x => cpt x ch.kap * F.τs x ^ ch.e) hV1c hΨ1c hWc hVrep hΨrep hρ0
  have hcontu : ∀ ρ0 : ℝ, 0 < ρ0 → ContinuousOn (fun z : (Fin n → ℝ) × ℝ =>
      ((z.2 : ℝ) : ℂ) ^ p * (s z.1).phase (tOf ch.e c z.2)) (B ×ˢ Set.Icc ρ0 1) := fun ρ0 hρ0 =>
    (((Complex.continuous_ofReal.comp continuous_snd).pow p).continuousOn).mul (hjoint ρ0 hρ0)
  -- the leading coefficient
  have hGid : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (ch.e : ℤ) =
      ((F.τs x ^ ch.e)⁻¹) * lauG q (G.body x) (G.τs x) ρ := by
    intro x hx ρ hρ
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
    have hτ0 : F.τs x ≠ 0 := F.hτ0 x (hFC ▸ hx)
    simp only [lauG, hGbody, hGτ, zpow_natCast]
    field_simp
    ring
  have hlead : ∀ x ∈ B, a x = leadF F G q ch.e x ((F.τs x ^ ch.e)⁻¹) (cpt x ch.kap * F.τs x ^ ch.e)
      ((s x).value (tail.t₁ : ℝ)) ((s x).phase (tail.t₁ : ℝ)) p c := by
    intro x hx
    have hxF : x ∈ F.C := hFC ▸ hx
    have hxG : x ∈ G.C := hGC ▸ hx
    exact lead_coeff_formula F G hxF hxG he0 hc hct ((F.τs x ^ ch.e)⁻¹) (cpt x ch.kap * F.τs x ^ ch.e)
      (V := (s x).value)
      (h := fun t => f.secondDerivative.value x ((l.at x).point t) ((s x).y t) * (l.at x).velocity)
      (Φ := (s x).phase) (hvalC x hx) (hvalD x hx) (hid x hx) (hphC x hx) (vel := (l.at x).velocity)
      (hphD x hx) (hw x hx) (hGid x hx) p (K := K) (a := a x) (fun ρ hρ => (ha x (hBsub hx) ρ hρ).2)
  have hF0 : x₀ ∈ F.C := hFC ▸ hx₀B
  have hdτ : DifferentiableWithinAt ℝ F.τs B x₀ := by
    have := (F.hτF x₀ hF0).differentiableWithinAt
    rwa [hFC] at this
  have hdκ : DifferentiableWithinAt ℝ (fun x => cpt x ch.kap) B x₀ :=
    ((ParamDiff.contDiff_cpt ch.kap).differentiable one_ne_zero x₀).differentiableWithinAt
  have hdW : DifferentiableWithinAt ℝ (fun x => cpt x ch.kap * F.τs x ^ ch.e) B x₀ := hdκ.mul (hdτ.pow _)
  have hdS : DifferentiableWithinAt ℝ (fun x => (F.τs x ^ ch.e)⁻¹) B x₀ :=
    (hdτ.pow _).inv (pow_ne_zero _ (F.hτ0 x₀ hF0))
  have hdV1 : DifferentiableWithinAt ℝ (fun x => (s x).value (tail.t₁ : ℝ)) B x₀ := (hut x₀ hx₀).mono hBsub
  have hdΨ1 : DifferentiableWithinAt ℝ (fun x => (s x).phase (tail.t₁ : ℝ)) B x₀ := (hvt x₀ hx₀).mono hBsub
  have hda : DifferentiableWithinAt ℝ a B x₀ :=
    (leadF_differentiableWithinAt F G q ch.e hFC hGC hx₀B hdS hdW hdV1 hdΨ1 p c).congr
      (fun x hx => hlead x hx) (hlead x₀ hx₀B)
  have ha0 : m ≤ ‖a x₀‖ :=
    norm_ge_of_rate (u := fun ρ => (ρ : ℂ) ^ p * (s x₀).phase (tOf ch.e c ρ)) hK
      (fun ρ hρ => (ha x₀ hx₀ ρ hρ).1) (fun ρ hρ => (ha x₀ hx₀ ρ hρ).2)
  have hax0 : a x₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha0; linarith
  -- the phase never vanishes on the tail
  have hρt : ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, tailRho ch.e c t ∈ Set.Ioc (0 : ℝ) 1 ∧
      tOf ch.e c (tailRho ch.e c t) = t := fun t ht =>
    ⟨tailRho_mem he0 hc hct ht.1 ht.2, tOf_tailRho he0 hc ht.2.le⟩
  have hphne : ∀ x ∈ B, ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, (s x).phase t ≠ 0 := by
    intro x hx t ht h0
    obtain ⟨hρ, hρe⟩ := hρt t ht
    have := (ha x (hBsub hx) _ hρ).1
    rw [hρe, h0, mul_zero, norm_zero] at this
    linarith
  -- uniform closeness
  have hclose := uniform_close hBc hK (u := fun x ρ => (ρ : ℂ) ^ p * (s x).phase (tOf ch.e c ρ)) (a := a)
    (fun x hx ρ hρ => (ha x (hBsub hx) ρ hρ).2) hcontu hx₀B hda.continuousWithinAt (ε := m / 2) (by positivity)
  -- the identity of the finite parts
  have hdens : ∀ x t, f.density x ClosedFormDifferential.logarithmicPhaseDerivative (l.at x) (s x) t =
      (s x).value t * (l.at x).velocity / (s x).phase t := fun x t => by simp [CurveForm.density]
  have hFPeq : ∀ x, (finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x ClosedFormDifferential.logarithmicPhaseDerivative (l.at x) (s x) t) =
      finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε), (s x).value t * (l.at x).velocity / (s x).phase t := by
    intro x
    simp only [hdens]
  set FP : (Fin n → ℝ) → ℂ := fun x => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
    (s x).value t * (l.at x).velocity / (s x).phase t with hFP
  have hfin' : ∀ x ∈ B, ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε), (s x).value t * (l.at x).velocity / (s x).phase t) P r L := by
    intro x hx
    obtain ⟨P, r, L, h⟩ := hfin x (hBsub hx)
    refine ⟨P, r, L, ?_⟩
    simp only [hdens] at h
    exact h
  have hev : ∀ᶠ x in 𝓝[B] x₀, FP x = FP x₀ +
      (Complex.log (a x / a x₀) - Complex.log ((s x).phase (tail.t₁ : ℝ) / (s x₀).phase (tail.t₁ : ℝ))) := by
    filter_upwards [hclose] with x hxcl
    obtain ⟨hxB, hax, hux⟩ := hxcl
    have hrat : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖((ρ : ℂ) ^ p * (s x).phase (tOf ch.e c ρ)) /
        ((ρ : ℂ) ^ p * (s x₀).phase (tOf ch.e c ρ)) - 1‖ ≤ 1 / 2 := fun ρ hρ =>
      ratio_close hm (ha x₀ hx₀ ρ hρ).1 (hux ρ hρ)
    have hrata : ‖a x / a x₀ - 1‖ ≤ 1 / 2 := ratio_close hm ha0 hax
    have hpow : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ^ p ≠ 0 := fun ρ hρ =>
      pow_ne_zero _ (by exact_mod_cast hρ.1.ne')
    have hrt : ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, (s x).phase t / (s x₀).phase t =
        ((tailRho ch.e c t : ℝ) : ℂ) ^ p * (s x).phase (tOf ch.e c (tailRho ch.e c t)) /
          (((tailRho ch.e c t : ℝ) : ℂ) ^ p * (s x₀).phase (tOf ch.e c (tailRho ch.e c t))) := by
      intro t ht
      obtain ⟨hρ, hρe⟩ := hρt t ht
      rw [hρe, mul_div_mul_left _ _ (hpow _ hρ)]
    have hxP := hBsub hxB
    have hlim : Tendsto (fun ε : ℝ => (s x).phase (1 - ε) / (s x₀).phase (1 - ε)) (𝓝[>] 0) (𝓝 (a x / a x₀)) := by
      have h1 := (tendsto_of_rate (u := fun ρ => (ρ : ℂ) ^ p * (s x).phase (tOf ch.e c ρ)) (a := a x) (K := K)
        (fun ρ hρ => (ha x hxP ρ hρ).2)).comp (tendsto_tail_radius he0 hc)
      have h2 := (tendsto_of_rate (u := fun ρ => (ρ : ℂ) ^ p * (s x₀).phase (tOf ch.e c ρ)) (a := a x₀) (K := K)
        (fun ρ hρ => (ha x₀ hx₀ ρ hρ).2)).comp (tendsto_tail_radius he0 hc)
      refine (h1.div h2 hax0).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
      have ht : (1 - ε) ∈ Set.Ico (tail.t₁ : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hρε : tailRho ch.e c (1 - ε) = (ε / c) ^ ((ch.e : ℝ)⁻¹) := by
        unfold tailRho; congr 2; ring
      rw [hrt (1 - ε) ht, hρε]
      simp only [Pi.div_apply, Function.comp_apply]
    have hJev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (tail.t₁ : ℝ) ≤ 1 - ε ∧ Set.Icc (tail.t₁ : ℝ) (1 - ε) ⊆ Set.Ico (tail.t₁ : ℝ) 1 ∧
        Set.Ioo (tail.t₁ : ℝ) (1 - ε) ⊆ Set.Ioo (tail.t₁ : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
      exact ⟨by linarith [hε.2], fun t ht => ⟨ht.1, by linarith [ht.2, hε.1]⟩,
        fun t ht => ⟨ht.1, by linarith [ht.2, hε.1]⟩⟩
    exact fp_log_identity he0 (t1 := (tail.t₁ : ℝ)) (cut := fun ε => 1 - ε)
      (J := Set.Ico (tail.t₁ : ℝ) 1) (Jo := Set.Ioo (tail.t₁ : ℝ) 1) (φ := (s x).phase) (φ0 := (s x₀).phase)
      (d := fun t => (s x).value t * (l.at x).velocity) (d0 := fun t => (s x₀).value t * (l.at x₀).velocity)
      hJev ⟨le_rfl, ht1⟩ (hphC x hxB) (hphC x₀ hx₀B) ((hvalC x hxB).mul continuousOn_const)
      ((hvalC x₀ hx₀B).mul continuousOn_const) (hphD x hxB) (hphD x₀ hx₀B) (hphne x hxB) (hphne x₀ hx₀B)
      (fun t ht => by
        rw [hrt t ht]; exact slit_of_close (hrat _ (hρt t ht).1))
      (slit_of_close hrata) hlim ((hfin' x hxB).choose_spec.choose_spec.choose_spec)
      ((hfin' x₀ hx₀B).choose_spec.choose_spec.choose_spec)
  -- differentiability
  have hdiv : DifferentiableWithinAt ℝ (fun x => a x / a x₀) B x₀ := dwa_div_const hda _
  have hdiv2 : DifferentiableWithinAt ℝ (fun x => (s x).phase (tail.t₁ : ℝ) / (s x₀).phase (tail.t₁ : ℝ)) B x₀ :=
    dwa_div_const hdΨ1 _
  have hΨ0 : (s x₀).phase (tail.t₁ : ℝ) ≠ 0 := hphne x₀ hx₀B _ ⟨le_rfl, ht1⟩
  have hdlog1 : DifferentiableWithinAt ℝ (fun x => Complex.log (a x / a x₀)) B x₀ := by
    have hz : a x₀ / a x₀ ∈ Complex.slitPlane := by rw [div_self hax0]; exact Complex.one_mem_slitPlane
    exact ((Complex.differentiableAt_log hz).restrictScalars ℝ).comp_differentiableWithinAt x₀ hdiv
  have hdlog2 : DifferentiableWithinAt ℝ (fun x => Complex.log
      ((s x).phase (tail.t₁ : ℝ) / (s x₀).phase (tail.t₁ : ℝ))) B x₀ := by
    have hz : (s x₀).phase (tail.t₁ : ℝ) / (s x₀).phase (tail.t₁ : ℝ) ∈ Complex.slitPlane := by
      rw [div_self hΨ0]; exact Complex.one_mem_slitPlane
    exact ((Complex.differentiableAt_log hz).restrictScalars ℝ).comp_differentiableWithinAt x₀ hdiv2
  have hΔ : DifferentiableWithinAt ℝ (fun x => FP x₀ +
      (Complex.log (a x / a x₀) - Complex.log ((s x).phase (tail.t₁ : ℝ) / (s x₀).phase (tail.t₁ : ℝ))))
      B x₀ := (hdlog1.sub hdlog2).const_add _
  have hdFP : DifferentiableWithinAt ℝ FP B x₀ := by
    refine hΔ.congr_of_eventuallyEq hev ?_
    show FP x₀ = FP x₀ + (Complex.log (a x₀ / a x₀) - Complex.log ((s x₀).phase (tail.t₁ : ℝ) /
      (s x₀).phase (tail.t₁ : ℝ)))
    rw [div_self hax0, div_self hΨ0]; simp
  have hfun : (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x' ClosedFormDifferential.logarithmicPhaseDerivative (l.at x') (s x') t) = FP :=
    funext hFPeq
  rw [hfun]
  exact hdFP.mono_of_mem_nhdsWithin hBmem


set_option maxHeartbeats 6400000 in
/-- E2. The chord end, differential `dF / F`: the finite part of the tail integral is differentiable in the
parameters within the box, for an ABSTRACT family of lifts `s x` read on the tail window only (`TailWin`, with the
junction enclosures `f1 ∋ F'(t₁)`, `f0 ∋ F(t₁)` of `s x`). The log hypothesis is the computed check
`tailLogBall? ... = some _`. -/
theorem chord_end_log_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (h00 : (0 : ℝ) ≤ tail.t₀) (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S ((s x).y t))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y tail.t₁) (ParamDiff.pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (ParamDiff.pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (ParamDiff.pbox b) x)
    {f1 f0 B0 : FBall}
    (hB : tailLogBall? S st f (b.toBalls S) l ch tail zr tauS cert f1 f0 = some B0)
    (hwin : ∀ x, b.Mem x → TailWin S f x l tail (s x) ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁))
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x' ClosedFormDifferential.logarithmicPhaseDerivative (l.at x') (s x') t)
      (ParamDiff.pbox b) x₀ := by
  obtain ⟨p, m, K, hm, hK, hunif⟩ := tailLogBall?_uniform_win hS f st b cert l tail zr tauS ch htd htube hB
  refine chord_end_log_core hS f st b htd hvalid h00 ht01 ht1 htube s hadm hdisc hyt hut hvt p m K
    (by exact_mod_cast hm) (by exact_mod_cast hK) ?_ ?_ hx₀
  · intro x hx
    obtain ⟨hw, hf1, hf0⟩ := hwin x hx
    exact hunif hx hw hf1 hf0
  · intro x hx
    obtain ⟨hw, hf1, hf0⟩ := hwin x hx
    exact (tailLogBall?_sound_win hS f st b cert hx l tail zr tauS ch htd htube hw hB hf1 hf0).1.imp
      (fun P => fun h => h.imp (fun r h' => h'.imp (fun L h'' => h''.1)))

set_option maxHeartbeats 6400000 in
/-- The anchored form of `chord_end_log_win`: the lifts are `liftOf` of the tube data (`TailCtx`). -/
theorem chord_end_log {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) {l : LegSpec n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall}
    {cert : PrincipalCert n} (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (h00 : (0 : ℝ) ≤ tail.t₀) (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S ((s x).y t))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y tail.t₁) (ParamDiff.pbox b) x)
    (hut : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').value tail.t₁) (ParamDiff.pbox b) x)
    (hvt : ∀ x, b.Mem x → DifferentiableWithinAt ℝ (fun x' => (s x').phase tail.t₁) (ParamDiff.pbox b) x)
    {f1 f0 B0 : FBall}
    (hB : tailLogBall? S st f (b.toBalls S) l ch tail zr tauS cert f1 f0 = some B0)
    (hlift : ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), TailCtx S f x l tail yg ∧
      s x = liftOf f x (l.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁))
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x' ClosedFormDifferential.logarithmicPhaseDerivative (l.at x') (s x') t)
      (ParamDiff.pbox b) x₀ :=
  chord_end_log_win hS f st b htd hvalid h00 ht01 ht1 htube s hadm hdisc hyt hut hvt hB
    (TailCtx.win_family b s hlift) hx₀

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.chord_end_log_core
#print axioms CatalanCore.Uniform.Decay.Machine.chord_end_log_win
#print axioms CatalanCore.Uniform.Decay.Machine.chord_end_log
