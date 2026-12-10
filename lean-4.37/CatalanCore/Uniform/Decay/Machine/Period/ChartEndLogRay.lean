module

public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndLog
public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndRayF
public import CatalanCore.Uniform.Decay.Machine.Eval.RayHandoff
public import CatalanCore.Uniform.Decay.Machine.Eval.TailLogUniform

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative, E3: `dF / F` at an end at infinity

The same argument as at a chord end (`ChartEndLog.lean`), through the inverted curve: the chart radius `ρ`,
the leg parameter `T = invT (tOf ρ) = T₁ ρ^{-e}`, the pulled-back phase `Ψ x ρ = F_x(T)`, the cut-off
`T = 1/ε`. -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral Finset Complex
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

section leadgen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The explicit leading coefficient, for a general exponent `s` of the leg point and a second family `G`. -/
noncomputable def leadG (F G : CircleFam E) (q q' e : ℕ) (s : ℤ) (x : E) (S w v₁ Ψ₁ : ℂ) (p : ℕ) (κ : ℝ) : ℂ :=
  ((Pi.single (0 : ℤ) Ψ₁ : ℤ → ℂ) (0 - (p : ℤ)) + (-1) * ((Pi.single (0 : ℤ) (w * v₁) : ℤ → ℂ) (0 - (p : ℤ)) +
      (Pi.single s (-(v₁ * w)) : ℤ → ℂ) (0 - (p : ℤ)) +
      w * cumC F q ((-s).toNat + 0) x ((0 - (p : ℤ)) - s) +
      (-(w * S)) * cumC G q' 0 x (0 - (p : ℤ)))) -
    ((((-1) * (w * cumD F q x ((0 - (p : ℤ)) - s) + (-(w * S)) * cumD G q' x (0 - (p : ℤ)))) / (e : ℂ)) *
      (Real.log κ : ℂ))

/-- The leading coefficient of the phase from the pulled-back functions. -/
theorem lead_coeff_gen (F G : CircleFam E) {x : E} (hx : x ∈ F.C) (hxG : x ∈ G.C) {e q q' : ℕ} (he : 0 < e)
    {s : ℤ} (hs : s ≠ 0) {κ : ℝ} (hκ : 0 < κ) (S w v₁ Ψ₁ : ℂ) {v Ψ : ℝ → ℂ}
    (hvc : ContinuousOn v (Set.Ioc 0 1))
    (hv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (lauG q (F.body x) (F.τs x) ρ) ρ) (hv1 : v 1 = v₁)
    (hM : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ s =
      S * lauG q' (G.body x) (G.τs x) ρ)
    (hΨc : ContinuousOn Ψ (Set.Ioc 0 1))
    (hΨd : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ψ (v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1))) ρ)
    (hΨ1 : Ψ 1 = Ψ₁) (p : ℕ) {K : ℝ} {a : ℂ}
    (hrate : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖(ρ : ℂ) ^ p * Ψ ρ - a‖ ≤ K * ρ) :
    a = leadG F G q q' e s x S w v₁ Ψ₁ p κ := by
  classical
  obtain ⟨cJ, dJ, hExpJ, hcJ, hdJ⟩ := row0_exp_gen F G hx hxG q q' hs S w v₁ 0 hvc hv hv1 hM
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hUpc : ContinuousOn (fun ρ : ℝ => w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) (Set.Ioc 0 1) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ => Or.inl (hρc ρ hρ))
  have hg'c : ContinuousOn (fun ρ => v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1))) (Set.Ioc 0 1) := hvc.mul hUpc
  have hΨ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Ψ δ =
      Ψ₁ * (δ : ℂ) ^ (0 : ℤ) + (-1) * ∫ ρ in δ..1, v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) := by
    intro δ hδ hδ1
    have h1 : Ψ δ = Ψ 1 - ∫ ρ in δ..1, v ρ * (w * (s : ℂ) * (ρ : ℂ) ^ (s - 1)) :=
      prim_rep hΨc hΨd hg'c ⟨hδ, hδ1⟩
    rw [h1, hΨ1]
    simp
    try ring
  have hExpΨ := exp_congr (fun δ hδ hδ1 => (hΨ δ hδ hδ1).symm) (fun m => rfl) (fun m => rfl)
    (exp_add (exp_monomial (0 : ℤ) Ψ₁ (((0 : ℕ) : ℤ) + 1)) (exp_smul hExpJ (-1)))
  have hExp := exp_mul_zpow hExpΨ (p : ℤ)
  have hr1 : (1 : ℤ) ≤ min (((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) + 1) + (p : ℤ) := by
    have : (0 : ℤ) ≤ (p : ℤ) := by positivity
    simp only [min_self]; omega
  have hrate' : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖(fun δ : ℝ => (δ : ℂ) ^ (p : ℤ) * Ψ δ) ρ - a‖ ≤ K * ρ := by
    intro ρ hρ
    simpa [zpow_natCast] using hrate ρ hρ
  have := lead_coeff_eq hExp hr1 he hκ hrate'
  rw [this]
  simp only [leadG, hcJ, hdJ]
  try simp
  try ring

theorem leadG_differentiableWithinAt (F G : CircleFam E) (q q' e : ℕ) (s : ℤ) {B : Set E} (hFC : F.C = B)
    (hGC : G.C = B) {x₀ : E} (hx₀ : x₀ ∈ B) {S w v₁ Ψ₁ : E → ℂ}
    (hS : DifferentiableWithinAt ℝ S B x₀) (hw : DifferentiableWithinAt ℝ w B x₀)
    (hv : DifferentiableWithinAt ℝ v₁ B x₀) (hΨ : DifferentiableWithinAt ℝ Ψ₁ B x₀) (p : ℕ) (κ : ℝ) :
    DifferentiableWithinAt ℝ (fun x => leadG F G q q' e s x (S x) (w x) (v₁ x) (Ψ₁ x) p κ) B x₀ := by
  have hF0 : x₀ ∈ F.C := hFC ▸ hx₀
  have hG0 : x₀ ∈ G.C := hGC ▸ hx₀
  have hdC : ∀ (N : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC F q N y m) B x₀ := fun N m => by
    have := cumC_differentiableWithinAt F q N hF0 m
    rwa [hFC] at this
  have hdCG : ∀ (N : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC G q' N y m) B x₀ := fun N m => by
    have := cumC_differentiableWithinAt G q' N hG0 m
    rwa [hGC] at this
  have hdD : ∀ (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumD F q y m) B x₀ := fun m => by
    have := cumD_differentiableWithinAt F q hF0 m
    rwa [hFC] at this
  have hdDG : ∀ (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumD G q' y m) B x₀ := fun m => by
    have := cumD_differentiableWithinAt G q' hG0 m
    rwa [hGC] at this
  unfold leadG
  refine DifferentiableWithinAt.sub ?_ ?_
  · refine DifferentiableWithinAt.add (differentiableWithinAt_single hΨ _ _) ?_
    refine DifferentiableWithinAt.mul (differentiableWithinAt_const _) ?_
    refine DifferentiableWithinAt.add (DifferentiableWithinAt.add (DifferentiableWithinAt.add
      (differentiableWithinAt_single (hw.mul hv) _ _) (differentiableWithinAt_single (hv.mul hw).neg _ _))
      (hw.mul (hdC _ _))) ((hw.mul hS).neg.mul (hdCG _ _))
  · refine DifferentiableWithinAt.mul ?_ (differentiableWithinAt_const _)
    have hd : DifferentiableWithinAt ℝ (fun y => (-1 : ℂ) * (w y * cumD F q y (0 - (p : ℤ) - s) +
        (-(w y * S y)) * cumD G q' y (0 - (p : ℤ)))) B x₀ :=
      DifferentiableWithinAt.mul (differentiableWithinAt_const (-1 : ℂ))
        ((hw.mul (hdD (0 - (p : ℤ) - s))).add ((hw.mul hS).neg.mul (hdDG (0 - (p : ℤ)))))
    exact dwa_div_const hd (e : ℂ)

end leadgen

/-! ### The radius of the cut-off and the surjectivity of the chart radius -/

theorem ray_radius {e : ℕ} (he : 0 < e) {w₀ : ℚ} {u₁ c T₁ : ℝ} (hc : c = 1 - u₁) (hT : T₁ = invT w₀ u₁)
    (hT₁ : 0 < T₁) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / T₁)) :
    (ε / (1 / T₁)) ^ ((e : ℝ)⁻¹) ∈ Set.Ioc (0 : ℝ) 1 ∧
      invT w₀ (tOf e c ((ε / (1 / T₁)) ^ ((e : ℝ)⁻¹))) = 1 / ε := by
  have hc' : 0 < 1 / T₁ := one_div_pos.mpr hT₁
  have hx0 : 0 < ε / (1 / T₁) := div_pos hε.1 hc'
  have hx1 : ε / (1 / T₁) ≤ 1 := by rw [div_le_one hc']; exact hε.2.le
  have hρ0 : 0 < (ε / (1 / T₁)) ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hx0 _
  refine ⟨⟨hρ0, Real.rpow_le_one hx0.le hx1 (by positivity)⟩, ?_⟩
  have hρe : ((ε / (1 / T₁)) ^ ((e : ℝ)⁻¹)) ^ e = ε / (1 / T₁) := Real.rpow_inv_natCast_pow hx0.le he.ne'
  have := invT_tOf (w₀ := w₀) (e := e) hc ((ε / (1 / T₁)) ^ ((e : ℝ)⁻¹))
  rw [this, ← hT, zpow_neg, zpow_natCast, hρe]
  have := hε.1.ne'
  field_simp

theorem ray_surj {e : ℕ} (he : 0 < e) {w₀ : ℚ} {u₁ c T₁ : ℝ} (hc : c = 1 - u₁) (hT : T₁ = invT w₀ u₁)
    (hT₁ : 0 < T₁) {T : ℝ} (hTT : T₁ ≤ T) :
    ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, invT w₀ (tOf e c ρ) = T := by
  have hT0 : 0 < T := lt_of_lt_of_le hT₁ hTT
  have hx0 : 0 < T₁ / T := div_pos hT₁ hT0
  have hx1 : T₁ / T ≤ 1 := by rw [div_le_one hT0]; exact hTT
  obtain ⟨ρ, hρ, hρe⟩ := exists_radius he hx0 hx1
  refine ⟨ρ, hρ, ?_⟩
  rw [invT_tOf (w₀ := w₀) (e := e) hc ρ, ← hT, zpow_neg, zpow_natCast, hρe]
  field_simp


set_option maxHeartbeats 12800000 in
/-- The end at infinity, differential `dF / F`, from the uniform germ data `(p, m, K, a)` of the computed check. -/
theorem ray_end_log_core {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
    (b : CertifiedParameters n) (a d : ClosedFormComplexExpr n) (κ : ℤ) {w₀ : ℚ} (hw₀ : 0 < w₀)
    {l : LegSpec n} (hl : l.shape = LegShape.ray) (hla : l.start = a) (hld : l.finish = d)
    {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    (htd : TailData S ch (LegSpec.rayChord w₀) (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st (f.rayInverted a d κ) (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S (f.rayInverted a d κ).poly (b.toBalls S)
      ((LegSpec.rayChord w₀ : LegSpec n).pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hadm : ∀ x, b.Mem x → f.LiftAdmissible x (l.at x) (s x))
    (hdisc : ∀ x, b.Mem x → ∀ u ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁,
      tail.disc.Contains S ((s x).y (invT w₀ u) * ((invW w₀ u : ℝ) : ℂ) ^ κ))
    (hyt : ∀ x, b.Mem x → ContinuousWithinAt (fun x' => (s x').y (invT w₀ tail.t₁)) (ParamDiff.pbox b) x)
    (hut : ∀ x, b.Mem x →
      DifferentiableWithinAt ℝ (fun x' => (s x').value (invT w₀ tail.t₁)) (ParamDiff.pbox b) x)
    (hvt : ∀ x, b.Mem x →
      DifferentiableWithinAt ℝ (fun x' => (s x').phase (invT w₀ tail.t₁)) (ParamDiff.pbox b) x)
    (p : ℕ) (m K : ℝ) (hm : 0 < m) (hK : 0 ≤ K)
    (hgerm : ∀ x, b.Mem x → ∃ al : ℂ, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      m ≤ ‖(ρ : ℂ) ^ p * (s x).phase (invT w₀ (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ))‖ ∧
        ‖(ρ : ℂ) ^ p * (s x).phase (invT w₀ (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ)) - al‖ ≤ K * ρ)
    (hfin : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (invT w₀ tail.t₁)..(1 / ε),
        f.density x ClosedFormDifferential.logarithmicPhaseDerivative (l.at x) (s x) t) P r L)
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (invT w₀ tail.t₁)..(1 / ε),
      f.density x' ClosedFormDifferential.logarithmicPhaseDerivative (l.at x') (s x') t)
      (ParamDiff.pbox b) x₀ := by
  classical
  have ht0 : (tail.t₀ : ℝ) < 1 := lt_trans ht01 ht1
  have hint : ∀ x, (l.at x).interior = Set.Ioi 0 := fun x => by
    unfold Leg.interior LegSpec.at
    simp [hl]
  have hptR : ∀ x (t : ℝ), (l.at x).point t = cpt x a + cpt x d * (t : ℂ) := fun x t => by
    rw [LegSpec.at_point_ray l x hl t, hla, hld]
  have hvelR : ∀ x, (l.at x).velocity = cpt x d := fun x => by
    rw [LegSpec.at_velocity_ray l x hl, hld]
  have hT0 : 0 < invT w₀ (tail.t₀ : ℝ) := invT_pos hw₀ ht0
  have hsc : ∀ x, b.Mem x → ContinuousOn (s x).y (Set.Ioi (invT w₀ (tail.t₀ : ℝ))) := fun x hx =>
    ((hadm x hx).1).mono (by rw [hint]; exact fun T hT => lt_trans hT0 hT)
  have hs : ∀ x, b.Mem x → ∀ T : ℝ, invT w₀ (tail.t₀ : ℝ) < T →
      f.poly.eval x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) = 0 ∧
      (f.poly.pder .y).eval x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) ≠ 0 := fun x hx T hT => by
    have := (hadm x hx).2.1 T (by rw [hint]; exact lt_trans hT0 hT)
    rw [hptR] at this
    exact ⟨this.1, this.2.1⟩
  obtain ⟨B, F, q, hBmem, hBsub, hx₀B, hFC, he0, hvel', hpt', hid'⟩ :=
    chart_family hS (f.rayInverted a d κ) st b htd hvalid ht01 ht1 htube (fun x => rayLift w₀ κ (s x))
      (fun x hx => rayLift_cont hw₀ κ ht0 (s x) (hsc x hx))
      (fun x hx => rayLift_hs f a d κ x hw₀ ht0 (s x) (hs x hx)) hdisc hx₀
      ((hyt x₀ hx₀).mul continuousWithinAt_const)
  set u₁ : ℝ := (tail.t₁ : ℝ) with hu₁
  set c : ℝ := 1 - u₁ with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hct : c = 1 - u₁ := rfl
  set T₁ : ℝ := invT w₀ u₁ with hT₁def
  have hT₁ : 0 < T₁ := invT_pos hw₀ ht1
  have hc' : 0 < 1 / T₁ := one_div_pos.mpr hT₁
  set Wf : (Fin n → ℝ) → ℂ := fun x => cpt x d * ((T₁ : ℝ) : ℂ) with hWf
  have hBc : IsCompact B := hFC ▸ F.hC
  choose! al hal using hgerm
  -- per-parameter facts in the leg parameter
  have hvalD : ∀ x ∈ B, ∀ T : ℝ, 0 < T → HasDerivAt (s x).value
      (f.secondDerivative.value x (cpt x a + cpt x d * (T : ℂ)) ((s x).y T) * cpt x d) T := fun x hx T hT => by
    have := (hadm x (hBsub hx)).2.2.1 T (by rw [hint]; exact hT)
    rwa [hptR, hvelR] at this
  have hphD : ∀ x ∈ B, ∀ T : ℝ, 0 < T → HasDerivAt (s x).phase ((s x).value T * cpt x d) T := fun x hx T hT => by
    have := (hadm x (hBsub hx)).2.2.2 T (by rw [hint]; exact hT)
    rwa [hvelR] at this
  have hvalC : ∀ x ∈ B, ContinuousOn (s x).value (Set.Ici T₁) := fun x hx T hT =>
    (hvalD x hx T (lt_of_lt_of_le hT₁ hT)).continuousAt.continuousWithinAt
  have hphC : ∀ x ∈ B, ContinuousOn (s x).phase (Set.Ici T₁) := fun x hx T hT =>
    (hphD x hx T (lt_of_lt_of_le hT₁ hT)).continuousAt.continuousWithinAt
  have hs0 : (-(ch.e : ℤ)) ≠ 0 := by
    have : (ch.e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    omega
  have hVp : ∀ x ∈ B, ContinuousOn (fun ρ => (s x).value (invT w₀ (tOf ch.e c ρ))) (Set.Ioc 0 1) ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => (s x).value (invT w₀ (tOf ch.e c ρ)))
        (lauG q (F.body x) (F.τs x) ρ) ρ) ∧
      (s x).value (invT w₀ (tOf ch.e c 1)) = (s x).value T₁ := by
    intro x hx
    have hΦc : ContinuousOn (fun u => (s x).value (invT w₀ u)) (Set.Ico u₁ 1) := fun u hu => by
      have h1 := (hvalD x hx _ (invT_pos hw₀ hu.2)).continuousAt
      have h2 : ContinuousAt (invT w₀) u := (hasDerivAt_invT hw₀ hu.2).continuousAt
      exact (h1.comp h2).continuousWithinAt
    have hΦd : ∀ u ∈ Set.Ioo u₁ 1, HasDerivAt (fun u => (s x).value (invT w₀ u))
        ((f.rayInverted a d κ).secondDerivative.value x (((LegSpec.rayChord w₀ : LegSpec n).at x).point u)
          ((rayLift w₀ κ (s x)).y u) * (((LegSpec.rayChord w₀ : LegSpec n).at x).velocity)) u := by
      intro u hu
      have h1 := (hvalD x hx _ (invT_pos hw₀ hu.2)).scomp u (hasDerivAt_invT hw₀ hu.2)
      rw [ray_density_eq f a d κ x hw₀ (s x) hu.2]
      refine h1.congr_deriv ?_
      simp only [Complex.real_smul]
      push_cast
      ring
    exact chord_pull_ode he0 hc hct hΦc hΦd (fun t ht => hid' x hx t ht)
  have hPp : ∀ x ∈ B, ContinuousOn (fun ρ => (s x).phase (invT w₀ (tOf ch.e c ρ))) (Set.Ioc 0 1) ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => (s x).phase (invT w₀ (tOf ch.e c ρ)))
        ((s x).value (invT w₀ (tOf ch.e c ρ)) *
          (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))) ρ) ∧
      (s x).phase (invT w₀ (tOf ch.e c 1)) = (s x).phase T₁ := by
    intro x hx
    have hΦc' : ContinuousOn (fun u => (s x).phase (invT w₀ u)) (Set.Ico u₁ 1) := fun u hu => by
      have h1 := (hphD x hx _ (invT_pos hw₀ hu.2)).continuousAt
      have h2 : ContinuousAt (invT w₀) u := (hasDerivAt_invT hw₀ hu.2).continuousAt
      exact (h1.comp h2).continuousWithinAt
    have hΦd' : ∀ u ∈ Set.Ioo u₁ 1, HasDerivAt (fun u => (s x).phase (invT w₀ u))
        ((s x).value (invT w₀ u) * cpt x d * (((w₀ : ℝ) / (invW w₀ u) ^ 2 : ℝ) : ℂ)) u := by
      intro u hu
      have h1 := (hphD x hx _ (invT_pos hw₀ hu.2)).scomp u (hasDerivAt_invT hw₀ hu.2)
      refine h1.congr_deriv ?_
      simp only [Complex.real_smul]
      ring
    exact chord_pull_ode he0 hc hct hΦc' hΦd'
      (G := fun ρ => (s x).value (invT w₀ (tOf ch.e c ρ)) *
        (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (ρ : ℂ) ^ (-(ch.e : ℤ) - 1))) (fun t ht => by
      have hρ := tailRho_mem he0 hc hct ht.1 ht.2
      have h1 : tOf ch.e c (tailRho ch.e c t) = t := tOf_tailRho he0 hc ht.2.le
      have h2 := invT_deriv_eq hw₀ he0 hct hc ht.2 ht.1
      simp only [h1, hWf, hT₁def, h2]
      push_cast
      ring)
  -- joint continuity of the pulled-back phase
  have hV1c : ContinuousOn (fun x => (s x).value T₁) B := fun x hx =>
    ((hut x (hBsub hx)).mono hBsub).continuousWithinAt
  have hΨ1c : ContinuousOn (fun x => (s x).phase T₁) B := fun x hx =>
    ((hvt x (hBsub hx)).mono hBsub).continuousWithinAt
  have hWc : ContinuousOn Wf B :=
    ((((ParamDiff.contDiff_cpt d).differentiable one_ne_zero).continuous.continuousOn).mul continuousOn_const)
  have hVrep : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (s x).value (invT w₀ (tOf ch.e c ρ)) =
      (s x).value T₁ - ∫ r in ρ..1, lauG q (F.body x) (F.τs x) r := by
    intro x hx ρ hρ
    have hxF : x ∈ F.C := hFC ▸ hx
    have h1 : (s x).value (invT w₀ (tOf ch.e c ρ)) = (s x).value (invT w₀ (tOf ch.e c 1)) -
        ∫ r in ρ..1, lauG q (F.body x) (F.τs x) r :=
      prim_rep (hVp x hx).1 (hVp x hx).2.1 (F.lauG_cont q hxF) hρ
    rw [h1, (hVp x hx).2.2]
  have hΨrep : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (s x).phase (invT w₀ (tOf ch.e c ρ)) =
      (s x).phase T₁ - ∫ r in ρ..1, (s x).value (invT w₀ (tOf ch.e c r)) *
        (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (r : ℂ) ^ (-(ch.e : ℤ) - 1)) := by
    intro x hx ρ hρ
    have hρc : ∀ r ∈ Set.Ioc (0 : ℝ) 1, (r : ℂ) ≠ 0 := fun r hr => by exact_mod_cast hr.1.ne'
    have hUpc : ContinuousOn (fun r : ℝ => Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (r : ℂ) ^ (-(ch.e : ℤ) - 1))
        (Set.Ioc 0 1) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun r hr => Or.inl (hρc r hr))
    have h1 : (s x).phase (invT w₀ (tOf ch.e c ρ)) = (s x).phase (invT w₀ (tOf ch.e c 1)) -
        ∫ r in ρ..1, (s x).value (invT w₀ (tOf ch.e c r)) *
          (Wf x * (((-(ch.e : ℤ) : ℤ)) : ℂ) * (r : ℂ) ^ (-(ch.e : ℤ) - 1)) :=
      prim_rep (hPp x hx).1 (hPp x hx).2.1 ((hVp x hx).1.mul hUpc) hρ
    rw [h1, (hPp x hx).2.2]
  have hjoint : ∀ ρ0 : ℝ, 0 < ρ0 → ContinuousOn (fun z : (Fin n → ℝ) × ℝ =>
      (s z.1).phase (invT w₀ (tOf ch.e c z.2))) (B ×ˢ Set.Icc ρ0 1) := fun ρ0 hρ0 =>
    phase_joint_cont F (s := -(ch.e : ℤ)) (q := q) hFC (fun x ρ => (s x).value (invT w₀ (tOf ch.e c ρ)))
      (fun x ρ => (s x).phase (invT w₀ (tOf ch.e c ρ))) (fun x => (s x).value T₁)
      (fun x => (s x).phase T₁) Wf hV1c hΨ1c hWc hVrep hΨrep hρ0
  have hcontu : ∀ ρ0 : ℝ, 0 < ρ0 → ContinuousOn (fun z : (Fin n → ℝ) × ℝ =>
      ((z.2 : ℝ) : ℂ) ^ p * (s z.1).phase (invT w₀ (tOf ch.e c z.2))) (B ×ˢ Set.Icc ρ0 1) := fun ρ0 hρ0 =>
    (((Complex.continuous_ofReal.comp continuous_snd).pow p).continuousOn).mul (hjoint ρ0 hρ0)
  -- the leading coefficient
  have hM : ∀ x ∈ B, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (-(ch.e : ℤ)) =
      (F.τs x ^ ch.e) * lauG (q + ch.e) (F.body x) (F.τs x) ρ := by
    intro x hx ρ hρ
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
    have hτ0 : F.τs x ≠ 0 := F.hτ0 x (hFC ▸ hx)
    simp only [lauG, zpow_neg, zpow_natCast]
    rw [pow_add, mul_pow]
    field_simp
    ring
  have hlead : ∀ x ∈ B, al x = leadG F F q (q + ch.e) ch.e (-(ch.e : ℤ)) x ((F.τs x) ^ ch.e) (Wf x)
      ((s x).value T₁) ((s x).phase T₁) p (1 / T₁) := by
    intro x hx
    have hxF : x ∈ F.C := hFC ▸ hx
    exact lead_coeff_gen F F hxF hxF he0 hs0 hc' ((F.τs x) ^ ch.e) (Wf x) ((s x).value T₁) ((s x).phase T₁)
      (v := fun ρ => (s x).value (invT w₀ (tOf ch.e c ρ))) (Ψ := fun ρ => (s x).phase (invT w₀ (tOf ch.e c ρ)))
      (hVp x hx).1 (hVp x hx).2.1 (hVp x hx).2.2 (hM x hx) (hPp x hx).1 (hPp x hx).2.1 (hPp x hx).2.2 p
      (K := K) (a := al x) (fun ρ hρ => (hal x (hBsub hx) ρ hρ).2)
  have hF0 : x₀ ∈ F.C := hFC ▸ hx₀B
  have hdτ : DifferentiableWithinAt ℝ F.τs B x₀ := by
    have := (F.hτF x₀ hF0).differentiableWithinAt
    rwa [hFC] at this
  have hdd : DifferentiableWithinAt ℝ (fun x => cpt x d) B x₀ :=
    ((ParamDiff.contDiff_cpt d).differentiable one_ne_zero x₀).differentiableWithinAt
  have hdW : DifferentiableWithinAt ℝ Wf B x₀ := hdd.mul_const _
  have hdS : DifferentiableWithinAt ℝ (fun x => (F.τs x) ^ ch.e) B x₀ := hdτ.pow _
  have hdV1 : DifferentiableWithinAt ℝ (fun x => (s x).value T₁) B x₀ := (hut x₀ hx₀).mono hBsub
  have hdΨ1 : DifferentiableWithinAt ℝ (fun x => (s x).phase T₁) B x₀ := (hvt x₀ hx₀).mono hBsub
  have hda : DifferentiableWithinAt ℝ al B x₀ :=
    (leadG_differentiableWithinAt F F q (q + ch.e) ch.e (-(ch.e : ℤ)) hFC hFC hx₀B hdS hdW hdV1 hdΨ1 p
      (1 / T₁)).congr (fun x hx => hlead x hx) (hlead x₀ hx₀B)
  have ha0 : m ≤ ‖al x₀‖ :=
    norm_ge_of_rate (u := fun ρ => (ρ : ℂ) ^ p * (s x₀).phase (invT w₀ (tOf ch.e c ρ))) hK
      (fun ρ hρ => (hal x₀ hx₀ ρ hρ).1) (fun ρ hρ => (hal x₀ hx₀ ρ hρ).2)
  have hax0 : al x₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha0; linarith
  have hphne : ∀ x ∈ B, ∀ T ∈ Set.Ici T₁, (s x).phase T ≠ 0 := by
    intro x hx T hT h0
    obtain ⟨ρ, hρ, hρT⟩ := ray_surj he0 hct hT₁def hT₁ hT
    have := (hal x (hBsub hx) _ hρ).1
    rw [hρT, h0, mul_zero, norm_zero] at this
    linarith
  have hclose := uniform_close hBc hK (u := fun x ρ => (ρ : ℂ) ^ p * (s x).phase (invT w₀ (tOf ch.e c ρ)))
    (a := al) (fun x hx ρ hρ => (hal x (hBsub hx) ρ hρ).2) hcontu hx₀B hda.continuousWithinAt
    (ε := m / 2) (by positivity)
  -- the identity of the finite parts
  have hdens : ∀ x t, f.density x ClosedFormDifferential.logarithmicPhaseDerivative (l.at x) (s x) t =
      (s x).value t * cpt x d / (s x).phase t := fun x t => by simp [CurveForm.density, hvelR]
  have hFPeq : ∀ x, (finitePart fun ε : ℝ => ∫ t in T₁..(1 / ε),
      f.density x ClosedFormDifferential.logarithmicPhaseDerivative (l.at x) (s x) t) =
      finitePart fun ε : ℝ => ∫ t in T₁..(1 / ε), (s x).value t * cpt x d / (s x).phase t := by
    intro x
    simp only [hdens]
  set FP : (Fin n → ℝ) → ℂ := fun x => finitePart fun ε : ℝ => ∫ t in T₁..(1 / ε),
    (s x).value t * cpt x d / (s x).phase t with hFP
  have hfin' : ∀ x ∈ B, ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in T₁..(1 / ε), (s x).value t * cpt x d / (s x).phase t) P r L := by
    intro x hx
    obtain ⟨P, r, L, h⟩ := hfin x (hBsub hx)
    refine ⟨P, r, L, ?_⟩
    simp only [hdens] at h
    exact h
  have hev : ∀ᶠ x in 𝓝[B] x₀, FP x = FP x₀ +
      (Complex.log (al x / al x₀) - Complex.log ((s x).phase T₁ / (s x₀).phase T₁)) := by
    filter_upwards [hclose] with x hxcl
    obtain ⟨hxB, hax, hux⟩ := hxcl
    have hrat : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ‖((ρ : ℂ) ^ p * (s x).phase (invT w₀ (tOf ch.e c ρ))) /
        ((ρ : ℂ) ^ p * (s x₀).phase (invT w₀ (tOf ch.e c ρ))) - 1‖ ≤ 1 / 2 := fun ρ hρ =>
      ratio_close hm (hal x₀ hx₀ ρ hρ).1 (hux ρ hρ)
    have hrata : ‖al x / al x₀ - 1‖ ≤ 1 / 2 := ratio_close hm ha0 hax
    have hpow : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ^ p ≠ 0 := fun ρ hρ =>
      pow_ne_zero _ (by exact_mod_cast hρ.1.ne')
    have hxP := hBsub hxB
    have hlim : Tendsto (fun ε : ℝ => (s x).phase (1 / ε) / (s x₀).phase (1 / ε)) (𝓝[>] 0)
        (𝓝 (al x / al x₀)) := by
      have h1 := (tendsto_of_rate (u := fun ρ => (ρ : ℂ) ^ p * (s x).phase (invT w₀ (tOf ch.e c ρ)))
        (a := al x) (K := K) (fun ρ hρ => (hal x hxP ρ hρ).2)).comp (tendsto_tail_radius he0 hc')
      have h2 := (tendsto_of_rate (u := fun ρ => (ρ : ℂ) ^ p * (s x₀).phase (invT w₀ (tOf ch.e c ρ)))
        (a := al x₀) (K := K) (fun ρ hρ => (hal x₀ hx₀ ρ hρ).2)).comp (tendsto_tail_radius he0 hc')
      refine (h1.div h2 hax0).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hc'] with ε hε
      obtain ⟨hρ, hinv⟩ := ray_radius he0 hct hT₁def hT₁ hε
      simp only [Pi.div_apply, Function.comp_apply]
      rw [hinv, mul_div_mul_left _ _ (hpow _ hρ)]
    have hJev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), T₁ ≤ 1 / ε ∧ Set.Icc T₁ (1 / ε) ⊆ Set.Ici T₁ ∧
        Set.Ioo T₁ (1 / ε) ⊆ Set.Ioi T₁ := by
      filter_upwards [Ioo_mem_nhdsGT hc'] with ε hε
      have h1 : T₁ < 1 / ε := by
        rw [lt_div_iff₀ hε.1]
        have := (lt_div_iff₀ hT₁).1 hε.2
        linarith
      exact ⟨h1.le, fun t ht => ht.1, fun t ht => ht.1⟩
    exact fp_log_identity he0 (t1 := T₁) (cut := fun ε => 1 / ε)
      (J := Set.Ici T₁) (Jo := Set.Ioi T₁) (φ := (s x).phase) (φ0 := (s x₀).phase)
      (d := fun t => (s x).value t * cpt x d) (d0 := fun t => (s x₀).value t * cpt x₀ d)
      hJev le_rfl (hphC x hxB) (hphC x₀ hx₀B) ((hvalC x hxB).mul continuousOn_const)
      ((hvalC x₀ hx₀B).mul continuousOn_const)
      (fun T hT => hphD x hxB T (lt_of_lt_of_le hT₁ (le_of_lt hT)))
      (fun T hT => hphD x₀ hx₀B T (lt_of_lt_of_le hT₁ (le_of_lt hT)))
      (hphne x hxB) (hphne x₀ hx₀B)
      (fun T hT => by
        obtain ⟨ρ, hρ, hρT⟩ := ray_surj he0 hct hT₁def hT₁ hT
        have := slit_of_close (hrat ρ hρ)
        rwa [hρT, mul_div_mul_left _ _ (hpow ρ hρ)] at this)
      (slit_of_close hrata) hlim ((hfin' x hxB).choose_spec.choose_spec.choose_spec)
      ((hfin' x₀ hx₀B).choose_spec.choose_spec.choose_spec)
  -- differentiability
  have hdiv : DifferentiableWithinAt ℝ (fun x => al x / al x₀) B x₀ := dwa_div_const hda _
  have hdiv2 : DifferentiableWithinAt ℝ (fun x => (s x).phase T₁ / (s x₀).phase T₁) B x₀ :=
    dwa_div_const hdΨ1 _
  have hΨ0 : (s x₀).phase T₁ ≠ 0 := hphne x₀ hx₀B _ le_rfl
  have hdlog1 : DifferentiableWithinAt ℝ (fun x => Complex.log (al x / al x₀)) B x₀ := by
    have hz : al x₀ / al x₀ ∈ Complex.slitPlane := by rw [div_self hax0]; exact Complex.one_mem_slitPlane
    exact ((Complex.differentiableAt_log hz).restrictScalars ℝ).comp_differentiableWithinAt x₀ hdiv
  have hdlog2 : DifferentiableWithinAt ℝ (fun x => Complex.log ((s x).phase T₁ / (s x₀).phase T₁)) B x₀ := by
    have hz : (s x₀).phase T₁ / (s x₀).phase T₁ ∈ Complex.slitPlane := by
      rw [div_self hΨ0]; exact Complex.one_mem_slitPlane
    exact ((Complex.differentiableAt_log hz).restrictScalars ℝ).comp_differentiableWithinAt x₀ hdiv2
  have hΔ : DifferentiableWithinAt ℝ (fun x => FP x₀ +
      (Complex.log (al x / al x₀) - Complex.log ((s x).phase T₁ / (s x₀).phase T₁))) B x₀ :=
    (hdlog1.sub hdlog2).const_add _
  have hdFP : DifferentiableWithinAt ℝ FP B x₀ := by
    refine hΔ.congr_of_eventuallyEq hev ?_
    show FP x₀ = FP x₀ + (Complex.log (al x₀ / al x₀) - Complex.log ((s x₀).phase T₁ / (s x₀).phase T₁))
    rw [div_self hax0, div_self hΨ0]; simp
  have hfun : (fun x' => finitePart fun ε : ℝ => ∫ t in T₁..(1 / ε),
      f.density x' ClosedFormDifferential.logarithmicPhaseDerivative (l.at x') (s x') t) = FP :=
    funext hFPeq
  rw [hfun]
  exact hdFP.mono_of_mem_nhdsWithin hBmem

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.lead_coeff_gen
#print axioms CatalanCore.Uniform.Decay.Machine.ray_end_log_core
