module

public import CatalanCore.Uniform.Decay.Machine.Period.ChartEndLink
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXRow
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXWeight
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireJet

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 chart end, step B: the rows at a chord end in the chart radius

The chart radius `ρ`, `t = tOf e c ρ = 1 - c ρ^e` (`c = 1 - t₁`), and the pull-back of a function with a known
derivative along the tail. -/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology MeasureTheory intervalIntegral
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential ClosedFormComplexExpr)
open CatalanCore.Uniform.Decay.Machine.Eval

theorem tailRho_tOf {e : ℕ} (he : 0 < e) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    tailRho e c (tOf e c ρ) = ρ := by
  unfold tailRho tOf
  rw [show (1 - (1 - c * ρ ^ e)) / c = ρ ^ e by field_simp; ring]
  exact Real.pow_rpow_inv_natCast hρ.le he.ne'

theorem tOf_tailRho {e : ℕ} (he : 0 < e) {c t : ℝ} (hc : 0 < c) (ht : t ≤ 1) :
    tOf e c (tailRho e c t) = t := by
  unfold tOf tailRho
  have h0 : 0 ≤ (1 - t) / c := div_nonneg (by linarith) hc.le
  rw [Real.rpow_inv_natCast_pow h0 he.ne']
  field_simp
  ring

/-- `dρ/dt · dt/dρ = 1` along the chart radius. -/
theorem tailRhoD_mul_tOf_deriv {e : ℕ} (he : 0 < e) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    tailRhoD e c (tOf e c ρ) * (-(c * e * ρ ^ (e - 1))) = 1 := by
  have hlt : tOf e c ρ < 1 := by
    have : 0 < c * ρ ^ e := mul_pos hc (pow_pos hρ e)
    unfold tOf; linarith
  have h1 := (tailRho_hasDerivAt he hc hlt).scomp ρ (hasDerivAt_tOf e c ρ)
  have h2 : HasDerivAt (fun ρ' => tailRho e c (tOf e c ρ')) 1 ρ := by
    refine (hasDerivAt_id ρ).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact tailRho_tOf he hc hr
  have := h1.unique h2
  simpa [smul_eq_mul, mul_comm] using this

/-- Pull a function with a known derivative along the tail back to the chart radius. -/
theorem chord_pull_ode {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {Φ h G : ℝ → ℂ}
    (hΦc : ContinuousOn Φ (Set.Ico t₁ 1)) (hΦd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt Φ (h t) t)
    (hh : ∀ t ∈ Set.Ico t₁ 1, h t = (tailRhoD e c t : ℂ) * G (tailRho e c t)) :
    ContinuousOn (fun ρ => Φ (tOf e c ρ)) (Set.Ioc 0 1) ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ => Φ (tOf e c ρ)) (G ρ) ρ) ∧
      Φ (tOf e c 1) = Φ t₁ := by
  have hT1 : tOf e c 1 = t₁ := by unfold tOf; rw [hct]; ring
  refine ⟨?_, ?_, by rw [hT1]⟩
  · refine hΦc.comp (tOf_continuous e c).continuousOn (fun ρ hρ => ?_)
    have := tOf_mem (e := e) hc hρ
    have h1c : 1 - c = t₁ := by rw [hct]; ring
    rw [h1c] at this
    exact this
  · intro ρ hρ
    have hmem : tOf e c ρ ∈ Set.Ioo t₁ 1 := by
      have h1 : 0 < c * ρ ^ e := mul_pos hc (pow_pos hρ.1 e)
      have h2 : ρ ^ e < 1 := pow_lt_one₀ hρ.1.le hρ.2 he.ne'
      unfold tOf
      constructor <;> nlinarith
    have hd := (hΦd _ hmem).scomp ρ (hasDerivAt_tOf e c ρ)
    have hmem' : tOf e c ρ ∈ Set.Ico t₁ 1 := ⟨hmem.1.le, hmem.2⟩
    rw [hh _ hmem', tailRho_tOf he hc hρ.1] at hd
    refine hd.congr_deriv ?_
    have := tailRhoD_mul_tOf_deriv he hc hρ.1
    have h3 : ((tailRhoD e c (tOf e c ρ) : ℝ) : ℂ) * ((-(c * e * ρ ^ (e - 1)) : ℝ) : ℂ) = 1 := by
      exact_mod_cast this
    calc ((-(c * (e : ℝ) * ρ ^ (e - 1)) : ℝ) : ℂ) * (((tailRhoD e c (tOf e c ρ) : ℝ) : ℂ) * G ρ)
        = (((tailRhoD e c (tOf e c ρ) : ℝ) : ℂ) * ((-(c * e * ρ ^ (e - 1)) : ℝ) : ℂ)) * G ρ := by ring
      _ = G ρ := by rw [h3]; ring

/-- The `F' dz` row at a chord end, one parameter: the finite part of `∫_{t₁}^{1-ε} V · vel` in terms of the
Laurent family of the second differential. -/
theorem row0_finitePart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F G : CircleFam E) {x : E}
    (hx : x ∈ F.C) (hxG : x ∈ G.C) {e q : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁)
    {V h : ℝ → ℂ} (hVc : ContinuousOn V (Set.Ico t₁ 1)) (hVd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt V (h t) t)
    (hh : ∀ t ∈ Set.Ico t₁ 1, h t = (tailRhoD e c t : ℂ) * lauG q (F.body x) (F.τs x) (tailRho e c t))
    {vel w S : ℂ} (hw : w = -vel * (c : ℂ))
    (hG : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (e : ℤ) =
      S * lauG q (G.body x) (G.τs x) ρ)
    (hfin : ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE e (fun ε : ℝ => ∫ t in t₁..(1 - ε), V t * vel) P r L) :
    finitePart (fun ε : ℝ => ∫ t in t₁..(1 - ε), V t * vel) =
      -(V t₁ * w + w * cumC F q 0 x (-(e : ℤ)) - w * S * cumC G q 0 x 0) +
        (-(w * S * cumD G q x 0) / (e : ℂ)) * (Real.log c : ℂ) := by
  obtain ⟨hvc, hvd, hv1⟩ := chord_pull_ode he hc hct hVc hVd hh
  have hs : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨cc, dd, hExp, hc0, hd0, -, -⟩ := row0_exp F G hx hxG q q hs S w (V t₁) hvc hvd
    (by rw [hv1]) hG
  set g' : ℝ → ℂ := fun ρ => V (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) with hg'
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hg'c : ContinuousOn g' (Set.Ioc 0 1) :=
    hvc.mul (continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ =>
      Or.inl (hρc ρ hρ)))
  have hGt : ∀ t ∈ Set.Ico t₁ 1, V t * vel = (tailRhoD e c t : ℂ) * g' (tailRho e c t) := by
    intro t ht
    have hρ := tailRho_mem he hc hct ht.1 ht.2
    set ρ := tailRho e c t with hρdef
    have h1 : tOf e c ρ = t := tOf_tailRho he hc ht.2.le
    have h3 := tailRhoD_mul_tOf_deriv he hc hρ.1
    rw [h1] at h3
    have h3c : (tailRhoD e c t : ℂ) * (-(c : ℂ) * (e : ℂ) * (ρ : ℂ) ^ (e - 1)) = 1 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) h3
      push_cast at this
      linear_combination this
    have hz : ((e : ℤ) - 1) = ((e - 1 : ℕ) : ℤ) := by omega
    simp only [hg', h1, hz, zpow_natCast, Int.cast_natCast, hw]
    linear_combination (-(V t * vel)) * h3c
  have hI : ∀ ε : ℝ, 0 < ε → ε < c → (∫ t in t₁..(1 - ε), V t * vel) =
      (-1 : ℂ) * (∫ ρ in ((ε / c) ^ ((e : ℝ)⁻¹))..1, g' ρ) := by
    intro ε hε0 hεc
    rw [tail_cov he hc hct hg'c hGt hε0 hεc]
    ring
  have hExp' := exp_smul hExp (-1)
  obtain ⟨Q, hQ⟩ := exp_hasFinitePartLogE hExp' le_rfl he hc (I := fun ε : ℝ => ∫ t in t₁..(1 - ε), V t * vel)
    (fun ε h0 h1 => hI ε h0 h1)
  obtain ⟨P, r, L, hPL⟩ := hfin
  have hU := (hasFinitePartLogE_unique he hQ (hasFinitePartE_iff_logE.1 hPL)).1
  rw [finitePart_eqE he hPL, ← hU, hc0, hd0]
  have hz0 : (-(e : ℤ)).toNat = 0 := by omega
  rw [hz0]
  ring

set_option maxHeartbeats 3200000 in
/-- The chord end, differential `F' dz`: the finite part of the tail integral is differentiable in the parameters
within the box. -/
theorem chord_end_phaseDerivative {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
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
    (hfin : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        f.density x ClosedFormDifferential.phaseDerivative (l.at x) (s x) t) P r L)
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x' ClosedFormDifferential.phaseDerivative (l.at x') (s x') t) (ParamDiff.pbox b) x₀ := by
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
  -- the weight family `ζ^e`
  let G : CircleFam (Fin n → ℝ) := F.mulPoly (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) ch.e 1
    (fun x _ => hasFDerivWithinAt_const (0 : ℂ) x F.C) (fun x _ => hasFDerivWithinAt_const (1 : ℂ) x F.C)
    continuousOn_const continuousOn_const
  have hGC : G.C = F.C := rfl
  have hGτ : G.τs = F.τs := rfl
  have hGbody : ∀ x, G.body x = fun ζ => F.body x ζ * ((0 : ℂ) + 1 * ζ ^ ch.e) ^ 1 := fun x => rfl
  set Lrow : (Fin n → ℝ) → ℂ := fun x =>
    -((s x).value tail.t₁ * (cpt x ch.kap * F.τs x ^ ch.e) +
      (cpt x ch.kap * F.τs x ^ ch.e) * cumC F q 0 x (-(ch.e : ℤ)) - cpt x ch.kap * cumC G q 0 x 0) +
      (-(cpt x ch.kap * cumD G q x 0)) * (((ch.e : ℂ))⁻¹ * (Real.log c : ℂ)) with hLrow
  have hEq : ∀ x ∈ B, (finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x ClosedFormDifferential.phaseDerivative (l.at x) (s x) t) = Lrow x := by
    intro x hx
    have hxP := hBsub hx
    have hxF : x ∈ F.C := by rw [hFC]; exact hx
    have hxG : x ∈ G.C := by rw [hGC]; exact hxF
    have hτ0 : F.τs x ≠ 0 := F.hτ0 x hxF
    have hvalD : ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1, HasDerivAt (s x).value
        (f.secondDerivative.value x ((l.at x).point t) ((s x).y t) * (l.at x).velocity) t := fun t ht =>
      (hadm x hxP).2.2.1 t (by rw [hint]; exact ⟨h0t t ht.1.le, ht.2⟩)
    have hvalC : ContinuousOn (s x).value (Set.Ico (tail.t₁ : ℝ) 1) := by
      intro t ht
      have : HasDerivAt (s x).value (f.secondDerivative.value x ((l.at x).point t) ((s x).y t) *
          (l.at x).velocity) t := (hadm x hxP).2.2.1 t (by rw [hint]; exact ⟨h0t t ht.1, ht.2⟩)
      exact this.continuousAt.continuousWithinAt
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hw : cpt x ch.kap * F.τs x ^ ch.e = -(l.at x).velocity * (c : ℂ) := by
      rw [hvel x hx]
      field_simp
    have hGid : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (ch.e : ℤ) =
        ((F.τs x ^ ch.e)⁻¹) * lauG q (G.body x) (G.τs x) ρ := by
      intro ρ hρ
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
      simp only [lauG, hGbody, hGτ, zpow_natCast]
      field_simp
      ring
    have hres := row0_finitePart F G hxF hxG he0 hc hct (V := (s x).value)
      (h := fun t => f.secondDerivative.value x ((l.at x).point t) ((s x).y t) * (l.at x).velocity)
      hvalC hvalD (hid x hx) (vel := (l.at x).velocity) (w := cpt x ch.kap * F.τs x ^ ch.e)
      (S := ((F.τs x) ^ ch.e)⁻¹) hw hGid (hfin x hxP)
    have hwS : cpt x ch.kap * F.τs x ^ ch.e * ((F.τs x) ^ ch.e)⁻¹ = cpt x ch.kap := by
      field_simp
    rw [hwS] at hres
    show finitePart (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε), (s x).value t * (l.at x).velocity) = _
    rw [hres]
    simp only [hLrow]
    ring
  -- differentiability of `Lrow` within `B`
  have hF0 : x₀ ∈ F.C := by rw [hFC]; exact hx₀B
  have hG0 : x₀ ∈ G.C := by rw [hGC]; exact hF0
  have hdV : DifferentiableWithinAt ℝ (fun x => (s x).value (tail.t₁ : ℝ)) B x₀ :=
    (hut x₀ hx₀).mono hBsub
  have hdκ : DifferentiableWithinAt ℝ (fun x => cpt x ch.kap) B x₀ :=
    ((ParamDiff.contDiff_cpt ch.kap).differentiable one_ne_zero x₀).differentiableWithinAt
  have hdτ : DifferentiableWithinAt ℝ F.τs B x₀ := by
    have := (F.hτF x₀ hF0).differentiableWithinAt
    rwa [hFC] at this
  have hdC : ∀ m : ℤ, DifferentiableWithinAt ℝ (fun y => cumC F q 0 y m) B x₀ := fun m => by
    have := cumC_differentiableWithinAt F q 0 hF0 m
    rwa [hFC] at this
  have hdCG : ∀ m : ℤ, DifferentiableWithinAt ℝ (fun y => cumC G q 0 y m) B x₀ := fun m => by
    have := cumC_differentiableWithinAt G q 0 hG0 m
    rwa [hGC, hFC] at this
  have hdDG : ∀ m : ℤ, DifferentiableWithinAt ℝ (fun y => cumD G q y m) B x₀ := fun m => by
    have := cumD_differentiableWithinAt G q hG0 m
    rwa [hGC, hFC] at this
  have hdL : DifferentiableWithinAt ℝ Lrow B x₀ := by
    simp only [hLrow]
    have hw : DifferentiableWithinAt ℝ (fun x => cpt x ch.kap * F.τs x ^ ch.e) B x₀ := hdκ.mul (hdτ.pow _)
    exact (((hdV.mul hw).add (hw.mul (hdC _))).sub (hdκ.mul (hdCG _))).neg.add
      ((hdκ.mul (hdDG _)).neg.mul_const _)
  have hdL' : DifferentiableWithinAt ℝ Lrow (ParamDiff.pbox b) x₀ := hdL.mono_of_mem_nhdsWithin hBmem
  refine hdL'.congr_of_eventuallyEq ?_ (hEq x₀ hx₀B)
  filter_upwards [hBmem] with x hx using hEq x hx

/-- The moments `z^k F' dz` at a chord end, one parameter. -/
theorem rowk_finitePart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : CircleFam E)
    (G : ℕ → CircleFam E) {x : E} {e q k : ℕ} (hx : x ∈ F.C) (hxG : ∀ i, i < k + 1 → x ∈ (G (i + 1)).C)
    (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) (SS : ℕ → ℂ)
    (hGi : ∀ i, i < k + 1 → ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * (e : ℤ)) =
        SS (i + 1) * lauG q ((G (i + 1)).body x) ((G (i + 1)).τs x) ρ)
    {V h P : ℝ → ℂ} (hVc : ContinuousOn V (Set.Ico t₁ 1)) (hVd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt V (h t) t)
    (hh : ∀ t ∈ Set.Ico t₁ 1, h t = (tailRhoD e c t : ℂ) * lauG q (F.body x) (F.τs x) (tailRho e c t))
    {vel w a₀ : ℂ} (hw : w = -vel * (c : ℂ))
    (hP : ∀ t ∈ Set.Ico t₁ 1, P t = a₀ + w * ((tailRho e c t : ℝ) : ℂ) ^ (e : ℤ))
    (hfin : ∃ (Pp : Polynomial ℂ) (r L : ℂ), HasFinitePartE e
      (fun ε : ℝ => ∫ t in t₁..(1 - ε), P t ^ k * (V t * vel)) Pp r L) :
    finitePart (fun ε : ℝ => ∫ t in t₁..(1 - ε), P t ^ k * (V t * vel)) =
      -(V t₁ * (((a₀ + w) ^ (k + 1) - a₀ ^ (k + 1)) / ((k : ℂ) + 1)) +
        ∑ i ∈ Finset.range (k + 1), (w ^ (i + 1) * a₀ ^ (k - i) * (((k + 1).choose (i + 1) : ℕ) : ℂ) / ((k : ℂ) + 1)) *
          (cumC F q ((k + 1) * (-(e : ℤ)).toNat) x (-(((i + 1 : ℕ) : ℤ) * (e : ℤ))) -
            SS (i + 1) * cumC (G (i + 1)) q 0 x 0)) +
      ((-∑ i ∈ Finset.range (k + 1), (w ^ (i + 1) * a₀ ^ (k - i) * (((k + 1).choose (i + 1) : ℕ) : ℂ) /
        ((k : ℂ) + 1)) * (SS (i + 1) * cumD (G (i + 1)) q x 0)) / (e : ℂ)) * (Real.log c : ℂ) := by
  obtain ⟨hvc, hvd, hv1⟩ := chord_pull_ode he hc hct hVc hVd hh
  have hs : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨cc, dd, hExp, hc0, hd0⟩ := rowk_exp F hx q hs k G (fun _ => q) SS hxG hGi a₀ w (V t₁) hvc hvd
    (by rw [hv1])
  set g' : ℝ → ℂ := fun ρ => (a₀ + w * (ρ : ℂ) ^ (e : ℤ)) ^ k * V (tOf e c ρ) *
    (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) with hg'
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hzc : ContinuousOn (fun ρ : ℝ => a₀ + w * (ρ : ℂ) ^ (e : ℤ)) (Set.Ioc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ => Or.inl (hρc ρ hρ)))
  have hg'c : ContinuousOn g' (Set.Ioc 0 1) :=
    ((hzc.pow k).mul hvc).mul (continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _
      fun ρ hρ => Or.inl (hρc ρ hρ)))
  have hGt : ∀ t ∈ Set.Ico t₁ 1, P t ^ k * (V t * vel) = (tailRhoD e c t : ℂ) * g' (tailRho e c t) := by
    intro t ht
    have hρ := tailRho_mem he hc hct ht.1 ht.2
    set ρ := tailRho e c t with hρdef
    have h1 : tOf e c ρ = t := tOf_tailRho he hc ht.2.le
    have h3 := tailRhoD_mul_tOf_deriv he hc hρ.1
    rw [h1] at h3
    have h3c : (tailRhoD e c t : ℂ) * (-(c : ℂ) * (e : ℂ) * (ρ : ℂ) ^ (e - 1)) = 1 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) h3
      push_cast at this
      linear_combination this
    have hz : ((e : ℤ) - 1) = ((e - 1 : ℕ) : ℤ) := by omega
    have hP' := hP t ht
    simp only [hg', h1, hz, zpow_natCast, Int.cast_natCast, hw] at hP' ⊢
    rw [hP']
    linear_combination (-((a₀ + -vel * (c : ℂ) * (ρ : ℂ) ^ e) ^ k * (V t * vel))) * h3c
  have hI : ∀ ε : ℝ, 0 < ε → ε < c → (∫ t in t₁..(1 - ε), P t ^ k * (V t * vel)) =
      (-1 : ℂ) * (∫ ρ in ((ε / c) ^ ((e : ℝ)⁻¹))..1, g' ρ) := by
    intro ε hε0 hεc
    rw [tail_cov he hc hct hg'c hGt hε0 hεc]
    ring
  have hExp' := exp_smul hExp (-1)
  obtain ⟨Q, hQ⟩ := exp_hasFinitePartLogE hExp' le_rfl he hc
    (I := fun ε : ℝ => ∫ t in t₁..(1 - ε), P t ^ k * (V t * vel)) (fun ε h0 h1 => hI ε h0 h1)
  obtain ⟨Pp, r, L, hPL⟩ := hfin
  have hU := (hasFinitePartLogE_unique he hQ (hasFinitePartE_iff_logE.1 hPL)).1
  rw [finitePart_eqE he hPL, ← hU, hc0, hd0]
  ring

/-- The pull-back of a density `W t · vel` to the chart radius (the same identity for every `W`). -/
theorem chord_pull_density {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {vel w : ℂ}
    (hw : w = -vel * (c : ℂ)) (W : ℝ → ℂ) :
    ∀ t ∈ Set.Ico t₁ 1, W t * vel = (tailRhoD e c t : ℂ) *
      (W (tOf e c (tailRho e c t)) * (w * ((e : ℤ) : ℂ) * ((tailRho e c t : ℝ) : ℂ) ^ ((e : ℤ) - 1))) := by
  intro t ht
  have hρ := tailRho_mem he hc hct ht.1 ht.2
  set ρ := tailRho e c t with hρdef
  have h1 : tOf e c ρ = t := tOf_tailRho he hc ht.2.le
  have h3 := tailRhoD_mul_tOf_deriv he hc hρ.1
  rw [h1] at h3
  have h3c : (tailRhoD e c t : ℂ) * (-(c : ℂ) * (e : ℂ) * (ρ : ℂ) ^ (e - 1)) = 1 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h3
    push_cast at this
    linear_combination this
  have hz : ((e : ℤ) - 1) = ((e - 1 : ℕ) : ℤ) := by omega
  simp only [h1, hz, zpow_natCast, Int.cast_natCast, hw]
  linear_combination (-(W t * vel)) * h3c

/-- The `F dz` row at a chord end, one parameter. -/
theorem rowF_finitePart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : CircleFam E)
    (G : ℕ → CircleFam E) {x : E} {e q : ℕ} (hx : x ∈ F.C) (hxG : ∀ i, i < 1 + 1 → x ∈ (G (i + 1)).C)
    (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) (SS : ℕ → ℂ)
    (hGi : ∀ i, i < 1 + 1 → ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * (e : ℤ)) =
        SS (i + 1) * lauG q ((G (i + 1)).body x) ((G (i + 1)).τs x) ρ)
    {V h Φ : ℝ → ℂ} (hVc : ContinuousOn V (Set.Ico t₁ 1)) (hVd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt V (h t) t)
    (hh : ∀ t ∈ Set.Ico t₁ 1, h t = (tailRhoD e c t : ℂ) * lauG q (F.body x) (F.τs x) (tailRho e c t))
    (hΦc : ContinuousOn Φ (Set.Ico t₁ 1)) {vel w a₀ : ℂ}
    (hΦd : ∀ t ∈ Set.Ioo t₁ 1, HasDerivAt Φ (V t * vel) t) (hw : w = -vel * (c : ℂ))
    (hfin : ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE e
      (fun ε : ℝ => ∫ t in t₁..(1 - ε), Φ t * vel) P r L) :
    ∃ A0 Am D0 A1 D1 : ℂ,
      A0 = V t₁ * w + w * cumC F q (-(e : ℤ)).toNat x (-(e : ℤ)) - w * SS (0 + 1) * cumC (G (0 + 1)) q 0 x 0 ∧
      Am = w * cumC F q (-(e : ℤ)).toNat x (-(e : ℤ) - (e : ℤ)) - w * SS (0 + 1) * cumC (G (0 + 1)) q 0 x (-(e : ℤ)) ∧
      D0 = -(w * SS (0 + 1) * cumD (G (0 + 1)) q x 0) ∧
      A1 = V t₁ * (((a₀ + w) ^ (1 + 1) - a₀ ^ (1 + 1)) / (((1 : ℕ) : ℂ) + 1)) +
        ∑ i ∈ Finset.range (1 + 1), (w ^ (i + 1) * a₀ ^ (1 - i) * (((1 + 1).choose (i + 1) : ℕ) : ℂ) /
          (((1 : ℕ) : ℂ) + 1)) * (cumC F q ((1 + 1) * (-(e : ℤ)).toNat) x (-(((i + 1 : ℕ) : ℤ) * (e : ℤ))) -
            SS (i + 1) * cumC (G (i + 1)) q 0 x 0) ∧
      D1 = -∑ i ∈ Finset.range (1 + 1), (w ^ (i + 1) * a₀ ^ (1 - i) * (((1 + 1).choose (i + 1) : ℕ) : ℂ) /
        (((1 : ℕ) : ℂ) + 1)) * (SS (i + 1) * cumD (G (i + 1)) q x 0) ∧
      finitePart (fun ε : ℝ => ∫ t in t₁..(1 - ε), Φ t * vel) =
        -(Φ t₁ * w + a₀ * A0 + w * Am - A1) + ((a₀ * D0 - D1) / (e : ℂ)) * (Real.log c : ℂ) := by
  classical
  obtain ⟨hvc, hvd, hv1⟩ := chord_pull_ode he hc hct hVc hVd hh
  have hs : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  set g' : ℝ → ℂ := fun ρ => V (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) with hg'
  obtain ⟨hφc, hφd, hφ1⟩ := chord_pull_ode he hc hct hΦc hΦd (G := g') (fun t ht => by
    exact chord_pull_density he hc hct hw V t ht)
  obtain ⟨c0, d0, h0, hc00, hd00, hcm, hdm⟩ := row0_exp F (G (0 + 1)) hx (hxG 0 (by omega)) q q hs (SS (0 + 1)) w
    (V t₁) hvc hvd (by rw [hv1]) (fun ρ hρ => by simpa using hGi 0 (by omega) ρ hρ)
  obtain ⟨c1, d1, h1, hc10, hd10⟩ := rowk_exp F hx q hs 1 G (fun _ => q) SS hxG hGi a₀ w (V t₁) hvc hvd
    (by rw [hv1])
  obtain ⟨cF, dF, hF, hcF, hdF⟩ := rowF_exp h0 h1 (s := (e : ℤ)) (by exact_mod_cast he) a₀ w (Φ t₁)
  -- the exact form of `J_F`
  have hρc : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1, (ρ : ℂ) ≠ 0 := fun ρ hρ => by exact_mod_cast hρ.1.ne'
  have hzc : ContinuousOn (fun ρ : ℝ => a₀ + w * (ρ : ℂ) ^ (e : ℤ)) (Set.Ioc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ => Or.inl (hρc ρ hρ)))
  have hUpc : ContinuousOn (fun ρ : ℝ => w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) (Set.Ioc 0 1) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ _ fun ρ hρ => Or.inl (hρc ρ hρ))
  have hg'c : ContinuousOn g' (Set.Ioc 0 1) := hvc.mul hUpc
  have hU : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun ρ : ℝ => a₀ + w * (ρ : ℂ) ^ (e : ℤ))
      (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) ρ := by
    intro ρ hρ
    have h := ((((hasDerivAt_zpow (e : ℤ) (ρ : ℂ) (Or.inl (hρc ρ ⟨hρ.1, hρ.2.le⟩))).comp_ofReal).const_mul w).const_add a₀)
    convert h using 1
    ring
  have hJF : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∫ ρ in δ..1, Φ (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1))) =
        (Φ t₁ * w) * (δ : ℂ) ^ (0 : ℤ) + (-(Φ t₁ * w)) * (δ : ℂ) ^ (e : ℤ) +
          a₀ * (∫ ρ in δ..1, V (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1))) +
          w * ((δ : ℂ) ^ (e : ℤ) * ∫ ρ in δ..1, V (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1))) +
          (-1) * ∫ ρ in δ..1, (a₀ + w * (ρ : ℂ) ^ (e : ℤ)) ^ 1 * V (tOf e c ρ) *
            (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) := by
    intro δ hδ hδ1
    have h1 := row_ident hδ hδ1 hφc hφd hg'c hzc hU hUpc
    rw [h1, hφ1]
    have hJ1 : ∫ ρ in δ..1, g' ρ * (a₀ + w * (ρ : ℂ) ^ (e : ℤ)) =
        ∫ ρ in δ..1, (a₀ + w * (ρ : ℂ) ^ (e : ℤ)) ^ 1 * V (tOf e c ρ) *
          (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1)) := by
      refine intervalIntegral.integral_congr (fun ρ _ => ?_)
      simp only [hg']
      ring
    rw [hJ1]
    simp only [Complex.ofReal_one, one_zpow, zpow_zero, hg']
    ring
  have hFexp : Exp (fun δ => ∫ ρ in δ..1, Φ (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1))) cF dF 1 :=
    exp_congr (fun δ hδ hδ1 => (hJF δ hδ hδ1).symm) (fun m => rfl) (fun m => rfl) hF
  have hGt : ∀ t ∈ Set.Ico t₁ 1, Φ t * vel = (tailRhoD e c t : ℂ) *
      (fun ρ => Φ (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1))) (tailRho e c t) :=
    chord_pull_density he hc hct hw Φ
  have hgc : ContinuousOn (fun ρ => Φ (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1))) (Set.Ioc 0 1) :=
    hφc.mul hUpc
  have hI : ∀ ε : ℝ, 0 < ε → ε < c → (∫ t in t₁..(1 - ε), Φ t * vel) =
      -(∫ ρ in ((ε / c) ^ ((e : ℝ)⁻¹))..1, Φ (tOf e c ρ) * (w * ((e : ℤ) : ℂ) * (ρ : ℂ) ^ ((e : ℤ) - 1))) :=
    fun ε hε0 hεc => tail_cov he hc hct hgc hGt hε0 hεc
  have hfp := finitePart_of_exp he hc hFexp hI hfin
  refine ⟨c0 0, c0 (-(e : ℤ)), d0 0, c1 0, d1 0, hc00, hcm, hd00, hc10, hd10, ?_⟩
  rw [hfp, hcF, hdF, hdm, hd00]
  ring

theorem dwa_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {x : E} {f : E → ℂ}
    (h : DifferentiableWithinAt ℝ f C x) (d : ℂ) : DifferentiableWithinAt ℝ (fun y => f y / d) C x := by
  simpa [div_eq_mul_inv] using h.mul_const d⁻¹

theorem tailRho_pow {e : ℕ} (he : 0 < e) {c t : ℝ} (hc : 0 < c) (ht : t ≤ 1) :
    (tailRho e c t) ^ e = (1 - t) / c :=
  Real.rpow_inv_natCast_pow (div_nonneg (by linarith) hc.le) he.ne'

set_option maxHeartbeats 3200000 in
/-- The chord end, differential `z^k F' dz`. -/
theorem chord_end_moment {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (k : ℕ)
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
    (hfin : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        f.density x (ClosedFormDifferential.phaseDerivativeMoment k) (l.at x) (s x) t) P r L)
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x' (ClosedFormDifferential.phaseDerivativeMoment k) (l.at x') (s x') t)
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
  let G : ℕ → CircleFam (Fin n → ℝ) := fun m => F.mulPoly (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) ch.e m (fun x _ => hasFDerivWithinAt_const (0 : ℂ) x F.C)
    (fun x _ => hasFDerivWithinAt_const (1 : ℂ) x F.C) continuousOn_const continuousOn_const
  have hGC : ∀ m, (G m).C = F.C := fun m => rfl
  have hGτ : ∀ m, (G m).τs = F.τs := fun m => rfl
  have hGbody : ∀ m x, (G m).body x = fun ζ => F.body x ζ * ((0 : ℂ) + 1 * ζ ^ ch.e) ^ m := fun m x => rfl
  set SS : (Fin n → ℝ) → ℕ → ℂ := fun x m => (((F.τs x) ^ ch.e) ^ m)⁻¹ with hSS
  set Lrow : (Fin n → ℝ) → ℂ := fun x =>
    -((s x).value tail.t₁ * (((cpt x ch.a + cpt x ch.kap * F.τs x ^ ch.e) ^ (k + 1) - (cpt x ch.a) ^ (k + 1)) /
        ((k : ℂ) + 1)) +
      ∑ i ∈ Finset.range (k + 1), ((cpt x ch.kap * F.τs x ^ ch.e) ^ (i + 1) * (cpt x ch.a) ^ (k - i) *
          (((k + 1).choose (i + 1) : ℕ) : ℂ) / ((k : ℂ) + 1)) *
        (cumC F q ((k + 1) * (-(ch.e : ℤ)).toNat) x (-(((i + 1 : ℕ) : ℤ) * (ch.e : ℤ))) -
          SS x (i + 1) * cumC (G (i + 1)) q 0 x 0)) +
      ((-∑ i ∈ Finset.range (k + 1), ((cpt x ch.kap * F.τs x ^ ch.e) ^ (i + 1) * (cpt x ch.a) ^ (k - i) *
          (((k + 1).choose (i + 1) : ℕ) : ℂ) / ((k : ℂ) + 1)) * (SS x (i + 1) * cumD (G (i + 1)) q x 0)) /
        (ch.e : ℂ)) * (Real.log c : ℂ) with hLrow
  have hEq : ∀ x ∈ B, (finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x (ClosedFormDifferential.phaseDerivativeMoment k) (l.at x) (s x) t) = Lrow x := by
    intro x hx
    have hxP := hBsub hx
    have hxF : x ∈ F.C := by rw [hFC]; exact hx
    have hxG : ∀ i, i < k + 1 → x ∈ (G (i + 1)).C := fun i _ => by rw [hGC]; exact hxF
    have hτ0 : F.τs x ≠ 0 := F.hτ0 x hxF
    have hvalD : ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1, HasDerivAt (s x).value
        (f.secondDerivative.value x ((l.at x).point t) ((s x).y t) * (l.at x).velocity) t := fun t ht =>
      (hadm x hxP).2.2.1 t (by rw [hint]; exact ⟨h0t t ht.1.le, ht.2⟩)
    have hvalC : ContinuousOn (s x).value (Set.Ico (tail.t₁ : ℝ) 1) := by
      intro t ht
      have : HasDerivAt (s x).value (f.secondDerivative.value x ((l.at x).point t) ((s x).y t) *
          (l.at x).velocity) t := (hadm x hxP).2.2.1 t (by rw [hint]; exact ⟨h0t t ht.1, ht.2⟩)
      exact this.continuousAt.continuousWithinAt
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hw : cpt x ch.kap * F.τs x ^ ch.e = -(l.at x).velocity * (c : ℂ) := by
      rw [hvel x hx]
      field_simp
    have hGi : ∀ i, i < k + 1 → ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
        lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * (ch.e : ℤ)) =
          SS x (i + 1) * lauG q ((G (i + 1)).body x) ((G (i + 1)).τs x) ρ := by
      intro i _ ρ hρ
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
      have hz : (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * (ch.e : ℤ)) = ((ρ : ℂ) ^ ch.e) ^ (i + 1) := by
        rw [← Nat.cast_mul, zpow_natCast, mul_comm, pow_mul]
      rw [hz]
      simp only [lauG, hGbody, hGτ, hSS]
      field_simp
      ring
    have hP : ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1, (l.at x).point t =
        cpt x ch.a + cpt x ch.kap * F.τs x ^ ch.e * ((tailRho ch.e c t : ℝ) : ℂ) ^ (ch.e : ℤ) := by
      intro t ht
      rw [hpt x hx t, zpow_natCast, ← Complex.ofReal_pow, tailRho_pow he0 hc ht.2.le]
    have hres := rowk_finitePart F G (x := x) (e := ch.e) (q := q) (k := k) hxF hxG he0 hc hct (SS x) hGi
      (V := (s x).value) (h := fun t => f.secondDerivative.value x ((l.at x).point t) ((s x).y t) *
        (l.at x).velocity) (P := (l.at x).point) hvalC hvalD (hid x hx) (vel := (l.at x).velocity)
      (w := cpt x ch.kap * F.τs x ^ ch.e) (a₀ := cpt x ch.a) hw hP (hfin x hxP)
    exact hres
  -- differentiability of `Lrow` within `B`
  have hF0 : x₀ ∈ F.C := by rw [hFC]; exact hx₀B
  have hG0 : ∀ m, x₀ ∈ (G m).C := fun m => by rw [hGC]; exact hF0
  have hdV : DifferentiableWithinAt ℝ (fun x => (s x).value (tail.t₁ : ℝ)) B x₀ := (hut x₀ hx₀).mono hBsub
  have hdκ : DifferentiableWithinAt ℝ (fun x => cpt x ch.kap) B x₀ :=
    ((ParamDiff.contDiff_cpt ch.kap).differentiable one_ne_zero x₀).differentiableWithinAt
  have hda : DifferentiableWithinAt ℝ (fun x => cpt x ch.a) B x₀ :=
    ((ParamDiff.contDiff_cpt ch.a).differentiable one_ne_zero x₀).differentiableWithinAt
  have hdτ : DifferentiableWithinAt ℝ F.τs B x₀ := by
    have := (F.hτF x₀ hF0).differentiableWithinAt
    rwa [hFC] at this
  have hw : DifferentiableWithinAt ℝ (fun x => cpt x ch.kap * F.τs x ^ ch.e) B x₀ := hdκ.mul (hdτ.pow _)
  have hdSS : ∀ m : ℕ, DifferentiableWithinAt ℝ (fun x => SS x m) B x₀ := fun m =>
    ((hdτ.pow ch.e).pow m).inv (pow_ne_zero _ (pow_ne_zero _ (F.hτ0 x₀ hF0)))
  have hdC : ∀ (N : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC F q N y m) B x₀ := fun N m => by
    have := cumC_differentiableWithinAt F q N hF0 m
    rwa [hFC] at this
  have hdCG : ∀ (j : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC (G j) q 0 y m) B x₀ := fun j m => by
    have := cumC_differentiableWithinAt (G j) q 0 (hG0 j) m
    rwa [hGC, hFC] at this
  have hdDG : ∀ (j : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumD (G j) q y m) B x₀ := fun j m => by
    have := cumD_differentiableWithinAt (G j) q (hG0 j) m
    rwa [hGC, hFC] at this
  have hu : ∀ i : ℕ, DifferentiableWithinAt ℝ (fun x => (cpt x ch.kap * F.τs x ^ ch.e) ^ (i + 1) *
      (cpt x ch.a) ^ (k - i) * (((k + 1).choose (i + 1) : ℕ) : ℂ) / ((k : ℂ) + 1)) B x₀ := fun i =>
    dwa_div_const (((hw.pow _).mul (hda.pow _)).mul_const _) _
  have hdL : DifferentiableWithinAt ℝ Lrow B x₀ := by
    simp only [hLrow]
    refine DifferentiableWithinAt.add ?_ ?_
    · refine DifferentiableWithinAt.neg (DifferentiableWithinAt.add ?_ ?_)
      · exact hdV.mul (dwa_div_const (((hda.add hw).pow _).sub (hda.pow _)) _)
      · exact DifferentiableWithinAt.fun_sum fun i _ =>
          (hu i).mul ((hdC _ _).sub ((hdSS _).mul (hdCG _ _)))
    · exact (dwa_div_const (DifferentiableWithinAt.fun_sum fun i _ =>
        ((hu i).mul ((hdSS _).mul (hdDG _ _)))).neg _).mul_const _
  have hdL' : DifferentiableWithinAt ℝ Lrow (ParamDiff.pbox b) x₀ := hdL.mono_of_mem_nhdsWithin hBmem
  refine hdL'.congr_of_eventuallyEq ?_ (hEq x₀ hx₀B)
  filter_upwards [hBmem] with x hx using hEq x hx

set_option maxHeartbeats 6400000 in
/-- The chord end, differential `F dz`. -/
theorem chord_end_phase {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings)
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
    (hfin : ∀ x, b.Mem x → ∃ (P : Polynomial ℂ) (r L : ℂ), HasFinitePartE ch.e
      (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
        f.density x ClosedFormDifferential.phase (l.at x) (s x) t) P r L)
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀) :
    DifferentiableWithinAt ℝ (fun x' => finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x' ClosedFormDifferential.phase (l.at x') (s x') t) (ParamDiff.pbox b) x₀ := by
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
  let G : ℕ → CircleFam (Fin n → ℝ) := fun m => F.mulPoly (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) ch.e m (fun x _ => hasFDerivWithinAt_const (0 : ℂ) x F.C)
    (fun x _ => hasFDerivWithinAt_const (1 : ℂ) x F.C) continuousOn_const continuousOn_const
  have hGC : ∀ m, (G m).C = F.C := fun m => rfl
  have hGτ : ∀ m, (G m).τs = F.τs := fun m => rfl
  have hGbody : ∀ m x, (G m).body x = fun ζ => F.body x ζ * ((0 : ℂ) + 1 * ζ ^ ch.e) ^ m := fun m x => rfl
  set SS : (Fin n → ℝ) → ℕ → ℂ := fun x m => (((F.τs x) ^ ch.e) ^ m)⁻¹ with hSS
  set A0f : (Fin n → ℝ) → ℂ := fun x => (s x).value tail.t₁ * (cpt x ch.kap * F.τs x ^ ch.e) +
    (cpt x ch.kap * F.τs x ^ ch.e) * cumC F q (-(ch.e : ℤ)).toNat x (-(ch.e : ℤ)) -
      (cpt x ch.kap * F.τs x ^ ch.e) * SS x (0 + 1) * cumC (G (0 + 1)) q 0 x 0 with hA0f
  set Amf : (Fin n → ℝ) → ℂ := fun x => (cpt x ch.kap * F.τs x ^ ch.e) *
    cumC F q (-(ch.e : ℤ)).toNat x (-(ch.e : ℤ) - (ch.e : ℤ)) -
      (cpt x ch.kap * F.τs x ^ ch.e) * SS x (0 + 1) * cumC (G (0 + 1)) q 0 x (-(ch.e : ℤ)) with hAmf
  set D0f : (Fin n → ℝ) → ℂ := fun x => -((cpt x ch.kap * F.τs x ^ ch.e) * SS x (0 + 1) *
    cumD (G (0 + 1)) q x 0) with hD0f
  set A1f : (Fin n → ℝ) → ℂ := fun x => (s x).value tail.t₁ *
    (((cpt x ch.a + cpt x ch.kap * F.τs x ^ ch.e) ^ (1 + 1) - (cpt x ch.a) ^ (1 + 1)) / (((1 : ℕ) : ℂ) + 1)) +
      ∑ i ∈ Finset.range (1 + 1), ((cpt x ch.kap * F.τs x ^ ch.e) ^ (i + 1) * (cpt x ch.a) ^ (1 - i) *
        (((1 + 1).choose (i + 1) : ℕ) : ℂ) / (((1 : ℕ) : ℂ) + 1)) *
          (cumC F q ((1 + 1) * (-(ch.e : ℤ)).toNat) x (-(((i + 1 : ℕ) : ℤ) * (ch.e : ℤ))) -
            SS x (i + 1) * cumC (G (i + 1)) q 0 x 0) with hA1f
  set D1f : (Fin n → ℝ) → ℂ := fun x => -∑ i ∈ Finset.range (1 + 1),
    ((cpt x ch.kap * F.τs x ^ ch.e) ^ (i + 1) * (cpt x ch.a) ^ (1 - i) * (((1 + 1).choose (i + 1) : ℕ) : ℂ) /
      (((1 : ℕ) : ℂ) + 1)) * (SS x (i + 1) * cumD (G (i + 1)) q x 0) with hD1f
  set Lrow : (Fin n → ℝ) → ℂ := fun x =>
    -((s x).phase tail.t₁ * (cpt x ch.kap * F.τs x ^ ch.e) + cpt x ch.a * A0f x +
      (cpt x ch.kap * F.τs x ^ ch.e) * Amf x - A1f x) +
      ((cpt x ch.a * D0f x - D1f x) / (ch.e : ℂ)) * (Real.log c : ℂ) with hLrow
  have hEq : ∀ x ∈ B, (finitePart fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε),
      f.density x ClosedFormDifferential.phase (l.at x) (s x) t) = Lrow x := by
    intro x hx
    have hxP := hBsub hx
    have hxF : x ∈ F.C := by rw [hFC]; exact hx
    have hxG : ∀ i, i < 1 + 1 → x ∈ (G (i + 1)).C := fun i _ => by rw [hGC]; exact hxF
    have hτ0 : F.τs x ≠ 0 := F.hτ0 x hxF
    have hvalD : ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1, HasDerivAt (s x).value
        (f.secondDerivative.value x ((l.at x).point t) ((s x).y t) * (l.at x).velocity) t := fun t ht =>
      (hadm x hxP).2.2.1 t (by rw [hint]; exact ⟨h0t t ht.1.le, ht.2⟩)
    have hvalC : ContinuousOn (s x).value (Set.Ico (tail.t₁ : ℝ) 1) := by
      intro t ht
      have : HasDerivAt (s x).value (f.secondDerivative.value x ((l.at x).point t) ((s x).y t) *
          (l.at x).velocity) t := (hadm x hxP).2.2.1 t (by rw [hint]; exact ⟨h0t t ht.1, ht.2⟩)
      exact this.continuousAt.continuousWithinAt
    have hphD : ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1, HasDerivAt (s x).phase ((s x).value t * (l.at x).velocity) t :=
      fun t ht => (hadm x hxP).2.2.2 t (by rw [hint]; exact ⟨h0t t ht.1.le, ht.2⟩)
    have hphC : ContinuousOn (s x).phase (Set.Ico (tail.t₁ : ℝ) 1) := by
      intro t ht
      have : HasDerivAt (s x).phase ((s x).value t * (l.at x).velocity) t :=
        (hadm x hxP).2.2.2 t (by rw [hint]; exact ⟨h0t t ht.1, ht.2⟩)
      exact this.continuousAt.continuousWithinAt
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hw : cpt x ch.kap * F.τs x ^ ch.e = -(l.at x).velocity * (c : ℂ) := by
      rw [hvel x hx]
      field_simp
    have hGi : ∀ i, i < 1 + 1 → ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
        lauG q (F.body x) (F.τs x) ρ * (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * (ch.e : ℤ)) =
          SS x (i + 1) * lauG q ((G (i + 1)).body x) ((G (i + 1)).τs x) ρ := by
      intro i _ ρ hρ
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
      have hz : (ρ : ℂ) ^ (((i + 1 : ℕ) : ℤ) * (ch.e : ℤ)) = ((ρ : ℂ) ^ ch.e) ^ (i + 1) := by
        rw [← Nat.cast_mul, zpow_natCast, mul_comm, pow_mul]
      rw [hz]
      simp only [lauG, hGbody, hGτ, hSS]
      field_simp
      ring
    obtain ⟨A0, Am, D0, A1, D1, hA0, hAm, hD0, hA1, hD1, hfp⟩ := rowF_finitePart F G (x := x) (e := ch.e)
      (q := q) hxF hxG he0 hc hct (SS x) hGi (V := (s x).value)
      (h := fun t => f.secondDerivative.value x ((l.at x).point t) ((s x).y t) * (l.at x).velocity)
      (Φ := (s x).phase) hvalC hvalD (hid x hx) hphC hphD (vel := (l.at x).velocity)
      (w := cpt x ch.kap * F.τs x ^ ch.e) (a₀ := cpt x ch.a) hw (hfin x hxP)
    show finitePart (fun ε : ℝ => ∫ t in (tail.t₁ : ℝ)..(1 - ε), (s x).phase t * (l.at x).velocity) = _
    rw [hfp, hA0, hAm, hD0, hA1, hD1]
  -- differentiability of `Lrow` within `B`
  have hF0 : x₀ ∈ F.C := by rw [hFC]; exact hx₀B
  have hG0 : ∀ m, x₀ ∈ (G m).C := fun m => by rw [hGC]; exact hF0
  have hdV : DifferentiableWithinAt ℝ (fun x => (s x).value (tail.t₁ : ℝ)) B x₀ := (hut x₀ hx₀).mono hBsub
  have hdΦ : DifferentiableWithinAt ℝ (fun x => (s x).phase (tail.t₁ : ℝ)) B x₀ := (hvt x₀ hx₀).mono hBsub
  have hdκ : DifferentiableWithinAt ℝ (fun x => cpt x ch.kap) B x₀ :=
    ((ParamDiff.contDiff_cpt ch.kap).differentiable one_ne_zero x₀).differentiableWithinAt
  have hda : DifferentiableWithinAt ℝ (fun x => cpt x ch.a) B x₀ :=
    ((ParamDiff.contDiff_cpt ch.a).differentiable one_ne_zero x₀).differentiableWithinAt
  have hdτ : DifferentiableWithinAt ℝ F.τs B x₀ := by
    have := (F.hτF x₀ hF0).differentiableWithinAt
    rwa [hFC] at this
  have hw : DifferentiableWithinAt ℝ (fun x => cpt x ch.kap * F.τs x ^ ch.e) B x₀ := hdκ.mul (hdτ.pow _)
  have hdSS : ∀ m : ℕ, DifferentiableWithinAt ℝ (fun x => SS x m) B x₀ := fun m =>
    ((hdτ.pow ch.e).pow m).inv (pow_ne_zero _ (pow_ne_zero _ (F.hτ0 x₀ hF0)))
  have hdC : ∀ (N : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC F q N y m) B x₀ := fun N m => by
    have := cumC_differentiableWithinAt F q N hF0 m
    rwa [hFC] at this
  have hdCG : ∀ (j : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumC (G j) q 0 y m) B x₀ := fun j m => by
    have := cumC_differentiableWithinAt (G j) q 0 (hG0 j) m
    rwa [hGC, hFC] at this
  have hdDG : ∀ (j : ℕ) (m : ℤ), DifferentiableWithinAt ℝ (fun y => cumD (G j) q y m) B x₀ := fun j m => by
    have := cumD_differentiableWithinAt (G j) q (hG0 j) m
    rwa [hGC, hFC] at this
  have hu : ∀ i : ℕ, DifferentiableWithinAt ℝ (fun x => (cpt x ch.kap * F.τs x ^ ch.e) ^ (i + 1) *
      (cpt x ch.a) ^ (1 - i) * (((1 + 1).choose (i + 1) : ℕ) : ℂ) / (((1 : ℕ) : ℂ) + 1)) B x₀ := fun i =>
    dwa_div_const (((hw.pow _).mul (hda.pow _)).mul_const _) _
  have hdA0 : DifferentiableWithinAt ℝ A0f B x₀ := by
    simp only [hA0f]
    exact ((hdV.mul hw).add (hw.mul (hdC _ _))).sub ((hw.mul (hdSS _)).mul (hdCG _ _))
  have hdAm : DifferentiableWithinAt ℝ Amf B x₀ := by
    simp only [hAmf]
    exact (hw.mul (hdC _ _)).sub ((hw.mul (hdSS _)).mul (hdCG _ _))
  have hdD0 : DifferentiableWithinAt ℝ D0f B x₀ := by
    simp only [hD0f]
    exact ((hw.mul (hdSS _)).mul (hdDG _ _)).neg
  have hdA1 : DifferentiableWithinAt ℝ A1f B x₀ := by
    simp only [hA1f]
    exact (hdV.mul (dwa_div_const (((hda.add hw).pow _).sub (hda.pow _)) _)).add
      (DifferentiableWithinAt.fun_sum fun i _ => (hu i).mul ((hdC _ _).sub ((hdSS _).mul (hdCG _ _))))
  have hdD1 : DifferentiableWithinAt ℝ D1f B x₀ := by
    simp only [hD1f]
    exact (DifferentiableWithinAt.fun_sum fun i _ => (hu i).mul ((hdSS _).mul (hdDG _ _))).neg
  have hdL : DifferentiableWithinAt ℝ Lrow B x₀ := by
    simp only [hLrow]
    exact (((hdΦ.mul hw).add (hda.mul hdA0)).add (hw.mul hdAm) |>.sub hdA1).neg.add
      ((dwa_div_const ((hda.mul hdD0).sub hdD1) _).mul_const _)
  have hdL' : DifferentiableWithinAt ℝ Lrow (ParamDiff.pbox b) x₀ := hdL.mono_of_mem_nhdsWithin hBmem
  refine hdL'.congr_of_eventuallyEq ?_ (hEq x₀ hx₀B)
  filter_upwards [hBmem] with x hx using hEq x hx

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.chord_end_phase
#print axioms CatalanCore.Uniform.Decay.Machine.chord_end_moment
