module

public import CatalanCore.Uniform.Decay.Machine.Period.ParamBox
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXBranch

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 chart end, step A: the end chart of a leg as a `CircleFam` over a neighbourhood of a parameter

Given a valid end chart (`ch.valid`, `TailData`, the tube disc of the last piece) of a leg, a family `s x` of lifts
over the parameter box whose junction value `(s x).y t₁` is continuous within the box, and a parameter `x₀` of the
box, there are a compact convex neighbourhood `B` of `x₀` in the box and a `CircleFam` over `B` (the regular chart
branch `body = τ^extra · e κ · bn/bd` of the blown-up second derivative, `branchFam`) such that for every `x ∈ B`
the pulled-back second differential of the tail is the Laurent integrand of the family (`value·vel = ρ' · lauG`).
The smooth chart parameter `τs` of the family is the principal `e`-th root of `q(x)/q(x₀)` times the chart
parameter at `x₀` (`tauStar?` has no uniqueness for `e = 2`). -/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexExpr ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

/-! ## A smooth `e`-th root near a point -/

theorem local_root_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hQ : ContDiffOn ℝ 1 Q U) {x₀ : E} (hx₀U : x₀ ∈ U) (hQ0 : Q x₀ ≠ 0) {e : ℕ} (he : 0 < e)
    {τ0 : ℂ} (hτ0 : τ0 ^ e = Q x₀) :
    ∃ (τs : E → ℂ) (N : Set E), IsOpen N ∧ x₀ ∈ N ∧ N ⊆ U ∧ ContDiffOn ℝ 1 τs N ∧ τs x₀ = τ0 ∧
      ∀ x ∈ N, τs x ^ e = Q x ∧ Q x ≠ 0 := by
  classical
  set r : E → ℂ := fun x => Q x / Q x₀ with hr
  have hrc : ContDiffOn ℝ 1 r U := hQ.div_const _
  have hr1 : r x₀ = 1 := div_self hQ0
  set N : Set E := U ∩ r ⁻¹' Complex.slitPlane with hN
  have hNo : IsOpen N := by
    refine hrc.continuousOn.isOpen_inter_preimage hU Complex.isOpen_slitPlane
  have hx₀ : x₀ ∈ N := by
    refine ⟨hx₀U, ?_⟩
    show r x₀ ∈ Complex.slitPlane
    rw [hr1]; exact Complex.one_mem_slitPlane
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨fun x => τ0 * Complex.exp (Complex.log (r x) * (e : ℂ)⁻¹), N, hNo, hx₀, Set.inter_subset_left, ?_, ?_, ?_⟩
  · intro x hx
    have hrat : ContDiffAt ℝ 1 r x := hrc.contDiffAt (hU.mem_nhds hx.1)
    have h1 : ContDiffAt ℝ 1 (fun x => Complex.log (r x)) x :=
      ((Complex.contDiffAt_log hx.2).restrict_scalars ℝ).comp x hrat
    have h2 : ContDiffAt ℝ 1 (fun x => Complex.log (r x) * (e : ℂ)⁻¹) x := h1.mul contDiffAt_const
    have h3 : ContDiffAt ℝ 1 (fun x => Complex.exp (Complex.log (r x) * (e : ℂ)⁻¹)) x :=
      ((show ContDiff ℂ 1 Complex.exp from Complex.contDiff_exp).restrict_scalars ℝ).contDiffAt.comp x h2
    exact (contDiffAt_const.mul h3).contDiffWithinAt
  · simp [hr1]
  · intro x hx
    have hrx : r x ≠ 0 := Complex.slitPlane_ne_zero hx.2
    refine ⟨?_, ?_⟩
    · have h1 : (Complex.exp (Complex.log (r x) * (e : ℂ)⁻¹)) ^ e = r x := by
        rw [← Complex.exp_nat_mul]
        rw [show (e : ℂ) * (Complex.log (r x) * (e : ℂ)⁻¹) = Complex.log (r x) by field_simp]
        exact Complex.exp_log hrx
      rw [mul_pow, h1, hτ0, hr]
      field_simp
    · intro h0
      apply hrx
      rw [hr]
      simp [h0]

/-! ## Local uniqueness of a simple root, uniform in the parameters -/

theorem local_unique_root {n : ℕ} (P : CurvePoly n) {x₀ : Fin n → ℝ} {z₀ y₀ : ℂ}
    (hy : (P.pder .y).eval x₀ z₀ y₀ ≠ 0) :
    ∃ δ > 0, ∀ (x : Fin n → ℝ) (z y₁ y₂ : ℂ), dist x x₀ < δ → dist z z₀ < δ → dist y₁ y₀ < δ →
      dist y₂ y₀ < δ → P.eval x z y₁ = 0 → P.eval x z y₂ = 0 → y₁ = y₂ := by
  set a : ℂ := (P.pder .y).eval x₀ z₀ y₀ with ha
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr hy
  have hg : Continuous (fun p : ((Fin n → ℝ) × ℂ) × ℂ => (P.pder .y).eval p.1.1 p.1.2 p.2) :=
    ((P.pder .y).contDiff_eval_xzy (m := 0)).continuous
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := ((x₀, z₀), y₀))) (‖a‖ / 4)
    (by positivity)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro x z y₁ y₂ hx hz h1 h2 e1 e2
  have hb : ∀ w ∈ Metric.closedBall y₀ (δ / 2),
      ‖(P.pder .y).eval x z w - a‖ ≤ ‖a‖ / 4 := by
    intro w hw
    have hd : dist (((x, z), w) : ((Fin n → ℝ) × ℂ) × ℂ) ((x₀, z₀), y₀) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      have : dist w y₀ ≤ δ / 2 := Metric.mem_closedBall.1 hw
      simp only
      refine max_lt (max_lt (by linarith) (by linarith)) (by linarith)
    have := hδ' hd
    rw [dist_eq_norm] at this
    exact this.le
  exact root_unique_of_deriv_close (f := fun w => P.eval x z w) (f' := fun w => (P.pder .y).eval x z w)
    (c := y₀) (a := a) (σ := δ / 2) hy (fun w => P.hasDerivAt_eval_y x z w) hb
    (Metric.mem_closedBall.2 h1.le) (Metric.mem_closedBall.2 h2.le) e1 e2

/-! ## The chart parameter data: `κ ≠ 0` and `z(t₁) ≠ a` over the whole box -/

theorem EndChart.tauStar?_ne {n S : ℕ} (hS : 0 < S) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {ch : EndChart n} {l : LegSpec n} {t₁ : ℚ} {tauS : FBall}
    (h : ch.tauStar? S l xs t₁ = some tauS) :
    cpt x ch.kap ≠ 0 ∧ (l.at x).point (t₁ : ℝ) - cpt x ch.a ≠ 0 := by
  unfold EndChart.tauStar? at h
  by_cases hg : ch.tauGuard l = true
  swap
  · rw [if_neg hg] at h; exact absurd h (by simp)
  rw [if_pos hg] at h
  set d := FBall.sub (l.pointBall S xs t₁) (ch.a.evalBall S xs) with hd
  by_cases hdn : d.ne0 = true
  swap
  · rw [if_neg hdn] at h; exact absurd h (by simp)
  have hdc : d.Contains S ((l.at x).point (t₁ : ℝ) - cpt x ch.a) :=
    FBall.sub_sound (LegSpec.pointBall_sound hS l hxs t₁) (cexprEvalBall_sound hS hxs ch.a)
  have hd0 := FBall.ne0_sound hS hdc hdn
  rw [if_pos hdn] at h
  cases hinv : FBall.inv? S (ch.kap.evalBall S xs) with
  | none => rw [hinv] at h; simp at h
  | some ki =>
    obtain ⟨hκ0, -⟩ := FBall.inv?_sound hS (cexprEvalBall_sound hS hxs ch.kap) hinv
    exact ⟨hκ0, hd0⟩

/-! ## The unique root of a blown-up polynomial in a compact set, as a function -/

theorem unique_root_fun {n : ℕ} (Q : CurvePoly n) {C : Set (Fin n → ℝ)} {R : ℝ} {Wset : Set ℂ}
    (hW : IsCompact Wset)
    (hT : ∀ x ∈ C, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∃! v, v ∈ Wset ∧ Q.eval x τ v = 0) :
    ∃ w : (Fin n → ℝ) → ℂ → ℂ,
      (∀ x ∈ C, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, w x τ ∈ Wset ∧ Q.eval x τ (w x τ) = 0) ∧
      (∀ x ∈ C, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ Wset, Q.eval x τ v = 0 → v = w x τ) ∧
      ContinuousOn (fun p : (Fin n → ℝ) × ℂ => w p.1 p.2) (C ×ˢ Metric.closedBall (0 : ℂ) R) := by
  classical
  let w : (Fin n → ℝ) → ℂ → ℂ := fun x τ =>
    if h : ∃ v, v ∈ Wset ∧ Q.eval x τ v = 0 then h.choose else 0
  have hw : ∀ x ∈ C, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, w x τ ∈ Wset ∧ Q.eval x τ (w x τ) = 0 := by
    intro x hx τ hτ
    have h : ∃ v, v ∈ Wset ∧ Q.eval x τ v = 0 := (hT x hx τ hτ).exists
    simp only [w, dif_pos h]
    exact h.choose_spec
  have hwu : ∀ x ∈ C, ∀ τ ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ Wset, Q.eval x τ v = 0 → v = w x τ :=
    fun x hx τ hτ v hv h0 => (hT x hx τ hτ).unique ⟨hv, h0⟩ (hw x hx τ hτ)
  refine ⟨w, hw, hwu, ?_⟩
  have hΦc : Continuous Q.evalHat := Q.contDiff_evalHat.continuous
  refine continuousOn_root (X := (Fin n → ℝ) × ℂ) (C := C ×ˢ Metric.closedBall (0 : ℂ) R) (Wset := Wset) hW
    (Φ := Q.evalHat) hΦc.continuousOn (v := fun p => w p.1 p.2) (fun p hp => (hw _ hp.1 _ hp.2).1)
    (fun p hp => (hw _ hp.1 _ hp.2).2) ?_
  intro p hp u hu h0
  exact hwu _ hp.1 _ hp.2 u hu h0

/-! ## The main statement -/

set_option maxHeartbeats 3200000 in
theorem chart_family {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    {l : LegSpec n} {ch : EndChart n} {tail : TubePiece} {zr tauS : FBall} {cert : PrincipalCert n}
    (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hvalid : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    (s : (Fin n → ℝ) → SheetLift)
    (hsc : ∀ x, b.Mem x → ContinuousOn (s x).y (Set.Ioo (tail.t₀ : ℝ) 1))
    (hs : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1,
      f.poly.eval x ((l.at x).point t) ((s x).y t) = 0 ∧
        (f.poly.pder .y).eval x ((l.at x).point t) ((s x).y t) ≠ 0)
    (hdisc : ∀ x, b.Mem x → ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S ((s x).y t))
    {x₀ : Fin n → ℝ} (hx₀ : b.Mem x₀)
    (hyc : ContinuousWithinAt (fun x => (s x).y tail.t₁) (ParamDiff.pbox b) x₀) :
    ∃ (B : Set (Fin n → ℝ)) (F : Eval.CircleFam (Fin n → ℝ)) (q : ℕ),
      B ∈ 𝓝[ParamDiff.pbox b] x₀ ∧ B ⊆ ParamDiff.pbox b ∧ x₀ ∈ B ∧ F.C = B ∧ 0 < ch.e ∧
      (∀ x ∈ B, (l.at x).velocity =
        -(cpt x ch.kap * F.τs x ^ ch.e) / (((1 - (tail.t₁ : ℝ) : ℝ)) : ℂ)) ∧
      (∀ x ∈ B, ∀ t : ℝ, (l.at x).point t = cpt x ch.a +
        cpt x ch.kap * F.τs x ^ ch.e * (((1 - t) / (1 - (tail.t₁ : ℝ)) : ℝ) : ℂ)) ∧
      (∀ x ∈ B, ∀ t ∈ Set.Ico (tail.t₁ : ℝ) 1,
        f.secondDerivative.value x ((l.at x).point t) ((s x).y t) * (l.at x).velocity =
          (tailRhoD ch.e (1 - (tail.t₁ : ℝ)) t : ℂ) *
            lauG q (F.body x) (F.τs x) (tailRho ch.e (1 - (tail.t₁ : ℝ)) t)) := by
  classical
  set xs := b.toBalls S with hxsdef
  have hxs : ∀ x, b.Mem x → ∀ j, (xs j).Contains S (x j) := fun x hx =>
    CertifiedParameters.toBalls_contains hS hx
  obtain ⟨hzr, htau⟩ := htd
  have hdata := fun x (hx : b.Mem x) => EndChart.tauStar?_sound hS (hxs x hx) htau
  obtain ⟨hZ, hY, hshape, hfin₀, he, τ0, hτ0c, hτ00, hτ0⟩ := hdata x₀ hx₀
  obtain ⟨W, hwd, -, -, -, hkraw, -, -⟩ := EndChart.valid_spec hvalid
  obtain ⟨-, hden⟩ := EndChart.valid_spec2 hvalid hwd
  have he0 : 0 < ch.e := by omega
  have hPc : ch.curve f.poly = f.poly := by simp [EndChart.curve, hZ, hY]
  have hdiff : ch.differential f.secondDerivative = f.secondDerivative := by
    simp [EndChart.differential, hZ, hY]
  rw [hPc] at hkraw
  rw [hdiff] at hden
  have hsub : 0 < 1 - (tail.t₁ : ℝ) := by linarith
  set Qb := f.poly.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hQb
  set bnb := f.secondDerivative.num.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hbnb
  set bdb := f.secondDerivative.den.blowUp ch.a ch.kap ch.y0 ch.e ch.k with hbdb
  have hblow : ∀ x : Fin n → ℝ, ∀ τ w : ℂ, τ ≠ 0 → τ ^ Qb.2 * Qb.1.eval x τ w =
      f.poly.eval x (cpt x ch.a + cpt x ch.kap * τ ^ ch.e) (cpt x ch.y0 + τ ^ ch.k * w) :=
    fun x τ w hτ => CurvePoly.blowUp_eval_proved f.poly ch.a ch.kap ch.y0 ch.e ch.k x τ w hτ
  -- the exponents of the Laurent model
  set m0 : ℤ := (bnb.2 : ℤ) + (ch.e : ℤ) - 1 - (bdb.2 : ℤ) with hm0
  set q : ℕ := (-m0).toNat with hq
  set extra : ℕ := (m0 + q).toNat with hextra
  have hnat : bnb.2 + (ch.e - 1) + q = bdb.2 + extra := nat_balance (by omega) hm0 hq hextra
  -- radii
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = ((2 * (tauS.l1 + tauS.rad) + 1 : ℕ) : ℝ) / S := ⟨_, rfl⟩
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have hRpos : 0 < Rr := by
    rw [hRr]
    have h1 : (0 : ℝ) < ((2 * (tauS.l1 + tauS.rad) + 1 : ℕ) : ℝ) := by positivity
    exact div_pos h1 hSpos
  have hball : ∀ τ : ℂ, τ ∈ Metric.closedBall (0 : ℂ) Rr ↔ (tauDisc tauS).Contains S τ := by
    intro τ
    rw [mem_closedBall_zero_iff, tauDisc_contains_iff, hRr]
  have hτ0lt : ‖τ0‖ < Rr / 2 := by
    have h1 := norm_le_of_contains hS hτ0c
    have h2 : Rr / 2 = ((tauS.l1 + tauS.rad : ℕ) : ℝ) / S + 1 / (2 * (S : ℝ)) := by
      rw [hRr]; push_cast; field_simp
    rw [h2]
    have : (0 : ℝ) < 1 / (2 * (S : ℝ)) := by positivity
    linarith
  let Wset : Set ℂ := {v | W.Contains S v}
  have hWc : IsCompact Wset := by
    have h : Wset = Metric.closedBall (W.cen S) ((W.rad : ℝ) / S) := by
      ext v; simp [Wset, FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
    rw [h]; exact isCompact_closedBall _ _
  have hT : ∀ x ∈ ParamDiff.pbox b, ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr,
      ∃! v, v ∈ Wset ∧ Qb.1.eval x τ v = 0 := fun x hx τ hτ =>
    (krawczykDisc_sound hS (hxs x hx) ((hball τ).mp hτ) hkraw).1
  have hsimp : ∀ x ∈ ParamDiff.pbox b, ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, ∀ v ∈ Wset,
      Qb.1.eval x τ v = 0 → (Qb.1.pder .y).eval x τ v ≠ 0 := fun x hx τ hτ v hv' hq' =>
    (krawczykDisc_sound hS (hxs x hx) ((hball τ).mp hτ) hkraw).2 v hv' hq'
  have hbd0 : ∀ x ∈ ParamDiff.pbox b, ∀ τ ∈ Metric.closedBall (0 : ℂ) Rr, ∀ v ∈ Wset,
      Qb.1.eval x τ v = 0 → bdb.1.eval x τ v ≠ 0 := by
    intro x hx τ hτ v hv' _
    exact FBall.ne0_sound hS (CurvePoly.evalBall_sound hS bdb.1 (hxs x hx) ((hball τ).mp hτ) hv') hden
  obtain ⟨wf, hwf, hwfu, hwfc⟩ := unique_root_fun Qb.1 (C := ParamDiff.pbox b) (R := Rr) hWc hT
  -- the smooth chart parameter
  have hκne : ∀ x, b.Mem x → cpt x ch.kap ≠ 0 := fun x hx =>
    (EndChart.tauStar?_ne hS (hxs x hx) htau).1
  have hdne : ∀ x, b.Mem x → (l.at x).point (tail.t₁ : ℝ) - cpt x ch.a ≠ 0 := fun x hx =>
    (EndChart.tauStar?_ne hS (hxs x hx) htau).2
  set Qf : (Fin n → ℝ) → ℂ := fun x => ((l.at x).point (tail.t₁ : ℝ) - cpt x ch.a) * (cpt x ch.kap)⁻¹ with hQf
  set U : Set (Fin n → ℝ) := {x | cpt x ch.kap ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun (ParamDiff.contDiff_cpt ch.kap).continuous continuous_const
  have hQfC : ContDiffOn ℝ 1 Qf U := by
    have h1 : ContDiff ℝ 1 (fun x : Fin n → ℝ => (l.at x).point (tail.t₁ : ℝ)) :=
      (ParamDiff.contDiff_leg_point l).comp (contDiff_id.prodMk contDiff_const)
    intro x hx
    have hKx : ContDiffAt ℝ 1 (fun x : Fin n → ℝ => cpt x ch.kap) x :=
      (ParamDiff.contDiff_cpt ch.kap).contDiffAt
    have hinv : ContDiffAt ℝ 1 (fun x : Fin n → ℝ => (cpt x ch.kap)⁻¹) x :=
      (contDiffAt_inv ℝ (show cpt x ch.kap ≠ 0 from hx)).comp x hKx
    exact (((h1.sub (ParamDiff.contDiff_cpt ch.a)).contDiffAt).mul hinv).contDiffWithinAt
  have hx₀U : x₀ ∈ U := hκne x₀ hx₀
  have hQf0 : Qf x₀ ≠ 0 := div_ne_zero (hdne x₀ hx₀) (hκne x₀ hx₀)
  have hτ0Q : τ0 ^ ch.e = Qf x₀ := by
    rw [hQf]
    simp only
    rw [eq_mul_inv_iff_mul_eq₀ (hκne x₀ hx₀), mul_comm]; exact hτ0
  obtain ⟨τs, N, hNo, hx₀N, hNU, hτsC, hτsx₀, hτsN⟩ := local_root_smooth hUo hQfC hx₀U hQf0 he0 hτ0Q
  have hτsrel : ∀ x ∈ N, cpt x ch.kap * τs x ^ ch.e = (l.at x).point (tail.t₁ : ℝ) - cpt x ch.a := by
    intro x hx
    rw [(hτsN x hx).1, hQf]
    simp only
    have hk : cpt x ch.kap ≠ 0 := hNU hx
    field_simp
  have hτsne : ∀ x ∈ N, τs x ≠ 0 := by
    intro x hx h0
    have := (hτsN x hx).1
    rw [h0, zero_pow he0.ne'] at this
    exact (hτsN x hx).2 this.symm
  -- the junction value at `x₀` is the chart value at `τ0`
  have hx₀s := hxs x₀ hx₀
  have hτ0b : τ0 ∈ Metric.closedBall (0 : ℂ) Rr := mem_closedBall_zero_iff.2 (by linarith)
  have hhand := EndChart.wDisc?_spec hwd
  have hsy0 : (s x₀).y (tail.t₁ : ℝ) = cpt x₀ ch.y0 + τ0 ^ ch.k * wf x₀ τ0 := by
    obtain ⟨hvW, hvq⟩ := hwf x₀ hx₀ τ0 hτ0b
    have hz1 : (l.at x₀).point (tail.t₁ : ℝ) = cpt x₀ ch.a + cpt x₀ ch.kap * τ0 ^ ch.e := by
      rw [hτ0]; ring
    have hy1 : f.poly.eval x₀ ((l.at x₀).point (tail.t₁ : ℝ)) (cpt x₀ ch.y0 + τ0 ^ ch.k * wf x₀ τ0) = 0 := by
      have h1 := hblow x₀ τ0 (wf x₀ τ0) hτ00
      rw [hvq, mul_zero] at h1
      rw [hz1]; exact h1.symm
    have hy1disc : tail.disc.Contains S (cpt x₀ ch.y0 + τ0 ^ ch.k * wf x₀ τ0) :=
      fballSubset_sound hS hhand (FBall.add_sound (cexprEvalBall_sound hS hx₀s ch.y0)
        (FBall.mul_sound hS (FBall.pow_sound hS hτ0c ch.k) hvW))
    have hsT1 : tail.disc.Contains S ((s x₀).y (tail.t₁ : ℝ)) := by
      have hcl : IsClosed {y : ℂ | tail.disc.Contains S y} := by
        have h : {y : ℂ | tail.disc.Contains S y} =
            Metric.closedBall (tail.disc.cen S) ((tail.disc.rad : ℝ) / S) := by
          ext y; simp [FBall.Contains, Metric.mem_closedBall, dist_eq_norm]
        rw [h]; exact Metric.isClosed_closedBall
      have hcw : ContinuousAt (s x₀).y (tail.t₁ : ℝ) :=
        (hsc x₀ hx₀).continuousAt (Ioo_mem_nhds ht01 ht1)
      have hcw' : Filter.Tendsto (s x₀).y (nhdsWithin (tail.t₁ : ℝ) (Set.Iio (tail.t₁ : ℝ)))
          (nhds ((s x₀).y tail.t₁)) := hcw.tendsto.mono_left nhdsWithin_le_nhds
      refine hcl.mem_of_tendsto hcw' ?_
      filter_upwards [Ioo_mem_nhdsLT ht01] with t ht using hdisc x₀ hx₀ t ht
    have huniq := (krawczykDisc_sound hS hx₀s
      (LegSpec.pieceBall_sound hS l hx₀s tail.t₀ tail.t₁ (t := (tail.t₁ : ℝ)) ⟨ht01.le, le_rfl⟩) htube).1
    exact huniq.unique ⟨hsT1, (hs x₀ hx₀ _ ⟨ht01, ht1⟩).1⟩ ⟨hy1disc, hy1⟩
  set y₀ : ℂ := (s x₀).y (tail.t₁ : ℝ) with hy₀
  set Y : (Fin n → ℝ) → ℂ := fun x => cpt x ch.y0 + τs x ^ ch.k * wf x (τs x) with hYdef
  have hYx₀ : Y x₀ = y₀ := by
    simp only [hYdef, hτsx₀]; rw [hsy0]
  have hτsc : ContinuousAt τs x₀ := (hτsC.contDiffAt (hNo.mem_nhds hx₀N)).continuousAt
  have E2 : ∀ᶠ x in 𝓝[ParamDiff.pbox b] x₀, ‖τs x‖ < Rr / 2 := by
    have h := hτsc.norm.eventually_lt (continuousAt_const (y := Rr / 2)) (by rwa [hτsx₀])
    exact h.filter_mono nhdsWithin_le_nhds
  have hmaps : ∀ᶠ x in 𝓝[ParamDiff.pbox b] x₀,
      (x, τs x) ∈ ParamDiff.pbox b ×ˢ Metric.closedBall (0 : ℂ) Rr := by
    filter_upwards [self_mem_nhdsWithin, E2] with x hx h2
    exact ⟨hx, mem_closedBall_zero_iff.2 (by linarith)⟩
  have hlim : Filter.Tendsto (fun x => (x, τs x)) (𝓝[ParamDiff.pbox b] x₀)
      (𝓝[ParamDiff.pbox b ×ˢ Metric.closedBall (0 : ℂ) Rr] (x₀, τs x₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmaps⟩
    exact (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (hτsc.tendsto.mono_left nhdsWithin_le_nhds)
  have hwt : Filter.Tendsto (fun x => wf x (τs x)) (𝓝[ParamDiff.pbox b] x₀) (𝓝 (wf x₀ (τs x₀))) :=
    ((hwfc (x₀, τs x₀) ⟨hx₀, by rw [hτsx₀]; exact hτ0b⟩).tendsto).comp hlim
  have hYt : Filter.Tendsto Y (𝓝[ParamDiff.pbox b] x₀) (𝓝 (Y x₀)) := by
    have h1 : Filter.Tendsto (fun x => cpt x ch.y0) (𝓝[ParamDiff.pbox b] x₀) (𝓝 (cpt x₀ ch.y0)) :=
      ((ParamDiff.contDiff_cpt ch.y0).continuous.tendsto x₀).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun x => τs x ^ ch.k) (𝓝[ParamDiff.pbox b] x₀) (𝓝 (τs x₀ ^ ch.k)) :=
      (hτsc.tendsto.mono_left nhdsWithin_le_nhds).pow ch.k
    exact h1.add (h2.mul hwt)
  have hz₁c : Continuous (fun x : Fin n → ℝ => (l.at x).point (tail.t₁ : ℝ)) :=
    ((ParamDiff.contDiff_leg_point l).continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨δ, hδ, hδu⟩ := local_unique_root f.poly (x₀ := x₀) (z₀ := (l.at x₀).point (tail.t₁ : ℝ)) (y₀ := y₀)
    (hs x₀ hx₀ _ ⟨ht01, ht1⟩).2
  have hrel : ∀ᶠ x in 𝓝[ParamDiff.pbox b] x₀,
      (x ∈ N ∧ ‖τs x‖ < Rr / 2) ∧ (s x).y (tail.t₁ : ℝ) = Y x := by
    have e1 : ∀ᶠ x in 𝓝[ParamDiff.pbox b] x₀, x ∈ N :=
      mem_nhdsWithin_of_mem_nhds (hNo.mem_nhds hx₀N)
    have e3 : ∀ᶠ x in 𝓝[ParamDiff.pbox b] x₀, dist x x₀ < δ :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hδ)
    have e4 : ∀ᶠ x in 𝓝[ParamDiff.pbox b] x₀,
        dist ((l.at x).point (tail.t₁ : ℝ)) ((l.at x₀).point (tail.t₁ : ℝ)) < δ :=
      mem_nhdsWithin_of_mem_nhds (hz₁c.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hδ))
    have e5 : ∀ᶠ x in 𝓝[ParamDiff.pbox b] x₀, dist ((s x).y (tail.t₁ : ℝ)) y₀ < δ :=
      hyc.tendsto.eventually (Metric.ball_mem_nhds _ hδ)
    have e6 : ∀ᶠ x in 𝓝[ParamDiff.pbox b] x₀, dist (Y x) y₀ < δ := by
      have := hYt.eventually (Metric.ball_mem_nhds (Y x₀) hδ)
      rwa [hYx₀] at this
    filter_upwards [self_mem_nhdsWithin, e1, E2, e3, e4, e5, e6] with x hx hxN hτx d3 d4 d5 d6
    refine ⟨⟨hxN, hτx⟩, ?_⟩
    have hτne := hτsne x hxN
    have hτb : τs x ∈ Metric.closedBall (0 : ℂ) Rr := mem_closedBall_zero_iff.2 (by linarith)
    obtain ⟨hvW, hvq⟩ := hwf x hx (τs x) hτb
    have hz1 : (l.at x).point (tail.t₁ : ℝ) = cpt x ch.a + cpt x ch.kap * τs x ^ ch.e := by
      rw [hτsrel x hxN]; ring
    have hyroot : f.poly.eval x ((l.at x).point (tail.t₁ : ℝ)) (Y x) = 0 := by
      have h1 := hblow x (τs x) (wf x (τs x)) hτne
      rw [hvq, mul_zero] at h1
      rw [hz1]; exact h1.symm
    exact (hδu x ((l.at x).point (tail.t₁ : ℝ)) (Y x) ((s x).y (tail.t₁ : ℝ)) d3 d4 d6 d5 hyroot
      (hs x hx _ ⟨ht01, ht1⟩).1).symm
  -- the compact convex neighbourhood
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.1 hrel
  set B : Set (Fin n → ℝ) := ParamDiff.pbox b ∩ Metric.closedBall x₀ (ε / 2) with hB
  have hBc : IsCompact B := (ParamDiff.pbox_isCompact b).inter_right Metric.isClosed_closedBall
  have hBcv : Convex ℝ B := (ParamDiff.pbox_convex b).inter (convex_closedBall _ _)
  have hBsub : B ⊆ ParamDiff.pbox b := Set.inter_subset_left
  have hBmem : B ∈ 𝓝[ParamDiff.pbox b] x₀ :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ (half_pos hε)))
  have hBprop : ∀ x ∈ B, (x ∈ N ∧ ‖τs x‖ < Rr / 2) ∧ (s x).y (tail.t₁ : ℝ) = Y x := fun x hx =>
    hεB ⟨Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hx.2) (half_lt_self hε)), hx.1⟩
  have hτFB : ∀ x ∈ B, HasFDerivWithinAt τs (fderiv ℝ τs x) B x := by
    intro x hx
    exact (((hτsC.contDiffAt (hNo.mem_nhds (hBprop x hx).1.1)).differentiableAt one_ne_zero).hasFDerivAt
      ).hasFDerivWithinAt
  have hτJB : ContinuousOn τs B := hτsC.continuousOn.mono (fun x hx => (hBprop x hx).1.1)
  have hτJ'B : ContinuousOn (fun x => fderiv ℝ τs x) B :=
    (hτsC.continuousOn_fderiv_of_isOpen hNo le_rfl).mono (fun x hx => (hBprop x hx).1.1)
  have hcx : ContDiff ℝ 1 (fun x : Fin n → ℝ => (ch.e : ℂ) * cpt x ch.kap) :=
    contDiff_const.mul (ParamDiff.contDiff_cpt ch.kap)
  obtain ⟨wb, F, hFC, hFR, hFτ, hwb, hbody⟩ := branchFam Qb.1 bnb.1 bdb.1 hBc hBcv hRpos hWc
    (Mw := ((FBall.normUp S W : ℚ) : ℝ)) (fun v hv' => FBall.norm_le_normUp hS hv')
    (fun x hx => hT x (hBsub hx)) (fun x hx => hsimp x (hBsub hx)) (fun x hx => hbd0 x (hBsub hx)) extra
    (fun x => (ch.e : ℂ) * cpt x ch.kap) hcx τs (fun x => fderiv ℝ τs x)
    (fun x hx => hτsne x (hBprop x hx).1.1) (fun x hx => (hBprop x hx).1.2.le) hτFB hτJB hτJ'B
  -- the leg in the chart variable
  have hzleg : ∀ x ∈ B, ∀ t : ℝ, (l.at x).point t = cpt x ch.a +
      cpt x ch.kap * τs x ^ ch.e * (((1 - t) / (1 - (tail.t₁ : ℝ)) : ℝ) : ℂ) := by
    intro x hx t
    have hxN := (hBprop x hx).1.1
    have hfin : cpt x l.finish = cpt x ch.a := (hdata x (hBsub hx)).2.2.2.1
    have hv' : (l.at x).velocity = cpt x ch.a - cpt x l.start := by
      unfold Leg.velocity
      cases hsh : l.shape <;> simp [LegSpec.at, hsh, hfin] at hshape ⊢
    have h1 := hτsrel x hxN
    rw [Leg.point_eq, hv'] at h1
    rw [Leg.point_eq, hv']
    have hne : (1 : ℂ) - (tail.t₁ : ℂ) ≠ 0 := by
      intro h
      have h' : (1 : ℝ) - (tail.t₁ : ℝ) = 0 := by exact_mod_cast h
      linarith
    have hst : (l.at x).start = cpt x l.start := rfl
    rw [hst] at h1 ⊢
    rw [h1]
    push_cast
    field_simp
    ring
  have hvel : ∀ x ∈ B, (l.at x).velocity =
      -(cpt x ch.kap * τs x ^ ch.e) / (((1 - (tail.t₁ : ℝ) : ℝ)) : ℂ) := by
    intro x hx
    have e1 : ((1 - (1 : ℝ)) / (1 - (tail.t₁ : ℝ)) : ℝ) = 0 := by simp
    have e0 : ((1 - (0 : ℝ)) / (1 - (tail.t₁ : ℝ)) : ℝ) = 1 / (1 - (tail.t₁ : ℝ)) := by simp
    have hd : (l.at x).velocity = (l.at x).point 1 - (l.at x).point 0 := by
      rw [Leg.point_eq, Leg.point_eq]; push_cast; ring
    rw [hd, hzleg x hx 1, hzleg x hx 0, e1, e0]
    push_cast
    ring
  have hx₀B : x₀ ∈ B := ⟨hx₀, Metric.mem_closedBall_self (half_pos hε).le⟩
  refine ⟨B, F, q, hBmem, hBsub, hx₀B, hFC, he0, ?_, ?_, ?_⟩
  · intro x hx
    rw [hFτ]; exact hvel x hx
  · intro x hx t
    rw [hFτ]; exact hzleg x hx t
  · intro x hx t ht
    rw [hFτ]
    have hxP : x ∈ ParamDiff.pbox b := hBsub hx
    have hxN := (hBprop x hx).1.1
    have hτs0 := hτsne x hxN
    have hτsR : ‖τs x‖ ≤ Rr := by linarith [(hBprop x hx).1.2, hRpos]
    have hwcx : ContinuousOn (wf x) (Metric.closedBall (0 : ℂ) Rr) :=
      hwfc.comp (continuous_const.prodMk continuous_id).continuousOn (fun τ hτ => ⟨hxP, hτ⟩)
    have hlift := tail_lift_eq f.poly Qb.1 x Qb.2 ch.e ch.k (by omega) (cpt x ch.a) (cpt x ch.kap)
      (cpt x ch.y0) (hblow x) hwcx (fun τ hτ => (hwf x hxP τ hτ).2) hτs0 hτsR (l.at x).continuous_point ht1
      (hzleg x hx) ht01 (hsc x hxP) (fun t ht => (hs x hxP t ht).1) (fun t ht => (hs x hxP t ht).2)
      (hBprop x hx).2
    have hρmem := tailRho_mem he0 hsub rfl ht.1 ht.2
    have hρ0 := hρmem.1
    have hτ' : (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hρ0.ne') hτs0
    have hρe : (tailRho ch.e (1 - (tail.t₁ : ℝ)) t) ^ ch.e = (1 - t) / (1 - (tail.t₁ : ℝ)) :=
      Real.rpow_inv_natCast_pow (div_nonneg (by linarith [ht.2]) hsub.le) (by omega)
    have hz' : (l.at x).point t = cpt x ch.a +
        cpt x ch.kap * (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) ^ ch.e := by
      rw [hzleg x hx t, mul_pow, ← Complex.ofReal_pow, hρe]; ring
    have hy' := hlift t ht
    have hτball : (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) ∈
        Metric.closedBall (0 : ℂ) Rr := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      calc tailRho ch.e (1 - (tail.t₁ : ℝ)) t * ‖τs x‖ ≤ 1 * ‖τs x‖ :=
            mul_le_mul_of_nonneg_right hρmem.2 (norm_nonneg _)
        _ ≤ Rr := by linarith
    have hD0 := hbd0 x hxP _ hτball (wf x _) (hwf x hxP _ hτball).1 (hwf x hxP _ hτball).2
    have hnumV : f.secondDerivative.num.eval x ((l.at x).point t) ((s x).y t) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) ^ bnb.2 *
          bnb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x)
            (wf x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x)) := by
      rw [hz', hy']
      exact (CurvePoly.blowUp_eval_proved f.secondDerivative.num ch.a ch.kap ch.y0 ch.e ch.k x _ _ hτ').symm
    have hdenV : f.secondDerivative.den.eval x ((l.at x).point t) ((s x).y t) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) ^ bdb.2 *
          bdb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x)
            (wf x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x)) := by
      rw [hz', hy']
      exact (CurvePoly.blowUp_eval_proved f.secondDerivative.den ch.a ch.kap ch.y0 ch.e ch.k x _ _ hτ').symm
    have hwbeq : wb x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) =
        wf x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) :=
      hwfu x hxP _ hτball _ (hwb x hx _ hτball).1 (hwb x hx _ hτball).2
    have hbodyρ : F.body x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) =
        (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x) ^ extra * ((ch.e : ℂ) * cpt x ch.kap) *
          (bnb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x)
              (wf x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x)) /
            bdb.1.eval x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x)
              (wf x (((tailRho ch.e (1 - (tail.t₁ : ℝ)) t : ℝ) : ℂ) * τs x))) := by
      rw [hbody x _, hwbeq]
    unfold CurveFun.value
    exact tail_integrand (by omega) hnat hsub ht.2 hτs0 hD0 hnumV hdenV (hvel x hx) hbodyρ

end CatalanCore.Uniform.Decay.Machine
