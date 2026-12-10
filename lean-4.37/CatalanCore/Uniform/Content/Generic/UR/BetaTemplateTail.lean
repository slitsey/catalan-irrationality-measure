module

public import CatalanCore.Uniform.Content.Generic.UR.BetaPackage
public import CatalanCore.Uniform.Content.Generic.UR.BetaTemplate
public import CatalanCore.Uniform.Content.Generic.UR.BetaTemplateWF
public import CatalanCore.Uniform.Content.Machine.TailPeriodicCertificate2

/-! # Beta template: the shared tail emitter succeeds (BT-tail)

`betaTemplateOf S` compiles on one period of the reciprocal coordinate.  The subtrees (atoms, gain
expressions, type tree) are periodic scores (`PerGood`, S3).  The top of the template adds the
constant `-2 n` and selects the gain window by two affine guards whose sign polynomials have a
nonzero linear row; both decide on every span `w` with `U ≤ w.lower` provided the thresholds
`1/n` and `2/(n+q-g+h)` are `≤ U`.  A weaker certificate `WGood` (linear drift allowed, spans
`≥ U`) carries this top part.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

namespace TailCompiler

/-! ## Positivity of the period -/

theorem intPeriod_pos : ∀ I : IExpr, 0 < intPeriod I
  | .coefficient _ => Nat.one_pos
  | .floor a => by
    unfold intPeriod
    split_ifs
    · exact Nat.pos_of_ne_zero (Rat.den_nz _)
    · exact Nat.one_pos
  | .add a b => by simpa [intPeriod] using Nat.lcm_pos (intPeriod_pos a) (intPeriod_pos b)
  | .mul a b => by simpa [intPeriod] using Nat.lcm_pos (intPeriod_pos a) (intPeriod_pos b)
  | .neg a => by simpa [intPeriod] using intPeriod_pos a
  | .mod a m => by
    unfold intPeriod
    exact Nat.mul_pos (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left 1 m)) (intPeriod_pos a)

theorem guardPeriod_pos : ∀ g : Guard, 0 < guardPeriod g
  | .affine _ _ => Nat.one_pos
  | .integer a b _ => by simpa [guardPeriod] using Nat.lcm_pos (intPeriod_pos a) (intPeriod_pos b)
  | .and a b => by simpa [guardPeriod] using Nat.lcm_pos (guardPeriod_pos a) (guardPeriod_pos b)
  | .or a b => by simpa [guardPeriod] using Nat.lcm_pos (guardPeriod_pos a) (guardPeriod_pos b)
  | .not a => by simpa [guardPeriod] using guardPeriod_pos a

theorem scorePeriod_pos : ∀ E : GExpr, 0 < scorePeriod E
  | .affine _ _ _ => Nat.one_pos
  | .integer a => by simpa [scorePeriod] using intPeriod_pos a
  | .add a b => by simpa [scorePeriod] using Nat.lcm_pos (scorePeriod_pos a) (scorePeriod_pos b)
  | .min a b => by simpa [scorePeriod] using Nat.lcm_pos (scorePeriod_pos a) (scorePeriod_pos b)
  | .max a b => by simpa [scorePeriod] using Nat.lcm_pos (scorePeriod_pos a) (scorePeriod_pos b)
  | .scale _ a => by simpa [scorePeriod] using scorePeriod_pos a
  | .indexScale _ a => by simpa [scorePeriod] using scorePeriod_pos a
  | .choose g a b => by
    simpa [scorePeriod] using
      Nat.lcm_pos (guardPeriod_pos g) (Nat.lcm_pos (scorePeriod_pos a) (scorePeriod_pos b))
  | .sum l r body => by
    simpa [scorePeriod] using
      Nat.lcm_pos (Nat.lcm_pos (intPeriod_pos l) (intPeriod_pos r)) (scorePeriod_pos body)
  | .labels _ body => by simpa [scorePeriod] using scorePeriod_pos body
  | .residue a => by
    unfold scorePeriod
    exact Nat.pos_of_ne_zero (Rat.den_nz _)

/-! ## A weaker certificate: linear drift allowed, spans beyond `U` -/

/-- A score of the form `a·u + b` with constant `a` and `b` linear in the period index. -/
def LinScore (x : Score) : Prop := x.a.l = 0 ∧ x.a.q = 0 ∧ x.b.q = 0

theorem linScore_of_per {P : ℚ} {x : Score} (h : PerScore P x) : LinScore x :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem linScore_add {x y : Score} (hx : LinScore x) (hy : LinScore y) :
    LinScore (x.add y) := by
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hy
  simp only [LinScore, Score.add, Poly.add]
  exact ⟨by rw [a1, b1]; ring, by rw [a2, b2]; ring, by rw [a3, b3]; ring⟩

def WGood (P U : ℚ) (env : List Poly) (E : GExpr) : Prop :=
  ∀ w : Span, U ≤ w.lower → w.lower < w.upper → ∃ xs, scoreSeries P env w E = some xs ∧
    checkCover w.upper w.lower xs = true ∧ ∀ p ∈ xs, LinScore p.value

theorem WGood.ofPer {P U : ℚ} {env : List Poly} {E : GExpr} (h : PerGood P env E) :
    WGood P U env E := by
  intro w _ hw
  obtain ⟨xs, h1, h2, h3⟩ := h w hw
  exact ⟨xs, h1, h2, fun p hp => linScore_of_per (h3 p hp)⟩

theorem WGood.affine {P U : ℚ} {env : List Poly} {a b o : Coeff} {pa pb : Poly}
    (ha : coeffPoly env a = some pa) (hb : coeffPoly env b = some pb)
    (h : LinScore ⟨pa, pb⟩) : WGood P U env (.affine a b o) := by
  intro w _ hw
  refine ⟨onePiece w ⟨pa, pb⟩, by simp [scoreSeries, ha, hb], pcov_one w hw _, ?_⟩
  intro p hp
  simp only [onePiece, List.mem_singleton] at hp
  subst hp
  exact h

theorem WGood.add {P U : ℚ} {env : List Poly} {a b : GExpr}
    (ha : WGood P U env a) (hb : WGood P U env b) : WGood P U env (.add a b) := by
  intro w hU hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := ha w hU hw
  obtain ⟨ys, hys, hcy, hqy⟩ := hb w hU hw
  refine ⟨mapPieces (fun (x, y) => x.add y) (overlay xs ys), by simp [scoreSeries, hxs, hys],
    ?_, ?_⟩
  · rw [pcov_map]; exact poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact poverlay_prop LinScore LinScore (fun v => LinScore (v.1.add v.2))
      (fun u v hu hv => linScore_add hu hv) xs ys hqx hqy q hq

theorem WGood.chooseTrue {P U : ℚ} {env : List Poly} {g : Guard} {yes no : GExpr}
    (hg : ∀ w : Span, U ≤ w.lower → w.lower < w.upper →
      guardSeries P env w g = some [⟨w, true⟩])
    (hy : WGood P U env yes) : WGood P U env (.choose g yes no) := by
  intro w hU hw
  obtain ⟨ys, h1, h2, h3⟩ := hy w hU hw
  obtain ⟨zs, hzs, hcz, hqz⟩ := prefine_cov LinScore
    (fun w takeYes => if takeYes then scoreSeries P env w yes else scoreSeries P env w no)
    ([⟨w, true⟩] : Series Bool) w.lower w.upper (pcov_one w hw true) (by
      intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨ys, by simp [h1], h2, h3⟩)
  refine ⟨zs, ?_, hcz, hqz⟩
  simp only [scoreSeries, hg w hU hw]
  exact hzs

theorem WGood.chooseFalse {P U : ℚ} {env : List Poly} {g : Guard} {yes no : GExpr}
    (hg : ∀ w : Span, U ≤ w.lower → w.lower < w.upper →
      guardSeries P env w g = some [⟨w, false⟩])
    (hn : WGood P U env no) : WGood P U env (.choose g yes no) := by
  intro w hU hw
  obtain ⟨ys, h1, h2, h3⟩ := hn w hU hw
  obtain ⟨zs, hzs, hcz, hqz⟩ := prefine_cov LinScore
    (fun w takeYes => if takeYes then scoreSeries P env w yes else scoreSeries P env w no)
    ([⟨w, false⟩] : Series Bool) w.lower w.upper (pcov_one w hw false) (by
      intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨ys, by simp [h1], h2, h3⟩)
  refine ⟨zs, ?_, hcz, hqz⟩
  simp only [scoreSeries, hg w hU hw]
  exact hzs

theorem wsumSeries_good {α : Type} (U : ℚ) (w : Span) (hw : w.lower < w.upper)
    (f : α → Option (Series Score))
    (hf : ∀ a, ∃ xs, f a = some xs ∧ checkCover w.upper w.lower xs = true ∧
      ∀ p ∈ xs, LinScore p.value) :
    ∀ l : List α, ∃ xs, sumSeries w f l = some xs ∧ checkCover w.upper w.lower xs = true ∧
      ∀ p ∈ xs, LinScore p.value
  | [] => by
    refine ⟨onePiece w Score.zero, by simp [sumSeries], pcov_one w hw _, ?_⟩
    intro p hp
    simp only [onePiece, List.mem_singleton] at hp
    subst hp
    simp [LinScore, Score.zero, Poly.zero]
  | a :: as => by
    obtain ⟨xs, hxs, hcx, hqx⟩ := hf a
    obtain ⟨ys, hys, hcy, hqy⟩ := wsumSeries_good U w hw f hf as
    refine ⟨mapPieces (fun (x, y) => x.add y) (overlay xs ys), by simp [sumSeries, hxs, hys],
      ?_, ?_⟩
    · rw [pcov_map]; exact poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact poverlay_prop LinScore LinScore (fun v => LinScore (v.1.add v.2))
        (fun u v hu hv => linScore_add hu hv) xs ys hqx hqy q hq

theorem WGood.sum {P U : ℚ} {env : List Poly} {lo hi : IExpr} {body : GExpr} {d : ℤ}
    (hlo : IntGood P env lo d) (hhi : IntGood P env hi d)
    (hb : ∀ k : ℤ, WGood P U (⟨(k : ℚ), (d : ℚ), 0⟩ :: env) body) :
    WGood P U env (.sum lo hi body) := by
  intro w hU hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := hlo w hw
  obtain ⟨ys, hys, hcy, hqy⟩ := hhi w hw
  have hov := poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
  have hprop := poverlay_prop (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun v => (∃ z : ℤ, v.1 = ⟨(z : ℚ), (d : ℚ), 0⟩) ∧ ∃ z : ℤ, v.2 = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun u v hu hv => ⟨hu, hv⟩) xs ys hqx hqy
  obtain ⟨zs, hzs, hcz, hqz⟩ := prefine_cov LinScore
    (fun w (p : Poly × Poly) => do
      let (l, d') ← p.1.readShift
      let (r, e) ← p.2.readShift
      if d' ≠ e then none else
        sumSeries w (fun k : ℤ => scoreSeries P (⟨(k : ℚ), (d' : ℚ), 0⟩ :: env) w body)
          (GExpr.indices l r))
    (overlay xs ys) w.lower w.upper hov (by
      intro x hx
      have hb' := (pcov_bounds _ _ _ hov).2 x hx
      obtain ⟨⟨z1, h1⟩, ⟨z2, h2⟩⟩ := hprop x hx
      obtain ⟨ss, hss, hsc, hsq⟩ := wsumSeries_good U x.span hb'.2.2
        (fun k : ℤ => scoreSeries P (⟨(k : ℚ), (d : ℚ), 0⟩ :: env) x.span body)
        (fun k => hb k x.span (hU.trans hb'.1) hb'.2.2) (GExpr.indices z1 z2)
      refine ⟨ss, ?_, hsc, hsq⟩
      rw [h1, h2]
      simp [readShift_int, hss])
  refine ⟨zs, ?_, hcz, hqz⟩
  simp only [scoreSeries, hxs, hys, Option.bind_eq_bind, Option.bind_some]
  exact hzs

/-! ## Integer products by a constant -/

theorem IntGood.mulConst {P : ℚ} {env : List Poly} {x : IExpr} {d : ℤ} (c : ℤ)
    (hx : IntGood P env x d) :
    IntGood P env (.mul (.coefficient (.constant c)) x) (c * d) := by
  intro w hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := hx w hw
  have hov : checkCover w.upper w.lower (overlay (onePiece w (Poly.const (c : ℚ))) xs) = true :=
    poverlay_cov (onePiece w (Poly.const (c : ℚ))) xs w.lower w.lower w.upper
      (pcov_one w hw _) le_rfl hcx
  have hprop := poverlay_prop (fun v : Poly => v = Poly.const (c : ℚ))
    (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun v => v.1 = Poly.const (c : ℚ) ∧ ∃ z : ℤ, v.2 = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun u v hu hv => ⟨hu, hv⟩) (onePiece w (Poly.const (c : ℚ))) xs
    (by intro x hx; simp only [onePiece, List.mem_singleton] at hx; subst hx; rfl)
    (fun y hy => hqx y hy)
  obtain ⟨zs, hzs, hcz, hqz⟩ := prefine_cov (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), ((c * d : ℤ) : ℚ), 0⟩)
    (fun w (p : Poly × Poly) => (p.1.mul p.2).map (onePiece w))
    (overlay (onePiece w (Poly.const (c : ℚ))) xs) w.lower w.upper hov (by
      intro x hx
      have hb' := (pcov_bounds _ _ _ hov).2 x hx
      obtain ⟨h1, z, h2⟩ := hprop x hx
      have hm : (x.value.1.mul x.value.2) = some ⟨((c * z : ℤ) : ℚ), ((c * d : ℤ) : ℚ), 0⟩ := by
        rw [h1, h2]
        simp [Poly.mul, Poly.const]
      refine ⟨onePiece x.span ⟨((c * z : ℤ) : ℚ), ((c * d : ℤ) : ℚ), 0⟩, ?_, pcov_one _ hb'.2.2 _, ?_⟩
      · simp [hm]
      · intro p hp
        simp only [onePiece, List.mem_singleton] at hp
        subst hp
        exact ⟨c * z, rfl⟩)
  refine ⟨zs, ?_, hcz, hqz⟩
  simp only [integerSeries, hxs, indexPoly, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  exact hzs

theorem IntGood.drift_eq {P : ℚ} {env : List Poly} {x : IExpr} {d e : ℤ}
    (h : IntGood P env x d) (he : d = e) : IntGood P env x e := he ▸ h

/-! ## Phase decisions with a nonzero linear row -/

theorem wseam_none_of_nonneg (f : PhaseAffine) (s : Span) (h0 : 0 ≤ f.atQ s.lower)
    (h1 : 0 ≤ f.atQ s.upper) : f.seam s = none := by
  unfold PhaseAffine.seam
  by_cases hz : f.slope = 0
  · simp [hz]
  · simp only [hz, if_false]
    split_ifs with hc
    · exfalso
      simp only [PhaseAffine.atQ] at h0 h1
      have hv : f.slope * (-f.intercept / f.slope) = -f.intercept := by field_simp
      rcases lt_or_gt_of_ne hz with hn | hp
      · have := mul_lt_mul_of_neg_left hc.2 hn
        linarith
      · have := mul_lt_mul_of_pos_left hc.1 hp
        linarith
    · rfl

theorem wseam_none_of_nonpos (f : PhaseAffine) (s : Span) (h0 : f.atQ s.lower ≤ 0)
    (h1 : f.atQ s.upper ≤ 0) : f.seam s = none := by
  unfold PhaseAffine.seam
  by_cases hz : f.slope = 0
  · simp [hz]
  · simp only [hz, if_false]
    split_ifs with hc
    · exfalso
      simp only [PhaseAffine.atQ] at h0 h1
      have hv : f.slope * (-f.intercept / f.slope) = -f.intercept := by field_simp
      rcases lt_or_gt_of_ne hz with hn | hp
      · have := mul_lt_mul_of_neg_left hc.1 hn
        linarith
      · have := mul_lt_mul_of_pos_left hc.2 hp
        linarith
    · rfl

theorem wdecisions_single (a : PhaseSigns) (w : Span) (strict : Bool) (b : Bool)
    (hseam : ∀ r ∈ a.rows, r.seam w = none) (hd : a.decision w strict = some b) :
    a.decisions w strict = some [⟨w, b⟩] := by
  obtain ⟨l, u⟩ := w
  unfold PhaseSigns.decisions
  have h0 : a.rows.filterMap (PhaseAffine.seam ⟨l, u⟩) = [] :=
    List.filterMap_eq_nil_iff.mpr hseam
  rw [h0]
  simp [betweenSeams, traverse, hd]

theorem wdecision_true (z : Score) (P : ℚ) (w : Span) (hl : LinScore z)
    (h0 : 0 ≤ z.b.c + z.a.c * w.lower) (h1 : 0 ≤ z.b.c + z.a.c * w.upper)
    (hd : 0 ≤ z.b.l + P * z.a.c) : (z.signs P).decision w false = some true := by
  obtain ⟨l1, l2, l3⟩ := hl
  have hrows : ((z.signs P).rows).all (fun b => b.nonnegOver w) = true := by
    simp [Score.signs, PhaseSigns.rows, PhaseAffine.nonnegOver, PhaseAffine.atQ, l1, l2, l3,
      h0, h1, hd]
  unfold PhaseSigns.decision
  simp [hrows]

theorem wdecision_false (z : Score) (P : ℚ) (w : Span) (hl : LinScore z)
    (h0 : z.b.c + z.a.c * w.lower ≤ 0) (h1 : z.b.c + z.a.c * w.upper ≤ 0)
    (hd : z.b.l + P * z.a.c ≤ 0) : (z.signs P).decision w true = some false := by
  obtain ⟨l1, l2, l3⟩ := hl
  have hrows : ((z.signs P).rows).all (fun b => b.nonposOver w) = true := by
    simp [Score.signs, PhaseSigns.rows, PhaseAffine.nonposOver, PhaseAffine.atQ, l1, l2, l3,
      h0, h1, hd]
  have hpos : (z.signs P).constant.posInside w = false := by
    simp [Score.signs, PhaseAffine.posInside, PhaseAffine.nonnegOver, PhaseAffine.atQ,
      not_lt.mpr h0, not_lt.mpr h1]
  unfold PhaseSigns.decision
  simp [hrows, hpos]

theorem wrows_seam (z : Score) (P : ℚ) (w : Span) (hl : LinScore z)
    (hc : (z.signs P).constant.seam w = none) : ∀ r ∈ (z.signs P).rows, r.seam w = none := by
  obtain ⟨l1, l2, l3⟩ := hl
  intro r hr
  simp only [Score.signs, PhaseSigns.rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hc
  · exact pzero_seam w _ l1
  · exact pzero_seam w _ l2
  · exact pzero_seam w _ rfl

theorem guardSeries_affine_true {P : ℚ} {env : List Poly} {w : Span} (hw : w.lower < w.upper)
    {a : Affine} {z : Score} (hz : guardScore env a = some z) (hl : LinScore z)
    (hac : 0 ≤ z.a.c) (h0 : 0 ≤ z.b.c + z.a.c * w.lower) (hd : 0 ≤ z.b.l + P * z.a.c) :
    guardSeries P env w (.affine a false) = some [⟨w, true⟩] := by
  have h1 : 0 ≤ z.b.c + z.a.c * w.upper := by
    nlinarith [mul_le_mul_of_nonneg_left hw.le hac]
  have hc : (z.signs P).constant.seam w = none :=
    wseam_none_of_nonneg _ w (by simpa [Score.signs, PhaseAffine.atQ] using h0)
      (by simpa [Score.signs, PhaseAffine.atQ] using h1)
  have := wdecisions_single _ w false true (wrows_seam z P w hl hc) (wdecision_true z P w hl h0 h1 hd)
  simp only [guardSeries, hz]
  exact this

theorem guardSeries_affine_false {P : ℚ} {env : List Poly} {w : Span} (hw : w.lower < w.upper)
    {a : Affine} {z : Score} (hz : guardScore env a = some z) (hl : LinScore z)
    (hac : z.a.c ≤ 0) (h0 : z.b.c + z.a.c * w.lower ≤ 0) (hd : z.b.l + P * z.a.c ≤ 0) :
    guardSeries P env w (.affine a true) = some [⟨w, false⟩] := by
  have h1 : z.b.c + z.a.c * w.upper ≤ 0 := by
    nlinarith [mul_le_mul_of_nonpos_left hw.le hac]
  have hc : (z.signs P).constant.seam w = none :=
    wseam_none_of_nonpos _ w (by simpa [Score.signs, PhaseAffine.atQ] using h0)
      (by simpa [Score.signs, PhaseAffine.atQ] using h1)
  have := wdecisions_single _ w true false (wrows_seam z P w hl hc) (wdecision_false z P w hl h0 h1 hd)
  simp only [guardSeries, hz]
  exact this

theorem guardSeries_and_true {P : ℚ} {env : List Poly} {w : Span} (hw : w.lower < w.upper)
    {a b : Guard} (ha : guardSeries P env w a = some [⟨w, true⟩])
    (hb : guardSeries P env w b = some [⟨w, true⟩]) :
    guardSeries P env w (.and a b) = some [⟨w, true⟩] := by
  obtain ⟨l, u⟩ := w
  have h1 : ¬ u ≤ l := not_le.mpr hw
  simp [guardSeries, ha, hb, overlay, overlayRow, mapPieces, h1]

end TailCompiler

private theorem wtraverse_exists {α β : Type} (xs : List α) (f : α → Option β)
    (h : ∀ a ∈ xs, ∃ b, f a = some b) : ∃ ys, TailCompiler.traverse f xs = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨ys, hys⟩ := ih (fun c hc => h c (List.mem_cons_of_mem a hc))
    exact ⟨b :: ys, by simp [TailCompiler.traverse, hb, hys]⟩

/-- A linear-drift certificate (spans start at `U`) suffices for the shared emitter. -/
theorem GExpr.tailEmit_ne_none_of_wGood (E : GExpr) (X : ℚ)
    (h : TailCompiler.WGood (((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ))
      (Max.max (((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ)) (1 / X)) [] E) :
    E.tailEmit X ≠ none := by
  have hP : (1 : ℚ) ≤ ((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ) := by
    exact_mod_cast Nat.le_max_left _ _
  unfold GExpr.tailEmit
  generalize ((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ) = P at h hP ⊢
  have hw : (Max.max P (1 / X)) < Max.max P (1 / X) + P := by linarith
  obtain ⟨xs, hxs, hcov, hper⟩ := h ⟨Max.max P (1 / X), Max.max P (1 / X) + P⟩ le_rfl hw
  obtain ⟨ts, hts⟩ := wtraverse_exists xs (TailCompiler.checkLeaf P) (by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hper a ha
    have hc : a.value.a.q = 0 ∧ a.value.a.l / P + a.value.b.q / (P * P) = 0 := by
      refine ⟨h2, ?_⟩
      rw [h1, h3]; simp
    dsimp only [TailCompiler.checkLeaf]
    rw [if_pos hc]
    exact ⟨_, rfl⟩)
  dsimp only at hcov
  simp only [hxs, Option.bind_eq_bind, Option.bind_some, hcov, ite_true, hts, ne_eq,
    reduceCtorEq, not_false_eq_true]

/-! ## The template -/

section beta

open TailCompiler

variable (S : BetaScheme)

/-- `P * slope_k` is an integer for each of the seven forms. -/
def BetaInt (P : ℚ) : Prop := ∀ κ : Fin 7, ∃ z : ℤ, P * betaSlope S κ = z

/-- The drift `P * slope_k` of the `k`th bound index. -/
def betaD (P : ℚ) (κ : Fin 7) : ℤ := (P * betaSlope S κ).num

theorem betaD_cast {P : ℚ} (h : BetaInt S P) (κ : Fin 7) :
    ((betaD S P κ : ℤ) : ℚ) = P * betaSlope S κ := by
  obtain ⟨z, hz⟩ := h κ
  unfold betaD
  rw [hz]
  simp

theorem coeffPoly_betaC (env : List Poly) (r : ℚ) : coeffPoly env (betaC r) = some ⟨r, 0, 0⟩ := by
  simp [betaC, coeffPoly, indexPoly, Poly.scale, Poly.const]

theorem floorData_const (P : ℚ) (env : List Poly) (i s o : ℚ) (z : ℤ) (hz : P * s = z) :
    floorData P env (⟨.reciprocal, ⟨i, .constant 1⟩, ⟨s, .constant 1⟩, ⟨o, .constant 1⟩⟩ : Affine) =
      some (i, s, z) := by
  have h1 : coeffPoly env (⟨i, .constant 1⟩ : Coeff) = some ⟨i, 0, 0⟩ := by
    simp [coeffPoly, indexPoly, Poly.scale, Poly.const]
  have h2 : coeffPoly env (⟨s, .constant 1⟩ : Coeff) = some ⟨s, 0, 0⟩ := by
    simp [coeffPoly, indexPoly, Poly.scale, Poly.const]
  simp [floorData, h1, h2, Poly.isConstant, hz, readInt_intCast]

theorem floorData_betaForm {P : ℚ} (h : BetaInt S P) (env : List Poly) (κ : Fin 7) :
    floorData P env (betaForm S κ).toAffine = some (betaIcpt κ, betaSlope S κ, betaD S P κ) :=
  floorData_const P env _ _ _ _ (betaD_cast S h κ).symm

theorem intGood_betaFloor {P : ℚ} (h : BetaInt S P) (env : List Poly) (κ : Fin 7) :
    IntGood P env (.floor (betaForm S κ).toAffine) (betaD S P κ) :=
  IntGood.floor (floorData_betaForm S h env κ)

/-! ### Periodic subtrees -/

theorem perGood_betaAff (P : ℚ) (env : List Poly) (b c : ℚ) : PerGood P env (betaAff 0 b c) :=
  PerGood.affine (coeffPoly_betaC env 0) (coeffPoly_betaC env b) (by simp [PerScore])

theorem perGood_betaZeroE (P : ℚ) (env : List Poly) : PerGood P env betaZeroE :=
  perGood_betaAff P env 0 0

theorem perGood_betaRes {P : ℚ} (h : BetaInt S P) (env : List Poly) (κ : Fin 7) :
    PerGood P env (betaRes S κ) :=
  PerGood.residue (floorData_betaForm S h env κ)

theorem perGood_betaSumE (P : ℚ) (env : List Poly) :
    ∀ l : List GExpr, (∀ e ∈ l, PerGood P env e) → PerGood P env (betaSumE l)
  | [], _ => perGood_betaZeroE P env
  | a :: l, h => PerGood.add (h a List.mem_cons_self)
      (perGood_betaSumE P env l (fun e he => h e (List.mem_cons_of_mem a he)))

theorem perGood_betaEndE {P : ℚ} (h : BetaInt S P) (env : List Poly) (π : List (Fin 4)) (k : ℕ) :
    PerGood P env (betaEndE S π k) := by
  unfold betaEndE
  split_ifs
  · exact perGood_betaZeroE P env
  · exact perGood_betaAff P env 1 0
  · exact perGood_betaRes S h env _

theorem perGood_betaLenE {P : ℚ} (h : BetaInt S P) (env : List Poly) (π : List (Fin 4))
    (i : Fin 5) : PerGood P env (betaLenE S π i) :=
  PerGood.add (perGood_betaEndE S h env π _) (PerGood.scale _ (perGood_betaEndE S h env π _))

theorem perGood_betaScE {P : ℚ} (h : BetaInt S P) (env : List Poly) (c : BetaSC) :
    PerGood P env (betaScE S c) :=
  PerGood.add (perGood_betaAff P env _ 0) (PerGood.scale _ (perGood_betaRes S h env _))

theorem perGood_betaBoundE {P : ℚ} (h : BetaInt S P) (env : List Poly) (j : Fin 4) :
    PerGood P env (betaBoundE S j) := by
  fin_cases j
  · exact perGood_betaScE S h env _
  · exact perGood_betaScE S h env _
  · exact perGood_betaScE S h env _
  · exact perGood_betaAff P env _ _

theorem perGood_betaAtomExpr {P : ℚ} (h : BetaInt S P) (env : List Poly) (π : List (Fin 4))
    (A : BetaEulerAtom) : PerGood P env (betaAtomExpr S π A) := by
  unfold betaAtomExpr
  apply perGood_betaSumE
  simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_ofFn_iff, and_assoc]
  refine ⟨perGood_betaAff P env _ 0, fun i => PerGood.scale _ (perGood_betaLenE S h env π i),
    fun j => PerGood.scale _ (perGood_betaBoundE S h env j)⟩

theorem perGood_betaGainExpr {P : ℚ} (h : BetaInt S P) (env : List Poly) (d : ℕ)
    (π : List (Fin 4)) (σ : List (Fin 3)) : PerGood P env (betaGainExpr S d π σ) := by
  have key : ∀ l : List BetaAtomIdx, PerGood P env (l.foldr (fun a acc =>
      GExpr.max (betaAtomExpr S π (betaIdxAtom ⟨d, betaActiveAfter π, σ⟩ a)) acc) betaZeroE) := by
    intro l
    induction l with
    | nil => exact perGood_betaZeroE P env
    | cons a l ih => exact PerGood.max (perGood_betaAtomExpr S h env π _) ih
  unfold betaGainExpr
  exact key _

/-! ### The polynomial environment of the seven floors and the guards -/

/-- The environment of the seven bound indices (innermost first), as polynomials in the period
index: `k_κ` with drift `P * slope_κ`. -/
def betaPE (P : ℚ) (ks : Fin 7 → ℤ) : List Poly :=
  [⟨(ks 6 : ℚ), (betaD S P 6 : ℚ), 0⟩, ⟨(ks 5 : ℚ), (betaD S P 5 : ℚ), 0⟩,
    ⟨(ks 4 : ℚ), (betaD S P 4 : ℚ), 0⟩, ⟨(ks 3 : ℚ), (betaD S P 3 : ℚ), 0⟩,
    ⟨(ks 2 : ℚ), (betaD S P 2 : ℚ), 0⟩, ⟨(ks 1 : ℚ), (betaD S P 1 : ℚ), 0⟩,
    ⟨(ks 0 : ℚ), (betaD S P 0 : ℚ), 0⟩]

theorem betaPE_get (P : ℚ) (ks : Fin 7 → ℤ) (κ : Fin 7) :
    (betaPE S P ks)[6 - κ.val]?.getD Poly.zero = ⟨(ks κ : ℚ), (betaD S P κ : ℚ), 0⟩ := by
  fin_cases κ <;> simp [betaPE]

theorem guardGood_true (P : ℚ) (env : List Poly) : GuardGood P env betaTrueGuard := by
  refine GuardGood.affine (z := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩) ?_ ?_
  · simp [guardScore, betaTrueGuard, coeffPoly, indexPoly, Poly.scale, Poly.const]
  · simp [PerScore]

theorem guardGood_chain {P : ℚ} {env : List Poly} {α : Type} (g : α → α → Guard)
    (hg : ∀ a b, GuardGood P env (g a b)) : ∀ l : List α, GuardGood P env (betaChainGuard g l)
  | [] => guardGood_true P env
  | [_] => guardGood_true P env
  | a :: b :: rest => GuardGood.and (hg a b) (guardGood_chain g hg (b :: rest))

theorem guardGood_betaCmp {P : ℚ} (hP : BetaInt S P) (ks : Fin 7 → ℤ) (x y : BetaSC)
    (strict : Bool) : GuardGood P (betaPE S P ks) (betaCmp S x y strict) := by
  have hdx := betaD_cast S hP x.κ
  have hdy := betaD_cast S hP y.κ
  have hx := betaPE_get S P ks x.κ
  have hy := betaPE_get S P ks y.κ
  obtain ⟨z, hz⟩ : ∃ z, guardScore (betaPE S P ks) (betaCmpAff S x y) = some z := by
    simp [guardScore, betaCmpAff, coeffPoly, indexPoly, hx, hy, Poly.mul, Poly.add, Poly.scale,
      Poly.const]
  refine GuardGood.affine hz ?_
  simp [guardScore, betaCmpAff, coeffPoly, indexPoly, hx, hy, Poly.mul, Poly.add, Poly.scale,
    Poly.const] at hz
  subst hz
  refine ⟨by simp, by simp, by simp, ?_⟩
  simp
  linear_combination (-(y.ε : ℚ)) * hdy + (x.ε : ℚ) * hdx

theorem guardGood_betaCut {P : ℚ} (hP : BetaInt S P) (ks : Fin 7 → ℤ) (π : List (Fin 4)) :
    GuardGood P (betaPE S P ks) (betaCutGuard S π) :=
  guardGood_chain _ (fun a b => guardGood_betaCmp S hP ks _ _ _) π

theorem guardGood_betaPlus {P : ℚ} (hP : BetaInt S P) (ks : Fin 7 → ℤ) (σ : List (Fin 3)) :
    GuardGood P (betaPE S P ks) (betaPlusGuard S σ) :=
  guardGood_chain _ (fun a b => guardGood_betaCmp S hP ks _ _ _) σ

theorem intGood_betaDimI {P : ℚ} (hP : BetaInt S P) (env : List Poly) :
    IntGood P env (betaDimI S) 0 := by
  have f := intGood_betaFloor S hP env
  have h5 : IntGood P env (.coefficient (.constant 5)) 0 :=
    IntGood.coefficient (z := 5) (d := 0) (by simp [indexPoly, Poly.const])
  have h2 : IntGood P env (.coefficient (.constant 2)) 0 :=
    IntGood.coefficient (z := 2) (d := 0) (by simp [indexPoly, Poly.const])
  have := IntGood.add h5 (IntGood.add (IntGood.mulConst 2 (f 3)) (IntGood.add (IntGood.neg (f 1))
    (IntGood.add (IntGood.neg (IntGood.mulConst 2 (f 2))) (IntGood.add (f 0) (IntGood.add (f 4)
      (IntGood.add (IntGood.neg (f 5)) (IntGood.neg (f 6))))))))
  refine IntGood.drift_eq this ?_
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [betaD_cast S hP]
  simp [betaSlope, BetaScheme.Hdeg, BetaScheme.C, BetaScheme.L, BetaScheme.A]
  try ring

theorem guardGood_betaDim {P : ℚ} (hP : BetaInt S P) (env : List Poly) (d : ℕ) :
    GuardGood P env (betaDimGuard S d) := by
  have hI := intGood_betaDimI S hP env
  have hc : IntGood P env (.coefficient (.constant (d : ℤ))) 0 :=
    IntGood.coefficient (z := (d : ℤ)) (d := 0) (by simp [indexPoly, Poly.const])
  exact GuardGood.and (GuardGood.integer hc hI) (GuardGood.integer hI hc)

theorem perGood_betaSelect {P : ℚ} {env : List Poly} {α : Type} (g : α → Guard) (f : α → GExpr)
    (hg : ∀ a, GuardGood P env (g a)) (hf : ∀ a, PerGood P env (f a)) :
    ∀ l : List α, PerGood P env (betaSelect g f l)
  | [] => perGood_betaZeroE P env
  | a :: l => PerGood.choose (hg a) (hf a) (perGood_betaSelect g f hg hf l)

theorem perGood_betaTypeTree {P : ℚ} (hP : BetaInt S P) (ks : Fin 7 → ℤ)
    (leaf : ℕ → List (Fin 4) → List (Fin 3) → GExpr)
    (hleaf : ∀ d π σ, PerGood P (betaPE S P ks) (leaf d π σ)) :
    PerGood P (betaPE S P ks) (betaTypeTree S leaf) :=
  perGood_betaSelect _ _ (fun d => guardGood_betaDim S hP _ d) (fun d =>
    perGood_betaSelect _ _ (fun π => guardGood_betaCut S hP ks π) (fun π =>
      perGood_betaSelect _ _ (fun σ => guardGood_betaPlus S hP ks σ) (fun σ => hleaf d π σ)
        betaPlusOrders) betaCutOrders) betaDims

/-! ### The top of the template -/

theorem guardSeries_betaAbove {P U : ℚ} (hH : 0 < S.Hdeg) (hP0 : 0 ≤ P) (hU : 1 / S.Hdeg ≤ U)
    (env : List Poly) (w : Span) (hU' : U ≤ w.lower) (hw : w.lower < w.upper) :
    guardSeries P env w (betaAboveGuard S) = some [⟨w, false⟩] := by
  have hz : guardScore env ⟨.physical, betaC (-S.Hdeg), betaC 1, betaC 0⟩ =
      some ⟨⟨-S.Hdeg, 0, 0⟩, ⟨1, 0, 0⟩⟩ := by
    simp [guardScore, coeffPoly_betaC]
  have h1 : 1 ≤ w.lower * S.Hdeg := (div_le_iff₀ hH).mp (hU.trans hU')
  unfold betaAboveGuard
  refine guardSeries_affine_false hw hz ⟨rfl, rfl, rfl⟩ (by dsimp only; linarith) ?_ ?_
  · dsimp only; nlinarith
  · dsimp only; nlinarith [mul_nonneg hP0 hH.le]

theorem guardSeries_betaWindow {P U : ℚ} (hn0 : 0 ≤ S.n) (hC0 : 0 ≤ S.n + S.q - S.g + S.h)
    (hP0 : 0 ≤ P) (hn : 1 ≤ S.n * U) (hC : 2 ≤ (S.n + S.q - S.g + S.h) * U)
    (env : List Poly) (w : Span) (hU' : U ≤ w.lower) (hw : w.lower < w.upper) :
    guardSeries P env w (betaWindowGuard S) = some [⟨w, true⟩] := by
  have hz1 : guardScore env ⟨.physical, betaC S.n, betaC (-1), betaC 0⟩ =
      some ⟨⟨S.n, 0, 0⟩, ⟨-1, 0, 0⟩⟩ := by
    simp [guardScore, coeffPoly_betaC]
  have hz2 : guardScore env ⟨.physical, betaC (S.n + S.q - S.g + S.h), betaC (-2), betaC 0⟩ =
      some ⟨⟨S.n + S.q - S.g + S.h, 0, 0⟩, ⟨-2, 0, 0⟩⟩ := by
    simp [guardScore, coeffPoly_betaC]
  unfold betaWindowGuard
  refine guardSeries_and_true hw ?_ ?_
  · refine guardSeries_affine_true hw hz1 ⟨rfl, rfl, rfl⟩ (by dsimp only; exact hn0) ?_ ?_
    · dsimp only; nlinarith [mul_le_mul_of_nonneg_left hU' hn0]
    · dsimp only; nlinarith [mul_nonneg hP0 hn0]
  · refine guardSeries_affine_true hw hz2 ⟨rfl, rfl, rfl⟩ (by dsimp only; exact hC0) ?_ ?_
    · dsimp only; nlinarith [mul_le_mul_of_nonneg_left hU' hC0]
    · dsimp only; nlinarith [mul_nonneg hP0 hC0]

theorem wgood_betaTop {P U : ℚ} (hP : BetaInt S P) (hP0 : 0 ≤ P) (hH : 0 < S.Hdeg)
    (hU : 1 / S.Hdeg ≤ U) (hn0 : 0 ≤ S.n) (hC0 : 0 ≤ S.n + S.q - S.g + S.h)
    (hn : 1 ≤ S.n * U) (hC : 2 ≤ (S.n + S.q - S.g + S.h) * U) (ks : Fin 7 → ℤ) :
    WGood P U (betaPE S P ks)
      (.choose (betaAboveGuard S) betaZeroE
        (.choose (betaWindowGuard S)
          (.add (betaAff (-2 * S.n) 0 0) (betaTypeTree S fun d π σ => betaGainExpr S d π σ))
          (.scale (-1) (betaPoleExpr S)))) :=
  WGood.chooseFalse (fun w hU' hw => guardSeries_betaAbove S hH hP0 hU _ w hU' hw)
    (WGood.chooseTrue (fun w hU' hw => guardSeries_betaWindow S hn0 hC0 hP0 hn hC _ w hU' hw)
      (WGood.add (WGood.affine (coeffPoly_betaC _ _) (coeffPoly_betaC _ _) ⟨rfl, rfl, rfl⟩)
        (WGood.ofPer (perGood_betaTypeTree S hP ks _
          (fun d π σ => perGood_betaGainExpr S hP _ d π σ)))))

theorem wgood_betaBind {P U : ℚ} (hP : BetaInt S P) {E : GExpr}
    (h : ∀ k0 k1 k2 k3 k4 k5 k6 : ℤ, WGood P U (betaPE S P ![k0, k1, k2, k3, k4, k5, k6]) E) :
    WGood P U [] (betaBind S E) := by
  unfold betaBind
  refine WGood.sum (intGood_betaFloor S hP _ 0) (intGood_betaFloor S hP _ 0) (fun k0 => ?_)
  refine WGood.sum (intGood_betaFloor S hP _ 1) (intGood_betaFloor S hP _ 1) (fun k1 => ?_)
  refine WGood.sum (intGood_betaFloor S hP _ 2) (intGood_betaFloor S hP _ 2) (fun k2 => ?_)
  refine WGood.sum (intGood_betaFloor S hP _ 3) (intGood_betaFloor S hP _ 3) (fun k3 => ?_)
  refine WGood.sum (intGood_betaFloor S hP _ 4) (intGood_betaFloor S hP _ 4) (fun k4 => ?_)
  refine WGood.sum (intGood_betaFloor S hP _ 5) (intGood_betaFloor S hP _ 5) (fun k5 => ?_)
  refine WGood.sum (intGood_betaFloor S hP _ 6) (intGood_betaFloor S hP _ 6) (fun k6 => ?_)
  exact h k0 k1 k2 k3 k4 k5 k6

/-! ### The period of the template -/

/-- The emitter's period of the Beta template. -/
def betaTailP : ℚ := (((Max.max 1 (scorePeriod (betaTemplateOf S)) : ℕ)) : ℚ)

/-- The start of the emitted period. -/
def betaTailU : ℚ := Max.max (betaTailP S) (1 / S.Hdeg)

theorem dvd_lcm_l {a b c : ℕ} (h : a ∣ b) : a ∣ Nat.lcm b c := h.trans (Nat.dvd_lcm_left b c)

theorem dvd_lcm_r {a b c : ℕ} (h : a ∣ c) : a ∣ Nat.lcm b c := h.trans (Nat.dvd_lcm_right b c)

theorem betaBind_den_dvd (E : GExpr) (κ : Fin 7) :
    (betaSlope S κ).den ∣ scorePeriod (betaBind S E) := by
  fin_cases κ
  · exact dvd_lcm_l (dvd_lcm_l dvd_rfl)
  · exact dvd_lcm_r (dvd_lcm_l (dvd_lcm_l dvd_rfl))
  · exact dvd_lcm_r (dvd_lcm_r (dvd_lcm_l (dvd_lcm_l dvd_rfl)))
  · exact dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_l (dvd_lcm_l dvd_rfl))))
  · exact dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_l (dvd_lcm_l dvd_rfl)))))
  · exact dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_l (dvd_lcm_l dvd_rfl))))))
  · exact dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_r (dvd_lcm_l
      (dvd_lcm_l dvd_rfl)))))))

theorem betaInt_tailP : BetaInt S (betaTailP S) := by
  intro κ
  have hpos : 0 < scorePeriod (betaTemplateOf S) := scorePeriod_pos _
  have hd : (betaSlope S κ).den ∣ scorePeriod (betaTemplateOf S) := betaBind_den_dvd S _ κ
  obtain ⟨m, hm'⟩ := hd
  have hmax : (Max.max 1 (scorePeriod (betaTemplateOf S)) : ℕ) = scorePeriod (betaTemplateOf S) :=
    max_eq_right hpos
  refine ⟨(m : ℤ) * (betaSlope S κ).num, ?_⟩
  unfold betaTailP
  rw [hmax, hm']
  have := Rat.mul_den_eq_num (betaSlope S κ)
  push_cast
  calc ((betaSlope S κ).den : ℚ) * m * betaSlope S κ
      = m * (betaSlope S κ * (betaSlope S κ).den) := by ring
    _ = m * (betaSlope S κ).num := by rw [this]

theorem one_le_n_mul {P : ℚ} (hP : BetaInt S P) (hP0 : 0 < P) (hn : 0 < S.n) :
    1 ≤ P * S.n := by
  obtain ⟨z2, h2⟩ := hP 2
  obtain ⟨z0, h0⟩ := hP 0
  obtain ⟨z4, h4⟩ := hP 4
  simp [betaSlope] at h0 h2 h4
  have hz : P * S.n = ((z2 - z0 - z4 : ℤ) : ℚ) := by
    rw [S.n_eq]
    push_cast
    linear_combination h2 - h0 - h4
  have hpos : (0 : ℚ) < ((z2 - z0 - z4 : ℤ) : ℚ) := by rw [← hz]; positivity
  have h1 : (1 : ℤ) ≤ z2 - z0 - z4 := by
    have : (0 : ℤ) < z2 - z0 - z4 := by exact_mod_cast hpos
    omega
  rw [hz]
  exact_mod_cast h1

theorem betaTailP_ge_one : 1 ≤ betaTailP S := by
  unfold betaTailP
  exact_mod_cast Nat.le_max_left _ _

/-- **BT-tail, conditional form.**  The emitter succeeds on the Beta template whenever the window
threshold `2 / (n + q - g + h)` of the gain guard is at most the start `U` of the emitted period. -/
theorem betaTemplateOf_tail_ok (hS : betaGuard S)
    (hwin : 2 ≤ (S.n + S.q - S.g + S.h) * betaTailU S) :
    GExpr.tailEmit (betaTemplateOf S) S.Hdeg ≠ none := by
  have hH := betaGuard_Hdeg_pos hS
  obtain ⟨hn0, hb0, hq0, hg0, hh0, -, -⟩ := hS.1
  have hlt : 2 * S.g < S.n := hS.2.2
  have hPint := betaInt_tailP S
  have hP1 := betaTailP_ge_one S
  have hUge : betaTailP S ≤ betaTailU S := le_max_left _ _
  have hn1 := one_le_n_mul S hPint (by linarith) (by linarith)
  have hnU : 1 ≤ S.n * betaTailU S := by nlinarith [mul_le_mul_of_nonneg_left hUge hn0]
  apply GExpr.tailEmit_ne_none_of_wGood
  exact wgood_betaBind S hPint (fun k0 k1 k2 k3 k4 k5 k6 =>
    wgood_betaTop S hPint (by linarith) hH (le_max_right _ _) hn0 (by linarith) hnU hwin _)

/-- The Beta template of a point form, on the emitter's own input. -/
theorem betaTemplate_tail_ok_of (S : BetaScheme) (hS : betaGuard S)
    (hwin : 2 ≤ (S.n + S.q - S.g + S.h) * betaTailU S) :
    GExpr.tailEmit (betaTemplate S.compile 0) (betaWindow S) ≠ none := by
  rw [betaTemplate_compile, betaWindow_eq hS]
  exact betaTemplateOf_tail_ok S hS hwin

/-! ### The period pad (unconditional form)

`betaPad N E` is `E` guarded by the always-true integer guard `0 % N ≤ 0`; it raises the emitter's
period to a multiple of `N` and so moves the start `U` of the emitted period beyond the window
threshold, with no change to the discrete value. -/

/-- The always-true integer guard of modulus `N`. -/
def betaPadGuard (N : ℕ) : Guard :=
  .integer (.mod (.coefficient (.constant 0)) N) (.coefficient (.constant 0)) false

/-- The period pad. -/
def betaPad (N : ℕ) (E : GExpr) : GExpr := .choose (betaPadGuard N) E E

/-- The pad modulus: at least `2 / (n + q - g + h)`. -/
def betaPadN (S : BetaScheme) : ℕ := ⌈2 / (S.n + S.q - S.g + S.h)⌉₊ + 1

/-- The padded Beta template. -/
def betaTemplatePadOf (S : BetaScheme) : GExpr := betaPad (betaPadN S) (betaTemplateOf S)

theorem guardSeries_betaPad (N : ℕ) (hN : 0 < N) (P : ℚ) (env : List Poly) (w : Span)
    (hw : w.lower < w.upper) : guardSeries P env w (betaPadGuard N) = some [⟨w, true⟩] := by
  obtain ⟨l, u⟩ := w
  have hmod : modPoly N (Poly.const 0) = some (Poly.const 0) := by
    simp [modPoly, Poly.readShift, Poly.const, readInt, hN.ne']
  have hdec : (polySigns ((Poly.const 0).sub (Poly.const 0))).decisions ⟨l, u⟩ false =
      some [⟨⟨l, u⟩, true⟩] := by
    apply wdecisions_single
    · intro r hr
      simp [polySigns, PhaseSigns.rows, Poly.sub, Poly.add, Poly.scale, Poly.const] at hr
      subst hr
      simp [PhaseAffine.seam]
    · simp [PhaseSigns.decision, polySigns, PhaseSigns.rows, PhaseAffine.nonnegOver,
        PhaseAffine.atQ, Poly.sub, Poly.add, Poly.scale, Poly.const]
  have h1 : ¬ u ≤ l := not_le.mpr hw
  simp [betaPadGuard, guardSeries, integerSeries, indexPoly, hmod, refinePieces, TailCompiler.traverse, overlay, overlayRow,
    mapPieces, onePiece, Span.contains, hdec, h1]

theorem wgood_betaPad {P U : ℚ} {env : List Poly} (N : ℕ) (hN : 0 < N) {E : GExpr}
    (h : WGood P U env E) : WGood P U env (betaPad N E) :=
  WGood.chooseTrue (fun w _ hw => guardSeries_betaPad N hN P env w hw) h

theorem scorePeriod_betaPad (N : ℕ) (hN : 0 < N) (E : GExpr) :
    scorePeriod (betaPad N E) = Nat.lcm N (scorePeriod E) := by
  simp [betaPad, betaPadGuard, scorePeriod, guardPeriod, intPeriod,
    max_eq_right (Nat.succ_le_of_lt hN)]

theorem betaInt_of_dvd (Q : ℕ) (hQ : 0 < Q) (hd : ∀ κ : Fin 7, (betaSlope S κ).den ∣ Q) :
    BetaInt S (Q : ℚ) := by
  intro κ
  obtain ⟨m, hm⟩ := hd κ
  refine ⟨(m : ℤ) * (betaSlope S κ).num, ?_⟩
  have := Rat.mul_den_eq_num (betaSlope S κ)
  rw [hm]
  push_cast
  calc ((betaSlope S κ).den : ℚ) * m * betaSlope S κ
      = m * (betaSlope S κ * (betaSlope S κ).den) := by ring
    _ = m * (betaSlope S κ).num := by rw [this]

/-- **BT-tail, unconditional form** (padded template). -/
theorem betaTemplatePadOf_tail_ok (hS : betaGuard S) :
    GExpr.tailEmit (betaTemplatePadOf S) S.Hdeg ≠ none := by
  have hH := betaGuard_Hdeg_pos hS
  obtain ⟨hn0, hb0, hq0, hg0, hh0, -, -⟩ := hS.1
  have hlt : 2 * S.g < S.n := hS.2.2
  have hN : 0 < betaPadN S := Nat.succ_pos _
  have hsp : scorePeriod (betaTemplatePadOf S) = Nat.lcm (betaPadN S) (scorePeriod (betaTemplateOf S)) :=
    scorePeriod_betaPad (betaPadN S) hN _
  have hQpos : 0 < scorePeriod (betaTemplatePadOf S) := scorePeriod_pos _
  have hmax : (Max.max 1 (scorePeriod (betaTemplatePadOf S)) : ℕ) = scorePeriod (betaTemplatePadOf S) :=
    max_eq_right hQpos
  have hPint : BetaInt S ((scorePeriod (betaTemplatePadOf S) : ℕ) : ℚ) :=
    betaInt_of_dvd S _ hQpos (fun κ => by
      have h1 : (betaSlope S κ).den ∣ scorePeriod (betaTemplateOf S) := betaBind_den_dvd S _ κ
      rw [hsp]
      exact h1.trans (Nat.dvd_lcm_right _ _))
  have hNQ : betaPadN S ≤ scorePeriod (betaTemplatePadOf S) :=
    Nat.le_of_dvd hQpos (by rw [hsp]; exact Nat.dvd_lcm_left _ _)
  have hNQ' : ((betaPadN S : ℕ) : ℚ) ≤ ((scorePeriod (betaTemplatePadOf S) : ℕ) : ℚ) := by
    exact_mod_cast hNQ
  have hC' : 0 < S.n + S.q - S.g + S.h := by linarith
  have hceil : 2 / (S.n + S.q - S.g + S.h) ≤ ((betaPadN S : ℕ) : ℚ) := by
    unfold betaPadN
    push_cast
    linarith [Nat.le_ceil (2 / (S.n + S.q - S.g + S.h))]
  have hP1 : (1 : ℚ) ≤ ((scorePeriod (betaTemplatePadOf S) : ℕ) : ℚ) := by
    exact_mod_cast hQpos
  have hn1 := one_le_n_mul S hPint (by linarith) (by linarith)
  have hUge : ((scorePeriod (betaTemplatePadOf S) : ℕ) : ℚ) ≤
      Max.max ((scorePeriod (betaTemplatePadOf S) : ℕ) : ℚ) (1 / S.Hdeg) := le_max_left _ _
  have hnU : 1 ≤ S.n * Max.max ((scorePeriod (betaTemplatePadOf S) : ℕ) : ℚ) (1 / S.Hdeg) := by
    nlinarith [mul_le_mul_of_nonneg_left hUge hn0]
  have hCU : 2 ≤ (S.n + S.q - S.g + S.h) *
      Max.max ((scorePeriod (betaTemplatePadOf S) : ℕ) : ℚ) (1 / S.Hdeg) := by
    have h2 : 2 / (S.n + S.q - S.g + S.h) ≤
        Max.max ((scorePeriod (betaTemplatePadOf S) : ℕ) : ℚ) (1 / S.Hdeg) :=
      hceil.trans (hNQ'.trans hUge)
    have := (div_le_iff₀ hC').mp h2
    linarith
  apply GExpr.tailEmit_ne_none_of_wGood
  rw [hmax]
  exact wgood_betaPad (betaPadN S) hN (wgood_betaBind S hPint (fun k0 k1 k2 k3 k4 k5 k6 =>
    wgood_betaTop S hPint (by linarith) hH (le_max_right _ _) hn0 hC'.le hnU hCU _))

/-! ### The padded template as the type's template -/

/-- The padded template of a point form (`ConstructionType.template`'s shape). -/
def betaTemplatePad (pf : PointForm) (_u : ℕ) : GExpr :=
  match pf.betaScheme? with
  | some S => betaTemplatePadOf S
  | none => betaZeroE

theorem betaTemplatePad_compile (S : BetaScheme) (u : ℕ) :
    betaTemplatePad S.compile u = betaTemplatePadOf S := by
  simp [betaTemplatePad, BetaScheme.compile_betaScheme]

/-- The pad does not change the discrete value. -/
theorem betaPad_discAt (N : ℕ) (E : GExpr) (env : List ℤ) (n p : ℕ) :
    (betaPad N E).discAt env n p = E.discAt env n p := by
  simp [betaPad, GExpr.discAt]

theorem betaPad_disc (N : ℕ) (E : GExpr) (n p : ℕ) : (betaPad N E).disc n p = E.disc n p :=
  betaPad_discAt N E [] n p

/-- BT-disc for the padded template. -/
theorem betaTemplatePadOf_disc (S : BetaScheme) {n p : ℕ} (hb : betaLawBulk S n p) (hn : 0 < n) :
    (betaTemplatePadOf S).disc n p =
      ((betaPureBound S n p (BetaOrders.canonical (betaParametersAt S n) p) : ℤ) : ℝ) := by
  unfold betaTemplatePadOf
  rw [betaPad_disc]
  exact betaTemplateOf_disc S hb hn

/-- BT-le for the padded template, in the shape of `ConstructionType.template_le_valuation`. -/
theorem betaTemplatePad_le_valuation_scale (S : BetaScheme)
    (hguard : S.Covers ∧ betaMatched S ∧ 2 * S.g < S.n) (k p : ℕ) (hp : p.Prime)
    (hb : betaLawBulk S (betaDilationStride S * (k + 1)) p) (u : ℕ) :
    ((((betaTemplatePad S.compile u).disc (betaDilationStride S * (k + 1)) p : ℝ)) : EReal) ≤
      valE (intValQ (betaLawValuation S (betaDilationStride S * (k + 1)) p)) := by
  rw [betaTemplatePad_compile]
  unfold betaTemplatePadOf
  rw [betaPad_disc]
  have h := betaTemplate_le_valuation_scale S hguard k p hp hb u
  rwa [betaTemplate_compile] at h

theorem BUI.modC {X : ℚ} {a : IExpr} (h : BUI a X) (m : ℕ) : BUI (.mod a m) X :=
  ⟨h.ties, h.floors⟩

theorem betaPad_BU {X : ℚ} {E : GExpr} (N : ℕ) (h : BUExpr E X) : BUExpr (betaPad N E) X :=
  BUExpr.choose (BUGuard.integer false (BUI.modC (BUI.coefficient _) N) (BUI.coefficient _)) h h

/-- BT-wf for the padded template. -/
def betaTemplatePad_wf (S : BetaScheme) (hS : betaGuard S) (u : ℕ) :
    (betaTemplatePad S.compile u).WFCore (betaWindow S) := by
  rw [betaTemplatePad_compile, betaWindow_eq hS]
  exact (betaPad_BU _ (betaTemplateOf_BU S hS)).toWFCore (betaGuard_Hdeg_pos hS)

/-- **BT-tail** in the shape of `ConstructionType.tail_ok`, for the padded template. -/
theorem betaTemplatePad_tail_ok (S : BetaScheme) (hS : betaGuard S) (u : ℕ) :
    GExpr.tailEmit (betaTemplatePad S.compile u) (betaWindow S) ≠ none := by
  rw [betaTemplatePad_compile, betaWindow_eq hS]
  exact betaTemplatePadOf_tail_ok S hS

end beta

/-! ### The window threshold is a genuine condition -/

/-- The design `n = 1`, `b = q = g = h = 0` (`β = 1/2`): `betaGuard` holds. -/
def tailTestS : BetaScheme := ⟨1/2, 1, 0, 0, 0, 0, 2, -3/2, .raw⟩

theorem tailTestS_guard : betaGuard tailTestS := by
  unfold betaGuard betaMatched tailTestS BetaScheme.Covers
  norm_num
/-! Counterexample to the unpadded statement (checked by kernel evaluation outside the closure): for
`tailTestS` (`n = 1`, `b = q = g = h = 0`) `GExpr.tailEmit (betaTemplateOf tailTestS) 1 = none`.  Here
`P = 1`, `U = 1`, and the gain guard `2x ≤ 1` changes sign at `u = 2 = U + P`, so its sign polynomial
`[t - 2, 1]` has mixed rows on the base period.  This is why the type uses the padded template. -/



end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaTemplatePad_tail_ok
#print axioms CatalanCore.Uniform.Content.Generic.UR.betaTemplatePad_wf
#print axioms CatalanCore.Uniform.Content.Generic.UR.betaTemplatePad_le_valuation_scale
#print axioms CatalanCore.Uniform.Content.Generic.UR.betaTemplatePadOf_disc
