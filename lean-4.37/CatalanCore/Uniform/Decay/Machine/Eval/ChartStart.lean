module

public import CatalanCore.Uniform.Decay.Machine.Eval.Chart
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartCompanion
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTail

@[expose] public section

/-!# DF05 pw-charts: start charts (the reversed tail, PERIOD-SPEC §9.2, OQ-1 alternative A)

The chart at the START of a leg is the end chart of the REVERSED leg `l.rev` (start and finish swapped,
parameter `u = 1 - t`): `IntrinsicSolvedCurveData.endChart … which = 0` already builds its datum with
`dir = finish - start`, which is the end-chart direction of the reversed leg. So there is no new check:
the head tube piece `head = [t₀, t₁]` (the first piece, after the chart cut `t₀ > 0`) is
`head.rev = [1 - t₁, 1 - t₀]`, the last piece of the reversed leg, and `EndChart.valid`, `tauStar?`,
`tailEnclosure?` apply to `(l.rev, head.rev)` unchanged. The theorems below transport T8, T41 (with the
gluing) and T9 back to the original orientation. A start tail integral `∫_ε^{t₀}` is the NEGATIVE of the
reversed tail integral.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology

/-- The reversed leg: start and finish swapped (chords and banks; for a ray the datum is junk and every
chart check rejects it, `EndChart.tauGuard`). -/
def LegSpec.rev {n : ℕ} (l : LegSpec n) : LegSpec n := ⟨l.shape, l.finish, l.start⟩

/-- The reversed tube piece: `[1 - t₁, 1 - t₀]`, same disc. -/
def TubePiece.rev (p : TubePiece) : TubePiece := ⟨1 - p.t₁, 1 - p.t₀, p.disc⟩

theorem LegSpec.rev_point {n : ℕ} {l : LegSpec n} (hsh : l.shape ≠ LegShape.ray) (x : Fin n → ℝ) (u : ℝ) :
    ((l.rev).at x).point u = (l.at x).point (1 - u) := by
  rcases hs : l.shape with _ | _ | _
  · simp only [LegSpec.rev, LegSpec.at, Leg.point, hs]
    push_cast; ring
  · exact absurd hs hsh
  · simp only [LegSpec.rev, LegSpec.at, Leg.point, hs]
    push_cast; ring

theorem LegSpec.rev_velocity {n : ℕ} {l : LegSpec n} (hsh : l.shape ≠ LegShape.ray) (x : Fin n → ℝ) :
    ((l.rev).at x).velocity = -(l.at x).velocity := by
  rcases hs : l.shape with _ | _ | _
  · simp only [LegSpec.rev, LegSpec.at, Leg.velocity, hs]; ring
  · exact absurd hs hsh
  · simp only [LegSpec.rev, LegSpec.at, Leg.velocity, hs]; ring

theorem tendsto_one_sub_nhdsGT :
    Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 (Set.Iio 1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Tendsto (fun t : ℝ => 1 - t) (nhds 0) (nhds (1 - 0)) :=
      (continuous_const.sub continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_Iio]
    have : (0 : ℝ) < t := ht
    linarith

theorem tendsto_one_sub_nhdsLT :
    Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Tendsto (fun t : ℝ => 1 - t) (nhds 1) (nhds (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_Ioi]
    have : t < (1 : ℝ) := ht
    linarith

/-- The head piece's hypotheses, transported: for a lift `s` of the original leg near its start, the
reflected lift `u ↦ s (1 - u)` satisfies the hypotheses of the end theorems for `(l.rev, head.rev)`. -/
theorem startHyps {n : ℕ} (f : CurveForm n) {S : ℕ} {x : Fin n → ℝ} {l : LegSpec n} {head : TubePiece}
    (hsh : l.shape ≠ LegShape.ray) (hh01 : (head.t₀ : ℝ) < head.t₁) (s : SheetLift)
    (hsc : ContinuousOn s.y (Set.Ioo 0 (head.t₁ : ℝ)))
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) head.t₁, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t)) :
    ContinuousOn (fun u => s.y (1 - u)) (Set.Ioo ((head.rev.t₀ : ℚ) : ℝ) 1) ∧
    (∀ u ∈ Set.Ioo ((head.rev.t₀ : ℚ) : ℝ) 1,
      f.poly.eval x (((l.rev).at x).point u) (s.y (1 - u)) = 0 ∧
      (f.poly.pder .y).eval x (((l.rev).at x).point u) (s.y (1 - u)) ≠ 0) ∧
    (∀ u ∈ Set.Ioo ((head.rev.t₀ : ℚ) : ℝ) (head.rev.t₁ : ℚ), head.rev.disc.Contains S (s.y (1 - u))) := by
  have hr0 : ((head.rev.t₀ : ℚ) : ℝ) = 1 - head.t₁ := by simp [TubePiece.rev]
  have hr1 : ((head.rev.t₁ : ℚ) : ℝ) = 1 - head.t₀ := by simp [TubePiece.rev]
  have hmem : ∀ u ∈ Set.Ioo ((head.rev.t₀ : ℚ) : ℝ) 1, 1 - u ∈ Set.Ioo (0 : ℝ) head.t₁ := by
    intro u hu
    rw [hr0] at hu
    constructor <;> linarith [hu.1, hu.2]
  refine ⟨?_, ?_, ?_⟩
  · exact hsc.comp (continuous_const.sub continuous_id).continuousOn hmem
  · intro u hu
    rw [LegSpec.rev_point hsh]
    exact hs _ (hmem u hu)
  · intro u hu
    rw [hr0, hr1] at hu
    exact hdisc _ ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Start limit (T8 under `t ↔ 1 - t`): a tracked lift whose head tube piece lies in the disc and whose
head disc holds exactly one root over the piece (`htube`, computed on the reversed leg) converges, at the
start place's base point, to `y'`; `y' = y0` when the ordinate is exact or `k ≥ 1`. -/
theorem start_limit {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n) (head : TubePiece)
    (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert head.rev zr tauS = true)
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo 0 (head.t₁ : ℝ)))
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) head.t₁, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t)) :
    ∃ y' : ℂ, Tendsto (fun t => ((l.at x).point t, s.y t)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (cpt x ch.a, y')) ∧
      ((ch.exactOrdinate = true ∨ 1 ≤ ch.k) → y' = cpt x ch.y0) := by
  have hxs : ∀ j, ((b.toBalls S) j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  have hsh : l.shape ≠ LegShape.ray := (EndChart.tauStar?_sound hS hxs htd.2).2.2.1
  obtain ⟨hc', hs', hd'⟩ := startHyps f (S := S) (x := x) hsh hh01 s hsc hs hdisc
  have h1 : (((head.rev.t₀ : ℚ) : ℝ)) < ((head.rev.t₁ : ℚ) : ℝ) := by
    simp only [TubePiece.rev]; push_cast; linarith
  have h2 : (((head.rev.t₁ : ℚ) : ℝ)) < 1 := by
    simp only [TubePiece.rev]; push_cast; linarith
  obtain ⟨y', hlim, hy'⟩ := end_limit f hS st b cert hx l.rev head.rev zr tauS ch htd hv h1 h2 htube
    ⟨fun u => s.y (1 - u), fun _ => 0, fun _ => 0⟩ hc' hs' hd'
  refine ⟨y', ?_, hy'⟩
  refine (hlim.comp tendsto_one_sub_nhdsGT).congr (fun t => ?_)
  simp only [Function.comp]
  rw [LegSpec.rev_point hsh, sub_sub_cancel]

/-- The start tail enclosure: the NEGATIVE of the reversed tail (the start tail is `∫_ε^{t₀}`). -/
def startTailEnclosure? {n : ℕ} (S : ℕ) (st : Settings) (f : CurveForm n) (xs : Fin n → FBall)
    (head : TubePiece) (zr tauS : FBall) (ch : EndChart n) (d : ClosedFormDifferential)
    (cert : PrincipalCert n) : Option (FBall × FBall × FBall) :=
  (tailEnclosure? S st f xs head.rev zr tauS ch d cert).map fun r => (FBall.neg r.1, r.2.1, r.2.2)

theorem hasFinitePartE_neg {e : ℕ} {I : ℝ → ℂ} {P : Polynomial ℂ} {r L : ℂ} (h : HasFinitePartE e I P r L) :
    HasFinitePartE e (fun ε => -I ε) (-P) (-r) (-L) := by
  refine ⟨by simp [h.1], ?_⟩
  refine h.2.neg.congr (fun ε => ?_)
  simp only [Polynomial.eval_neg]; ring

/-- Reflection of an admissible lift across a chord: the same functions with the leg reversed. -/
theorem CurveForm.liftAdmissible_reflect {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (A B : ℂ) (s : SheetLift)
    (h : f.LiftAdmissible x ⟨LegShape.chord, B, A⟩ s) :
    f.LiftAdmissible x ⟨LegShape.chord, A, B⟩
      ⟨fun v => s.y (1 - v), fun v => s.value (1 - v), fun v => s.phase (1 - v)⟩ := by
  have hp : ∀ v : ℝ, Leg.point ⟨LegShape.chord, A, B⟩ v = Leg.point ⟨LegShape.chord, B, A⟩ (1 - v) := by
    intro v; simp only [Leg.point]; push_cast; ring
  have hv : Leg.velocity ⟨LegShape.chord, A, B⟩ = -Leg.velocity ⟨LegShape.chord, B, A⟩ := by
    simp only [Leg.velocity]; ring
  have hi : (⟨LegShape.chord, A, B⟩ : Leg).interior = Set.Ioo 0 1 := rfl
  have hi' : (⟨LegShape.chord, B, A⟩ : Leg).interior = Set.Ioo 0 1 := rfl
  have hmem : ∀ v ∈ Set.Ioo (0 : ℝ) 1, 1 - v ∈ Set.Ioo (0 : ℝ) 1 := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  obtain ⟨c1, c2, c3, c4⟩ := h
  rw [hi'] at c1 c2 c3 c4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hi]; exact c1.comp (continuous_const.sub continuous_id).continuousOn hmem
  · intro v hvm
    rw [hi] at hvm
    show f.poly.eval x _ (s.y (1 - v)) = 0 ∧ (f.poly.pder .y).eval x _ (s.y (1 - v)) ≠ 0 ∧
      cpolyAt f.poly.lead x _ ≠ 0 ∧ f.secondDerivative.den.eval x _ (s.y (1 - v)) ≠ 0
    rw [hp]; exact c2 _ (hmem v hvm)
  · intro v hvm
    rw [hi] at hvm
    have h1 := c3 (1 - v) (hmem v hvm)
    have h' := HasDerivAt.comp_const_sub 1 v h1
    refine h'.congr_deriv ?_
    show _ = f.secondDerivative.value x (Leg.point ⟨LegShape.chord, A, B⟩ v) (s.y (1 - v)) *
      Leg.velocity ⟨LegShape.chord, A, B⟩
    rw [hp, hv]; ring
  · intro v hvm
    rw [hi] at hvm
    have h1 := c4 (1 - v) (hmem v hvm)
    have h' := HasDerivAt.comp_const_sub 1 v h1
    refine h'.congr_deriv ?_
    show _ = s.value (1 - v) * Leg.velocity ⟨LegShape.chord, A, B⟩
    rw [hv]; ring

/-- Start gluing (T41 under `t ↔ 1 - t`): the chart leg `[0, t₀]` of the original leg carries an admissible
lift that tends, at `t₀` (parameter `1` of the restricted leg), to every root of the head disc over the head
piece's start point. -/
theorem start_liftAdmissible_glue {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (head : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert head.rev zr tauS = true)
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true) :
    ∃ s : SheetLift, f.LiftAdmissible x ((l.at x).restrictTo 0 head.t₀) s ∧
      ∀ y₁ : ℂ, head.disc.Contains S y₁ → f.poly.eval x ((l.at x).point head.t₀) y₁ = 0 →
        Tendsto s.y (nhdsWithin 1 (Set.Iio 1)) (nhds y₁) := by
  have hxs : ∀ j, ((b.toBalls S) j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  have hsh : l.shape ≠ LegShape.ray := (EndChart.tauStar?_sound hS hxs htd.2).2.2.1
  have h1 : (((head.rev.t₀ : ℚ) : ℝ)) < ((head.rev.t₁ : ℚ) : ℝ) := by
    simp only [TubePiece.rev]; push_cast; linarith
  have h2 : (((head.rev.t₁ : ℚ) : ℝ)) < 1 := by
    simp only [TubePiece.rev]; push_cast; linarith
  obtain ⟨s', hadm, hglue⟩ := tail_liftAdmissible_glue f hS st b cert hx l.rev head.rev zr tauS ch htd hv h1 h2 htube
  have hleg : ((l.rev.at x).restrictTo ((head.rev.t₁ : ℚ) : ℝ) 1) =
      ⟨LegShape.chord, (l.at x).point head.t₀, (l.at x).point 0⟩ := by
    simp only [Leg.restrictTo, LegSpec.rev_point hsh]
    congr 2 <;> simp [TubePiece.rev]
  rw [hleg] at hadm
  refine ⟨_, CurveForm.liftAdmissible_reflect f x _ _ s' hadm, ?_⟩
  intro y₁ hy hr
  have hp : ((l.rev.at x).restrictTo ((head.rev.t₁ : ℚ) : ℝ) 1).point 0 = (l.at x).point head.t₀ := by
    rw [hleg]; simp [Leg.point]
  exact (hglue y₁ hy (by rw [hp]; exact hr)).comp tendsto_one_sub_nhdsLT

/-- Start finite part (T9 under `t ↔ 1 - t`): the start tail `∫_ε^{t₀}` has the finite part `L` (with `-P`,
`-r`), and the start enclosure contains it. T9 is `finitePart_chart` for `(l.rev, head.rev)`. -/
theorem finitePart_start {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (head : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l.rev (b.toBalls S) head.rev zr tauS) {I F' F : FBall}
    (hI : startTailEnclosure? S st f (b.toBalls S) head zr tauS ch .phaseDerivative cert = some (I, F', F))
    (hh01 : (head.t₀ : ℝ) < head.t₁) (hh0 : 0 < (head.t₀ : ℝ))
    (htube : krawczykDisc S f.poly (b.toBalls S)
      (l.rev.pieceBall S (b.toBalls S) head.rev.t₀ head.rev.t₁) head.rev.disc = true)
    (s : SheetLift) (hsc : ContinuousOn s.y (Set.Ioo 0 (head.t₁ : ℝ)))
    (hs : ∀ t ∈ Set.Ioo (0 : ℝ) head.t₁, f.poly.eval x ((l.at x).point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0)
    (hdisc : ∀ t ∈ Set.Ioo (head.t₀ : ℝ) head.t₁, head.disc.Contains S (s.y t)) :
    ∃ (P : Polynomial ℂ) (r L : ℂ), 0 < ch.e ∧
      HasFinitePartE ch.e (fun ε : ℝ => ∫ t in ε..(head.t₀ : ℝ),
        f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) P r L ∧
      I.Contains S L := by
  have hxs : ∀ j, ((b.toBalls S) j).Contains S (x j) := CertifiedParameters.toBalls_contains hS hx
  have hsh : l.shape ≠ LegShape.ray := (EndChart.tauStar?_sound hS hxs htd.2).2.2.1
  obtain ⟨hc', hs', hd'⟩ := startHyps f (S := S) (x := x) hsh hh01 s hsc hs hdisc
  have h1 : (((head.rev.t₀ : ℚ) : ℝ)) < ((head.rev.t₁ : ℚ) : ℝ) := by
    simp only [TubePiece.rev]; push_cast; linarith
  have h2 : (((head.rev.t₁ : ℚ) : ℝ)) < 1 := by
    simp only [TubePiece.rev]; push_cast; linarith
  unfold startTailEnclosure? at hI
  obtain ⟨r0, hr0, hr0e⟩ := Option.map_eq_some_iff.mp hI
  obtain ⟨I0, F0', F0⟩ := r0
  simp only [Prod.mk.injEq] at hr0e
  obtain ⟨P, r, L, he, hfp, hL⟩ := finitePart_chart f hS st b cert hx l.rev head.rev zr tauS ch htd hr0 h1 h2 htube
    ⟨fun u => s.y (1 - u), fun _ => 0, fun _ => 0⟩ hc' hs' hd'
  refine ⟨-P, -r, -L, he, ?_, ?_⟩
  · have hfun : (fun ε : ℝ => ∫ t in ε..(head.t₀ : ℝ),
        f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) =
        fun ε => -(∫ t in ((head.rev.t₁ : ℚ) : ℝ)..(1 - ε),
          f.secondDerivative.value x (((l.rev).at x).point t) (s.y (1 - t)) * ((l.rev).at x).velocity) := by
      funext ε
      have hk : (fun t : ℝ => f.secondDerivative.value x (((l.rev).at x).point t) (s.y (1 - t)) *
          ((l.rev).at x).velocity) = fun t => (fun u : ℝ => -(f.secondDerivative.value x ((l.at x).point u) (s.y u) *
            (l.at x).velocity)) (1 - t) := by
        funext t
        rw [LegSpec.rev_point hsh, LegSpec.rev_velocity hsh]; ring
      rw [hk, intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => -(f.secondDerivative.value x ((l.at x).point u) (s.y u) * (l.at x).velocity)) 1]
      rw [intervalIntegral.integral_neg]
      have e1 : (1 : ℝ) - (1 - ε) = ε := by ring
      have e2 : (1 : ℝ) - ((head.rev.t₁ : ℚ) : ℝ) = head.t₀ := by simp [TubePiece.rev]
      rw [e1, e2]; ring
    rw [hfun]
    exact hasFinitePartE_neg hfp
  · rw [← hr0e.1]
    exact FBall.neg_sound hL


#print axioms CatalanCore.Uniform.Decay.Machine.start_limit
#print axioms CatalanCore.Uniform.Decay.Machine.start_liftAdmissible_glue
#print axioms CatalanCore.Uniform.Decay.Machine.finitePart_start

end CatalanCore.Uniform.Decay.Machine
