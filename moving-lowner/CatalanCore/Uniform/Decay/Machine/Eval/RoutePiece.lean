module

public import CatalanCore.Uniform.Decay.Machine.Eval.Model
public import CatalanCore.Uniform.Decay.Machine.Eval.Tube

@[expose] public section

/-!# DF05 proof wave, group D (pw-assemble-3): the integral over one tube piece, corrected

`pieceIntegral?` of `Model.lean` anchors its primitives at `s = -h/S` and integrates over `[-h/S, h/S]`
with `h = ⌈(t₁ - t₀)/2 · S⌉`, which is strictly larger than the piece unless the half-length times `S` is an
integer: its output is the integral over a widened interval, with the constants of the piece start put at
the widened start. `pieceIntegral2?` anchors at the exact rational half-length `-(t₁-t₀)/2`, evaluates at
the exact end `+(t₁-t₀)/2`, and is sound for the lift on the piece (`pieceIntegral2?_sound`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval

/-! ## Domain bookkeeping -/

section hlemmas

theorem rp_series_h (S : ℕ) (u : TModel) (A : ℕ) (hu : u.h = A) (K : ℕ) :
    ((List.range K).foldl (fun (acc : TModel × TModel) _ =>
        (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg u)))
      (TModel.const A FBall.zero, TModel.const A (FBall.one S))).1.h = A ∧
    ((List.range K).foldl (fun (acc : TModel × TModel) _ =>
        (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg u)))
      (TModel.const A FBall.zero, TModel.const A (FBall.one S))).2.h = A := by
  induction K with
  | zero => simp [TModel.const]
  | succ K ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · show min _ _ = A
      rw [h1, h2]; simp
    · show min _ _ = A
      rw [h2]
      have : (TModel.neg u).h = A := hu
      rw [this]; simp

theorem rp_inv_h {S : ℕ} {A I : TModel} (h : TModel.inv? S A = some I) : I.h = A.h := by
  unfold TModel.inv? at h
  rcases hc : A.coeffs.head? with _ | a0
  · rw [hc] at h; simp at h
  · rw [hc] at h
    dsimp only at h
    rcases hi : FBall.inv? S a0 with _ | i0
    · rw [hi] at h; simp at h
    · rw [hi] at h
      dsimp only at h
      split_ifs at h with hq
      simp only [Option.some.injEq] at h
      subst h
      refine (rp_series_h S _ A.h ?_ _).1
      simp [TModel.scale, TModel.sub, TModel.add, TModel.neg, TModel.const]

theorem rp_solveRoot_h {n : ℕ} {S : ℕ} {st : Settings} {P : CurvePoly n} {xs : Fin n → FBall}
    {known : TModel} {start : FBall} {Y : TModel} (h : solveRoot? S st P xs known start = some Y) :
    Y.h = known.h := by
  unfold solveRoot? at h
  dsimp only at h
  obtain ⟨y, hyf, h⟩ := Option.bind_eq_some_iff.1 h
  have hyh : y.h = known.h := by
    refine foldl_step_good (good := fun y => y.h = known.h)
      (step := fun (y : Option TModel) => y.bind fun y =>
        (((P.pder .y).evalTM S xs known y).inv? S).map fun di =>
          TModel.sub y (TModel.mul S (P.evalTM S xs known y) di)) (by simp) ?_
      (List.range st.newtonIters) (TModel.const known.h start) y rfl hyf
    intro y1 y2 hh hst
    simp only [Option.bind] at hst
    rcases hi : ((P.pder .y).evalTM S xs known y1).inv? S with _ | di
    · rw [hi] at hst; simp at hst
    · rw [hi] at hst
      simp only [Option.map_some, Option.some.injEq] at hst
      subst hst
      have hdih := rp_inv_h hi
      show min y1.h (min (P.evalTM S xs known y1).h di.h) = known.h
      rw [hdih, CurvePoly.evalTM_h P xs known y1 hh, CurvePoly.evalTM_h (P.pder .y) xs known y1 hh, hh]
      simp
  split_ifs at h with hdl
  generalize hdi : TModel.inv? S ((P.pder .y).evalTM S xs known y) = o at h
  cases o with
  | none => simp at h
  | some di =>
    dsimp only at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    exact hyh

theorem rp_evalTM_h {n : ℕ} {S : ℕ} {R : CurveFun n} {xs : Fin n → FBall} {Z Y T : TModel}
    (hY : Y.h = Z.h) (h : R.evalTM? S xs Z Y = some T) : T.h = Z.h := by
  unfold CurveFun.evalTM? at h
  rcases hi : (R.den.evalTM S xs Z Y).inv? S with _ | I
  · rw [hi] at h; simp at h
  · rw [hi] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have h1 := rp_inv_h hi
    show min (R.num.evalTM S xs Z Y).h I.h = Z.h
    rw [h1, CurvePoly.evalTM_h R.den xs Z Y hY, CurvePoly.evalTM_h R.num xs Z Y hY]
    simp

theorem rp_integrandTM_h {n : ℕ} {S : ℕ} {d : ClosedFormDifferential} {Z Fp F v T : TModel} {H : ℕ}
    (hZ : Z.h = H) (hFp : Fp.h = H) (hF : F.h = H) (hv : v.h = H)
    (h : integrandTM (n := n) S d Z Fp F v = some T) : T.h = H := by
  cases d with
  | phase =>
    simp only [integrandTM, Option.some.injEq] at h
    subst h
    show min F.h v.h = H
    rw [hF, hv]; simp
  | phaseDerivative =>
    simp only [integrandTM, Option.some.injEq] at h
    subst h
    show min Fp.h v.h = H
    rw [hFp, hv]; simp
  | phaseDerivativeMoment k =>
    simp only [integrandTM, Option.some.injEq] at h
    subst h
    show min (TModel.pow S Z k).h (min Fp.h v.h) = H
    rw [show (TModel.pow S Z k).h = Z.h from TModel.pow_h Z k, hZ, hFp, hv]; simp
  | logarithmicPhaseDerivative =>
    simp only [integrandTM] at h
    rcases hi : F.inv? S with _ | Fi
    · rw [hi] at h; simp at h
    · rw [hi] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have := rp_inv_h hi
      show min Fp.h (min Fi.h v.h) = H
      rw [this, hF, hFp, hv]; simp

end hlemmas

/-! ## Anchored primitives -/

/-- The primitive `c + ∫_α^s A`, anchored at the point `α` contained in the ball `a`. -/
def anchoredAt (S : ℕ) (A : TModel) (cStart : FBall) (a : FBall) : TModel :=
  TModel.integrate S A (FBall.sub cStart (TModel.evalBall S (TModel.integrate S A FBall.zero) a))

theorem anchoredAt_h (S : ℕ) (A : TModel) (cStart a : FBall) : (anchoredAt S A cStart a).h = A.h := rfl

theorem anchoredAt_sound {S : ℕ} (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f)
    {cStart a : FBall} {c : ℂ} {α : ℝ} (hc : cStart.Contains S c) (ha : a.Contains S (α : ℂ))
    (hα : |α| ≤ (A.h : ℝ) / S) :
    (anchoredAt S A cStart a).Contains S (fun s => c + ∫ u in α..s, f u) := by
  have hi0 := TModel.integrate_sound hS hf (FBall.zero_sound S)
  have hev := TModel.evalBall_sound hS hi0 ha (by exact hα)
  have hsub := FBall.sub_sound hc hev
  have hfin := TModel.integrate_sound hS hf hsub
  unfold anchoredAt
  refine TModel.congr_on hfin (fun s hs => ?_)
  have hs' : |s| ≤ (A.h : ℝ) / S := hs
  have hI : ∀ t : ℝ, |t| ≤ (A.h : ℝ) / S → IntervalIntegrable f MeasureTheory.volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    refine hf.1.mono ?_
    intro u hu
    rw [Set.mem_uIcc] at hu
    rw [abs_le] at ht
    have e : -(A.h : ℝ) / S = -((A.h : ℝ) / S) := by ring
    rw [Set.mem_Icc, e]
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
  have key := intervalIntegral.integral_interval_sub_left (hI s hs') (hI α hα)
  rw [← key]
  ring

/-- FTC in the centred variable: a function with continuous derivative `g(s)` at `m + s` on the interior,
continuous on the closed piece, is the anchored primitive of `g`. -/
theorem prim_eq {T g : ℝ → ℂ} {m hl : ℝ} (hT : ContinuousOn T (Set.Icc (m - hl) (m + hl)))
    (hg : ContinuousOn g (Set.Icc (-hl) hl))
    (hd : ∀ s ∈ Set.Ioo (-hl) hl, HasDerivAt T (g s) (m + s)) :
    ∀ s ∈ Set.Icc (-hl) hl, T (m + s) = T (m - hl) + ∫ u in (-hl)..s, g u := by
  intro s hs
  have h1 : ∫ u in (-hl)..s, g u = T (m + s) - T (m + -hl) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u => T (m + u)) hs.1 ?_ ?_ ?_
    · refine hT.comp (continuous_const.add continuous_id).continuousOn (fun u hu => ?_)
      exact ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
    · intro u hu
      exact HasDerivAt.comp_const_add m u (hd u ⟨hu.1, lt_of_lt_of_le hu.2 hs.2⟩)
    · refine ContinuousOn.intervalIntegrable (hg.mono ?_)
      rw [Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc le_rfl hs.2
  have e : T (m + -hl) = T (m - hl) := by rw [← sub_eq_add_neg]
  rw [h1, e]; ring

/-! ## The corrected piece integral -/

def pieceHalf (pc : TubePiece) : ℚ := (pc.t₁ - pc.t₀) / 2

def pieceMid (pc : TubePiece) : ℚ := (pc.t₀ + pc.t₁) / 2

def pieceH (S : ℕ) (pc : TubePiece) : ℕ := ⌈pieceHalf pc * (S : ℚ)⌉₊

/-- The leg point on the piece as a model in the offset `s` from the midpoint. -/
def pieceZ {n : ℕ} (S : ℕ) (xs : Fin n → FBall) (l : LegSpec n) (pc : TubePiece) : TModel :=
  TModel.add (TModel.const (pieceH S pc) (l.pointBall S xs (pieceMid pc)))
    (TModel.scale S (l.velocityBall S xs) (TModel.var S (pieceH S pc)))

def pieceLo (S : ℕ) (pc : TubePiece) : FBall :=
  FBall.ofFrac S (-(pieceHalf pc)).num (-(pieceHalf pc)).den

def pieceHi (S : ℕ) (pc : TubePiece) : FBall :=
  FBall.ofFrac S (pieceHalf pc).num (pieceHalf pc).den

/-- One piece: from the constants `(F'(start), F(start))` at the piece start `t₀`, the integral of the
differential over `[t₀, t₁]` and the constants at `t₁`. -/
def pieceIntegral2? {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (R : CurveFun n)
    (xs : Fin n → FBall) (l : LegSpec n) (pc : TubePiece) (d : ClosedFormDifferential)
    (consts : FBall × FBall) : Option (FBall × FBall × FBall) :=
  (solveRoot? S st P xs (pieceZ S xs l pc) pc.disc).bind fun Y =>
    (R.evalTM? S xs (pieceZ S xs l pc) Y).bind fun F2 =>
      let v := TModel.const (pieceH S pc) (l.velocityBall S xs)
      let Fp := anchoredAt S (TModel.mul S F2 v) consts.1 (pieceLo S pc)
      let F := anchoredAt S (TModel.mul S Fp v) consts.2 (pieceLo S pc)
      (integrandTM (n := n) S d (pieceZ S xs l pc) Fp F v).map fun g =>
        let G := anchoredAt S g FBall.zero (pieceLo S pc)
        (FBall.sub (TModel.evalBall S G (pieceHi S pc)) (TModel.evalBall S G (pieceLo S pc)),
          TModel.evalBall S Fp (pieceHi S pc), TModel.evalBall S F (pieceHi S pc))

/-- The leg integral along tracked pieces: `(integral, F'(end), F(end))`, each piece by `pieceIntegral2?`
(pw-assemble-4: replaces the deleted unsound `Model.legIntegralEnclosure?`). -/
def legIntegralEnclosure? {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (R : CurveFun n)
    (xs : Fin n → FBall) (l : LegSpec n) (pieces : List TubePiece) (d : ClosedFormDifferential)
    (consts : FBall × FBall) : Option (FBall × FBall × FBall) :=
  pieces.foldl (fun (acc : Option (FBall × FBall × FBall)) pc =>
    acc.bind fun a =>
      (pieceIntegral2? S st P R xs l pc d (a.2.1, a.2.2)).map fun b =>
        (FBall.add a.1 b.1, b.2.1, b.2.2)) (some (FBall.zero, consts.1, consts.2))

/-- Soundness of one piece: for the exact lift `y` on the piece and the exact `F'` (`fp`) and `F` (`f`)
along it, the output balls contain the piece integral and the values at the piece end. -/
theorem pieceIntegral2?_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {R : CurveFun n} {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j))
    {l : LegSpec n} {pc : TubePiece} (hle : pc.t₀ ≤ pc.t₁) {d : ClosedFormDifferential}
    {consts : FBall × FBall} {out : FBall × FBall × FBall}
    (h : pieceIntegral2? S st P R xs l pc d consts = some out)
    {y fp f : ℝ → ℂ}
    (huniq : ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, ∀ y', pc.disc.Contains S y' →
        P.eval x ((l.at x).point t) y' = 0 → y' = y t)
    (hfpc : ContinuousOn fp (Set.Icc (pc.t₀ : ℝ) pc.t₁))
    (hfpd : ∀ t ∈ Set.Ioo (pc.t₀ : ℝ) pc.t₁,
      HasDerivAt fp (R.value x ((l.at x).point t) (y t) * (l.at x).velocity) t)
    (hfc : ContinuousOn f (Set.Icc (pc.t₀ : ℝ) pc.t₁))
    (hfd : ∀ t ∈ Set.Ioo (pc.t₀ : ℝ) pc.t₁, HasDerivAt f (fp t * (l.at x).velocity) t)
    (h1 : consts.1.Contains S (fp pc.t₀)) (h2 : consts.2.Contains S (f pc.t₀)) :
    out.1.Contains S (∫ t in (pc.t₀ : ℝ)..pc.t₁,
        integrandVal d ((l.at x).point t) (fp t) (f t) (l.at x).velocity) ∧
      out.2.1.Contains S (fp pc.t₁) ∧ out.2.2.Contains S (f pc.t₁) ∧
      (d = ClosedFormDifferential.logarithmicPhaseDerivative →
        ∀ t ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁, f t ≠ 0) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold pieceIntegral2? at h
  obtain ⟨Y, hY, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨F2, hF2, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  obtain ⟨g, hg, hout⟩ := Option.map_eq_some_iff.1 h
  subst hout
  -- real quantities
  set m : ℝ := ((pieceMid pc : ℚ) : ℝ) with hm
  set hl : ℝ := ((pieceHalf pc : ℚ) : ℝ) with hhl
  have ht01 : (pc.t₀ : ℝ) ≤ pc.t₁ := by exact_mod_cast hle
  have hhl0 : 0 ≤ hl := by rw [hhl, pieceHalf]; push_cast; linarith
  have hlo : m - hl = pc.t₀ := by rw [hm, hhl, pieceMid, pieceHalf]; push_cast; ring
  have hhi : m + hl = pc.t₁ := by rw [hm, hhl, pieceMid, pieceHalf]; push_cast; ring
  have hH : hl ≤ (pieceH S pc : ℝ) / S := by
    rw [le_div_iff₀ hS']
    have h0 := Nat.le_ceil (pieceHalf pc * (S : ℚ))
    have h0' : ((pieceHalf pc * (S : ℚ) : ℚ) : ℝ) ≤ ((pieceH S pc : ℕ) : ℝ) := by
      unfold pieceH; exact_mod_cast h0
    push_cast at h0'
    exact h0'
  have hmem : ∀ s : ℝ, |s| ≤ hl → m + s ∈ Set.Icc (pc.t₀ : ℝ) pc.t₁ := by
    intro s hs
    rw [abs_le] at hs
    exact ⟨by rw [← hlo]; linarith [hs.1], by rw [← hhi]; linarith [hs.2]⟩
  have hmemO : ∀ s : ℝ, s ∈ Set.Ioo (-hl) hl → m + s ∈ Set.Ioo (pc.t₀ : ℝ) pc.t₁ := by
    intro s hs
    exact ⟨by rw [← hlo]; linarith [hs.1], by rw [← hhi]; linarith [hs.2]⟩
  have hIcc : Set.Icc (-hl) hl ⊆ Set.Icc (-(pieceH S pc : ℝ) / S) ((pieceH S pc : ℝ) / S) := by
    refine Set.Icc_subset_Icc ?_ hH
    rw [neg_div]; linarith
  -- the leg point and the root
  have hZ0 := l.pointBall_sound hS hxs (pieceMid pc)
  have hv := l.velocityBall_sound hS hxs
  have hZm := TModel.add_sound' hS (TModel.const_sound hS (h := pieceH S pc) hZ0)
      (TModel.scale_sound hS hv (TModel.var_sound hS (pieceH S pc)))
  have hZc : (pieceZ S xs l pc).Contains S (fun s : ℝ => (l.at x).point (m + s)) := by
    refine TModel.congr_on hZm (fun s _ => ?_)
    have := Leg.point_sub (l.at x) (m + s) m
    have e : (((m + s : ℝ)) : ℂ) - (m : ℂ) = (s : ℂ) := by push_cast; ring
    rw [e] at this
    show (l.at x).point m + (l.at x).velocity * (s : ℂ) = (l.at x).point (m + s)
    linear_combination (-1 : ℂ) * this
  have hZh : (pieceZ S xs l pc).h = pieceH S pc := by
    simp [pieceZ, TModel.add, TModel.const, TModel.scale, TModel.var]
  obtain ⟨y', hY', hroot⟩ := solveRoot?_sound hS hxs hZc hY
  have hYh : Y.h = (pieceZ S xs l pc).h := rp_solveRoot_h hY
  have hrootS : ∀ s : ℝ, |s| ≤ hl → y' s = y (m + s) := by
    intro s hs
    have hs' : |s| ≤ ((pieceZ S xs l pc).h : ℝ) / S := by rw [hZh]; exact hs.trans hH
    obtain ⟨hr0, hrd⟩ := hroot s hs'
    exact huniq (m + s) (hmem s hs) (y' s) hrd hr0
  obtain ⟨-, hF2c⟩ := CurveFun.evalTM?_sound hS R hxs hZc hY' hF2
  have hF2h : F2.h = pieceH S pc := (rp_evalTM_h hYh hF2).trans hZh
  have hvc : (TModel.const (pieceH S pc) (l.velocityBall S xs)).Contains S (fun _ => (l.at x).velocity) :=
    TModel.const_sound hS hv
  have hvh : (TModel.const (pieceH S pc) (l.velocityBall S xs)).h = pieceH S pc := rfl
  -- anchors
  have hloC : (pieceLo S pc).Contains S (((-hl : ℝ)) : ℂ) := by
    have := ofFrac_rat_sound hS (-(pieceHalf pc))
    unfold pieceLo
    have e : ((-hl : ℝ) : ℂ) = ((-(pieceHalf pc) : ℚ) : ℂ) := by rw [hhl]; push_cast; ring
    rw [e]; exact this
  have hhiC : (pieceHi S pc).Contains S ((hl : ℝ) : ℂ) := by
    have := ofFrac_rat_sound hS (pieceHalf pc)
    unfold pieceHi
    have e : ((hl : ℝ) : ℂ) = ((pieceHalf pc : ℚ) : ℂ) := by rw [hhl]; push_cast; ring
    rw [e]; exact this
  have hαabs : |(-hl : ℝ)| ≤ (pieceH S pc : ℝ) / S := by rw [abs_neg, abs_of_nonneg hhl0]; exact hH
  have hhlabs : |hl| ≤ (pieceH S pc : ℝ) / S := by rw [abs_of_nonneg hhl0]; exact hH
  -- level 1: F'
  set ψ : ℝ → ℂ := fun s => R.value x ((l.at x).point (m + s)) (y' s) * (l.at x).velocity with hψdef
  have hψ : (TModel.mul S F2 (TModel.const (pieceH S pc) (l.velocityBall S xs))).Contains S ψ :=
    TModel.mul_sound' hS hF2c hvc
  have hMvh : (TModel.mul S F2 (TModel.const (pieceH S pc) (l.velocityBall S xs))).h = pieceH S pc := by
    show min F2.h (pieceH S pc) = _
    rw [hF2h]; simp
  have hFp := anchoredAt_sound hS hψ h1 hloC (α := -hl) (by rw [hMvh]; exact hαabs)
  have hΦ : ∀ s : ℝ, |s| ≤ hl → fp (m + s) = fp pc.t₀ + ∫ u in (-hl)..s, ψ u := by
    intro s hs
    have hs2 : s ∈ Set.Icc (-hl) hl := abs_le.1 hs
    have := prim_eq (T := fp) (g := ψ) (m := m) (hl := hl) (by rw [hlo, hhi]; exact hfpc)
      (hψ.1.mono (by rw [hMvh]; exact hIcc)) (fun u hu => by
        have hd := hfpd (m + u) (hmemO u hu)
        have hy' : y' u = y (m + u) := hrootS u (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
        show HasDerivAt fp (R.value x ((l.at x).point (m + u)) (y' u) * (l.at x).velocity) (m + u)
        rw [hy']; exact hd) s hs2
    rw [this, hlo]
  -- level 2: F
  have hA2 := TModel.mul_sound' hS hFp hvc
  have hA2h : (TModel.mul S (anchoredAt S (TModel.mul S F2 (TModel.const (pieceH S pc) (l.velocityBall S xs)))
      consts.1 (pieceLo S pc)) (TModel.const (pieceH S pc) (l.velocityBall S xs))).h = pieceH S pc := by
    show min (anchoredAt S _ _ _).h (pieceH S pc) = _
    rw [anchoredAt_h, hMvh]; simp
  have hF := anchoredAt_sound hS hA2 h2 hloC (α := -hl) (by rw [hA2h]; exact hαabs)
  have hΘ : ∀ s : ℝ, |s| ≤ hl → f (m + s) =
      f pc.t₀ + ∫ u in (-hl)..s, (fp pc.t₀ + ∫ w in (-hl)..u, ψ w) * (l.at x).velocity := by
    intro s hs
    have hs2 : s ∈ Set.Icc (-hl) hl := abs_le.1 hs
    have := prim_eq (T := f) (g := fun u => (fp pc.t₀ + ∫ w in (-hl)..u, ψ w) * (l.at x).velocity)
      (m := m) (hl := hl) (by rw [hlo, hhi]; exact hfc)
      (hA2.1.mono (by rw [hA2h]; exact hIcc)) (fun u hu => by
        have hd := hfd (m + u) (hmemO u hu)
        have hu' : |u| ≤ hl := abs_le.2 ⟨hu.1.le, hu.2.le⟩
        rw [hΦ u hu'] at hd
        exact hd) s hs2
    rw [this, hlo]
  -- level 3: the integrand and its primitive
  have hFh : (anchoredAt S (TModel.mul S (anchoredAt S (TModel.mul S F2 (TModel.const (pieceH S pc)
      (l.velocityBall S xs))) consts.1 (pieceLo S pc)) (TModel.const (pieceH S pc) (l.velocityBall S xs)))
      consts.2 (pieceLo S pc)).h = pieceH S pc := by
    rw [anchoredAt_h]; exact hA2h
  have hFph : (anchoredAt S (TModel.mul S F2 (TModel.const (pieceH S pc) (l.velocityBall S xs)))
      consts.1 (pieceLo S pc)).h = pieceH S pc := by
    rw [anchoredAt_h]; exact hMvh
  obtain ⟨hlogne, hgc⟩ := integrandTM_sound hS hZc hFp hF hvc hg
  have hgh := rp_integrandTM_h hZh hFph hFh hvh hg
  have hG := anchoredAt_sound hS hgc (FBall.zero_sound S) hloC (α := -hl) (by rw [hgh]; exact hαabs)
  have hGhi := TModel.evalBall_sound hS hG hhiC (by rw [anchoredAt_h, hgh]; exact hhlabs)
  have hGlo := TModel.evalBall_sound hS hG hloC (by rw [anchoredAt_h, hgh]; exact hαabs)
  have hFphi := TModel.evalBall_sound hS hFp hhiC (by rw [anchoredAt_h, hMvh]; exact hhlabs)
  have hFhi := TModel.evalBall_sound hS hF hhiC (by rw [anchoredAt_h, hA2h]; exact hhlabs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub := FBall.sub_sound hGhi hGlo
    have hint : ∫ t in (pc.t₀ : ℝ)..pc.t₁,
        integrandVal d ((l.at x).point t) (fp t) (f t) (l.at x).velocity =
        ∫ u in (-hl)..hl, integrandVal d ((l.at x).point (m + u))
          (fp pc.t₀ + ∫ w in (-hl)..u, ψ w)
          (f pc.t₀ + ∫ w in (-hl)..u, (fp pc.t₀ + ∫ w' in (-hl)..w, ψ w') * (l.at x).velocity)
          (l.at x).velocity := by
      have hc := intervalIntegral.integral_comp_add_left (a := -hl) (b := hl)
        (fun t => integrandVal d ((l.at x).point t) (fp t) (f t) (l.at x).velocity) m
      have e1 : m + -hl = pc.t₀ := by rw [← sub_eq_add_neg]; exact hlo
      rw [e1, hhi] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      have hu' : |u| ≤ hl := by
        rw [Set.uIcc_of_le (by linarith)] at hu
        exact abs_le.2 hu
      show integrandVal d ((l.at x).point (m + u)) (fp (m + u)) (f (m + u)) (l.at x).velocity = _
      rw [hΦ u hu', hΘ u hu']
    rw [hint]
    have e2 : (∫ u in (-hl)..hl, integrandVal d ((l.at x).point (m + u))
          (fp pc.t₀ + ∫ w in (-hl)..u, ψ w)
          (f pc.t₀ + ∫ w in (-hl)..u, (fp pc.t₀ + ∫ w' in (-hl)..w, ψ w') * (l.at x).velocity)
          (l.at x).velocity) =
        ((0 : ℂ) + ∫ u in (-hl)..hl, integrandVal d ((l.at x).point (m + u))
          (fp pc.t₀ + ∫ w in (-hl)..u, ψ w)
          (f pc.t₀ + ∫ w in (-hl)..u, (fp pc.t₀ + ∫ w' in (-hl)..w, ψ w') * (l.at x).velocity)
          (l.at x).velocity) -
        ((0 : ℂ) + ∫ u in (-hl)..(-hl), integrandVal d ((l.at x).point (m + u))
          (fp pc.t₀ + ∫ w in (-hl)..u, ψ w)
          (f pc.t₀ + ∫ w in (-hl)..u, (fp pc.t₀ + ∫ w' in (-hl)..w, ψ w') * (l.at x).velocity)
          (l.at x).velocity) := by
      simp
    rw [e2]
    exact hsub
  · have := hΦ hl (by rw [abs_of_nonneg hhl0])
    rw [hhi] at this
    rw [this]; exact hFphi
  · have := hΘ hl (by rw [abs_of_nonneg hhl0])
    rw [hhi] at this
    rw [this]; exact hFhi
  · intro hd t ht
    have hs : |t - m| ≤ hl := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hlo, hhi]
    have hne := hlogne hd (t - m) (by rw [hFh]; exact hs.trans hH)
    have e : f t = f pc.t₀ + ∫ u in (-hl)..(t - m), (fp pc.t₀ + ∫ w in (-hl)..u, ψ w) * (l.at x).velocity := by
      have := hΘ (t - m) hs
      rwa [show m + (t - m) = t by ring] at this
    rw [e]; exact hne

end CatalanCore.Uniform.Decay.Machine
