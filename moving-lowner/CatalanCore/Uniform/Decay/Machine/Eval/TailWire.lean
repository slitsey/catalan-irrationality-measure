module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartCompanion
public import CatalanCore.Uniform.Decay.Machine.Eval.RouteLift

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G1-wire: the chart end of the last leg, wired into the route

Part A: the glued root.  The tube root `y` on `[0, t₁]` of a chart-ended leg and the chart branch on `[t₁, 1)`
(`tail_liftAdmissible_glue`) form one continuous root on `[0, 1)`; `liftOf` of it is then the lift of the whole leg.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory

/-- The reparametrisation `[t₁, 1) → [0, 1)` of the tail leg `restrictTo t₁ 1`. -/
theorem restrictTo_point (l : Leg) (t₁ : ℝ) (u : ℝ) :
    (l.restrictTo t₁ 1).point u = l.point (t₁ + u * (1 - t₁)) := by
  have e1 : (l.restrictTo t₁ 1).point u = l.point t₁ + u * (l.point 1 - l.point t₁) := rfl
  rw [e1, Leg.point_eq l t₁, Leg.point_eq l 1, Leg.point_eq l (t₁ + u * (1 - t₁))]
  push_cast; ring

/-- Gluing a tube root on `[0, te]` to a root `c` on an open set `W` above `te` that has the tube's end value as
its limit at `te⁺`: the glued function is continuous on `[a, te] ∪ W`. -/
theorem glue_continuousOn {y c : ℝ → ℂ} {a te : ℝ} {W : Set ℝ} (hW : IsOpen W) (hWte : W ⊆ Set.Ioi te)
    (hy : ContinuousOn y (Set.Icc a te)) (hc : ContinuousOn c W)
    (hlim : Tendsto c (nhdsWithin te (Set.Ioi te)) (nhds (y te))) :
    ContinuousOn (fun t => if t ≤ te then y t else c t) (Set.Icc a te ∪ W) := by
  classical
  set yg : ℝ → ℂ := fun t => if t ≤ te then y t else c t with hyg
  have hyg_le : ∀ t, t ≤ te → yg t = y t := fun t ht => by simp [yg, ht]
  have hyg_gt : ∀ t, te < t → yg t = c t := fun t ht => by simp [yg, not_le.2 ht]
  have hleft : ∀ t ∈ Set.Icc a te, ContinuousWithinAt yg (Set.Icc a te) t := fun t ht =>
    (hy t ht).congr (fun s hs => hyg_le s hs.2) (hyg_le t ht.2)
  have hright : ContinuousWithinAt yg (Set.Ici te) te := by
    have h1 : Tendsto yg (nhdsWithin te (Set.Ioi te)) (nhds (y te)) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (hyg_gt t ht).symm
    have : ContinuousWithinAt yg (Set.Ioi te) te := by
      unfold ContinuousWithinAt; rw [hyg_le te le_rfl]; exact h1
    exact continuousWithinAt_Ioi_iff_Ici.1 this
  intro t ht
  rcases ht with ht | ht
  · rcases lt_or_eq_of_le ht.2 with hlt | heq
    · refine (hleft t ht).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Set.Iio te, isOpen_Iio, hlt, fun s hs => by
        rcases hs.2 with h | h
        · exact h
        · exact absurd (hWte h) (not_lt.2 hs.1.le)⟩
    · subst heq
      have h2 := (hleft t ht).union hright
      refine h2.mono ?_
      intro s hs
      rcases hs with hs | hs
      · exact Or.inl hs
      · exact Or.inr (hWte hs).le
  · have hca : ContinuousAt c t := hc.continuousAt (hW.mem_nhds ht)
    have : ContinuousAt yg t := by
      refine hca.congr ?_
      filter_upwards [hW.mem_nhds ht] with s hs using (hyg_gt s (hWte hs)).symm
    exact this.continuousWithinAt

/-- The tube root of a chart-ended leg on `[a, t₁]` extends, by the chart branch, to one root of the curve on
`[0, 1)` with `lead ≠ 0`, `P_y ≠ 0`, `den F'' ≠ 0` on all of `[a, 1)`. -/
theorem glued_root_from {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n) (a : ℝ)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (h0 : a ≤ tail.t₁) (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {y : ℝ → ℂ} (hyc : ContinuousOn y (Set.Icc a tail.t₁))
    (hsheet : ∀ t ∈ Set.Icc a tail.t₁, ((l.at x).point t, y t) ∈ f.poly.sheets x)
    (hdisc : tail.disc.Contains S (y tail.t₁))
    (hden : ∀ t ∈ Set.Icc a tail.t₁, f.secondDerivative.den.eval x ((l.at x).point t) (y t) ≠ 0) :
    ∃ yg : ℝ → ℂ, (∀ t ∈ Set.Icc a tail.t₁, yg t = y t) ∧ ContinuousOn yg (Set.Ico a 1) ∧
      (∀ t ∈ Set.Ico a 1, f.poly.eval x ((l.at x).point t) (yg t) = 0) ∧
      (∀ t ∈ Set.Ico a 1, (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0) ∧
      (∀ t ∈ Set.Ico a 1, cpolyAt f.poly.lead x ((l.at x).point t) ≠ 0) ∧
      (∀ t ∈ Set.Ico a 1, f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0) := by
  classical
  obtain ⟨s', hadm, hglue⟩ := tail_liftAdmissible_glue f hS st b cert hx l tail zr tauS ch htd hv ht01 ht1 htube
  set te : ℝ := (tail.t₁ : ℝ) with hte
  have hc : 0 < 1 - te := by linarith
  let u : ℝ → ℝ := fun t => (t - te) / (1 - te)
  have hu_tt : ∀ t, te + u t * (1 - te) = t := fun t => by simp only [u]; field_simp; ring
  have hu_int : ∀ t ∈ Set.Ioo te 1, u t ∈ Set.Ioo (0 : ℝ) 1 := by
    intro t ht
    refine ⟨div_pos (by linarith [ht.1]) hc, ?_⟩
    rw [div_lt_one hc]; linarith [ht.2]
  let yg : ℝ → ℂ := fun t => if t ≤ te then y t else s'.y (u t)
  have hyg_le : ∀ t, t ≤ te → yg t = y t := fun t ht => by simp [yg, ht]
  have hyg_gt : ∀ t, te < t → yg t = s'.y (u t) := fun t ht => by simp [yg, not_le.2 ht]
  have hint : ((l.at x).restrictTo te 1).interior = Set.Ioo 0 1 := rfl
  have hucont : Continuous u := by simp only [u]; fun_prop
  -- the chart part
  have hch_c : ContinuousOn yg (Set.Ioo te 1) := by
    have h1 : ContinuousOn s'.y (Set.Ioo 0 1) := by have := hadm.1; rwa [hint] at this
    have h2 := h1.comp hucont.continuousOn (fun t ht => hu_int t ht)
    exact h2.congr (fun t ht => hyg_gt t ht.1)
  have hch_s : ∀ t ∈ Set.Ioo te 1, f.poly.eval x ((l.at x).point t) (yg t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0 ∧ cpolyAt f.poly.lead x ((l.at x).point t) ≠ 0 ∧
      f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0 := by
    intro t ht
    have h1 := hadm.2.1 (u t) (by rw [hint]; exact hu_int t ht)
    rw [restrictTo_point, hu_tt] at h1
    rw [hyg_gt t ht.1]
    exact h1
  -- the glue at `te`
  have hy_te_root : f.poly.eval x ((l.at x).point te) (y te) = 0 := (hsheet te ⟨h0, le_rfl⟩).2
  have hlim : Tendsto s'.y (nhdsWithin 0 (Set.Ioi 0)) (nhds (y te)) := by
    refine hglue (y te) hdisc ?_
    have : ((l.at x).restrictTo te 1).point 0 = (l.at x).point te := by
      rw [restrictTo_point]; simp
    rw [this]; exact hy_te_root
  have hmap : Tendsto u (nhdsWithin te (Set.Ioi te)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto u (nhds te) (nhds (u te)) := hucont.continuousAt.tendsto
      have h0' : u te = 0 := by simp [u]
      rw [h0'] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos (by linarith [ht.out]) hc
  have hcont : ContinuousOn yg (Set.Ico a 1) := by
    have hc' : ContinuousOn (fun t => s'.y (u t)) (Set.Ioo te 1) :=
      hch_c.congr (fun t ht => (hyg_gt t ht.1).symm)
    have key := glue_continuousOn (y := y) (c := fun t => s'.y (u t)) (te := te) isOpen_Ioo
      (fun t ht => ht.1) hyc hc' (hlim.comp hmap)
    refine key.mono (fun t ht => ?_)
    by_cases hle : t ≤ te
    · exact Or.inl ⟨ht.1, hle⟩
    · exact Or.inr ⟨not_le.1 hle, ht.2⟩
  have hroot : ∀ t ∈ Set.Ico a 1, f.poly.eval x ((l.at x).point t) (yg t) = 0 ∧
      (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0 ∧ cpolyAt f.poly.lead x ((l.at x).point t) ≠ 0 ∧
      f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0 := by
    intro t ht
    by_cases hle : t ≤ te
    · have htI : t ∈ Set.Icc a te := ⟨ht.1, hle⟩
      have hs := hsheet t htI
      have hsep := (f.poly.mem_base_iff x _).1 hs.1
      rw [hyg_le t hle]
      exact ⟨hs.2, f.poly.pder_ne_zero_of_sheet x hsep.2 hs.2, hsep.1, hden t htI⟩
    · exact hch_s t ⟨not_le.1 hle, ht.2⟩
  exact ⟨yg, fun t ht => hyg_le t ht.2, hcont, fun t ht => (hroot t ht).1, fun t ht => (hroot t ht).2.1,
    fun t ht => (hroot t ht).2.2.1, fun t ht => (hroot t ht).2.2.2⟩


/-- The tube root of a chart-ended leg on `[0, t₁]` extends, by the chart branch, to one root of the curve on
`[0, 1)` with `lead ≠ 0`, `P_y ≠ 0`, `den F'' ≠ 0` on all of `[0, 1)`. -/
theorem glued_root {n : ℕ} (f : CurveForm n) {S : ℕ} (hS : 0 < S) (st : Settings)
    (b : CertifiedParameters n) (cert : PrincipalCert n) {x : Fin n → ℝ} (hx : b.Mem x) (l : LegSpec n)
    (tail : TubePiece) (zr tauS : FBall) (ch : EndChart n)
    (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (hv : ch.valid S st f (b.toBalls S) cert tail zr tauS = true)
    (h0 : (0 : ℝ) ≤ tail.t₁) (ht01 : (tail.t₀ : ℝ) < tail.t₁) (ht1 : (tail.t₁ : ℝ) < 1)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {y : ℝ → ℂ} (hyc : ContinuousOn y (Set.Icc (0 : ℝ) tail.t₁))
    (hsheet : ∀ t ∈ Set.Icc (0 : ℝ) tail.t₁, ((l.at x).point t, y t) ∈ f.poly.sheets x)
    (hdisc : tail.disc.Contains S (y tail.t₁))
    (hden : ∀ t ∈ Set.Icc (0 : ℝ) tail.t₁, f.secondDerivative.den.eval x ((l.at x).point t) (y t) ≠ 0) :
    ∃ yg : ℝ → ℂ, (∀ t ∈ Set.Icc (0 : ℝ) tail.t₁, yg t = y t) ∧ ContinuousOn yg (Set.Ico 0 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, f.poly.eval x ((l.at x).point t) (yg t) = 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, cpolyAt f.poly.lead x ((l.at x).point t) ≠ 0) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0) :=
  glued_root_from f hS st b cert hx l tail zr tauS ch 0 htd hv h0 ht01 ht1 htube hyc hsheet hdisc hden

/-! ### The Krawczyk check of every tube piece (also `ParamDiff.trackLeg_krawczyk`; same statement) -/

theorem trackPieces_krawczyk_tube {n S : ℕ} {st : Settings} {P : CurvePoly n} {xs : Fin n → FBall}
    {l : LegSpec n} : ∀ (ts : List ℚ) (prev : FBall ⊕ PlaceSelector n) {tubes : List TubePiece}
      {dEnd : FBall}, trackPieces S st P xs l ts prev = some (tubes, dEnd) →
      ∀ pc ∈ tubes, krawczykDisc S P xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true := by
  intro ts
  induction ts with
  | nil =>
    intro prev tubes dEnd h pc hpc
    have h0 : tubes = [] := by
      unfold trackPieces at h
      simp at h
      exact h.1
    rw [h0] at hpc
    simp at hpc
  | cons t₀ rest ih =>
    intro prev tubes dEnd h pc hpc
    cases rest with
    | nil =>
      have := trackPieces_nil h
      rw [this] at hpc
      simp at hpc
    | cons t₁ r =>
      obtain ⟨i, ps, e', -, hc, -, hq, rfl⟩ := trackPieces_cons h
      rcases List.mem_cons.1 hpc with rfl | hm
      · unfold RootCover.check at hc
        simp only [Bool.and_eq_true] at hc
        exact List.all_eq_true.1 hc.1.2 i (List.mem_finRange i)
      · exact ih _ hq pc hm

theorem trackLeg_krawczyk_tube {n S : ℕ} {st : Settings} {P : CurvePoly n} {xs : Fin n → FBall}
    {cs : List Cluster} {RC : ℕ} {l : LegSpec n} {init : FBall ⊕ PlaceSelector n} {tubes : List TubePiece}
    {dEnd : FBall} (h : trackLeg S st P xs cs RC l init = some (tubes, dEnd)) :
    ∀ pc ∈ tubes, krawczykDisc S P xs (l.pieceBall S xs pc.t₀ pc.t₁) pc.disc = true := by
  obtain ⟨ts, -, hp⟩ := trackLeg_unfold h
  exact trackPieces_krawczyk_tube ts init hp

/-- `TrackRes` depends on the root only through its values on `[a, b]`. -/
theorem TrackRes.congr {n S : ℕ} {P : CurvePoly n} {x : Fin n → ℝ} {l : LegSpec n} {tubes : List TubePiece}
    {a b : ℚ} {y y' : ℝ → ℂ} (h : TrackRes S P x l tubes a b y) (he : ∀ t ∈ Set.Icc (a : ℝ) b, y' t = y t) :
    TrackRes S P x l tubes a b y' := by
  obtain ⟨hc, hsh, hdisc, hord, hcov, hhd, hlast, hch⟩ := h
  refine ⟨hc.congr (fun t ht => he t ht), fun t ht => by rw [he t ht]; exact hsh t ht, ?_, hord, hcov, hhd,
    hlast, hch⟩
  intro pc hpc t ht
  have hb := hord pc hpc
  have htab : t ∈ Set.Icc (a : ℝ) b := ⟨le_trans (by exact_mod_cast hb.1) ht.1,
    le_trans ht.2 (by exact_mod_cast hb.2.2)⟩
  rw [he t htab]
  exact hdisc pc hpc t ht

/-- The cut-off integral term of a piece (the last scored leg of a realisation enters by it). -/
noncomputable def legFP {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (p : Leg × SheetLift) : ℂ :=
  finitePart fun ε : ℝ => ∫ t in (match p.1.shape with
    | .ray => Set.Icc (0 : ℝ) ε⁻¹ | _ => Set.Icc (0 : ℝ) (1 - ε)), f.density x d p.1 p.2 t

/-- The facts of a chart-ended lift that the tail contribution reads. -/
structure TailCtx {n : ℕ} (S : ℕ) (f : CurveForm n) (x : Fin n → ℝ) (l : LegSpec n) (tail : TubePiece)
    (yg : ℝ → ℂ) : Prop where
  h00 : (0 : ℝ) ≤ tail.t₀
  ht01 : (tail.t₀ : ℝ) < tail.t₁
  ht1 : (tail.t₁ : ℝ) < 1
  hyc : ContinuousOn yg (Set.Ico 0 1)
  hden : ∀ t ∈ Set.Ico (0 : ℝ) 1, f.secondDerivative.den.eval x ((l.at x).point t) (yg t) ≠ 0
  hroot : ∀ t ∈ Set.Ico (0 : ℝ) 1, f.poly.eval x ((l.at x).point t) (yg t) = 0
  hPy : ∀ t ∈ Set.Ico (0 : ℝ) 1, (f.poly.pder .y).eval x ((l.at x).point t) (yg t) ≠ 0
  hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (yg t)


section liftcont
variable {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) {yg : ℝ → ℂ} (c1 c0 : ℂ)

theorem lift_continuous (hyc : ContinuousOn yg (Set.Ico 0 1))
    (hden : ∀ t ∈ Set.Ico (0 : ℝ) 1, f.secondDerivative.den.eval x (l.point t) (yg t) ≠ 0) :
    ContinuousOn (legG f x l yg) (Set.Ico 0 1) ∧ ContinuousOn (liftOf f x l yg c1 c0).value (Set.Ico 0 1) ∧
      ContinuousOn (liftOf f x l yg c1 c0).phase (Set.Ico 0 1) := by
  have hg := legG_continuousOn f x l hyc hden
  have hv := prim0_continuousOn_Ico hg c1
  exact ⟨hg, hv, prim0_continuousOn_Ico (hv.mul continuousOn_const) c0⟩

end liftcont

/-- The window facts of an ABSTRACT lift `s` at a chord end: everything the end theorems read, on the tail window
`[t₁, 1)` of the leg (the root and its simplicity on `(t₀, 1)`, the tube disc on `(t₀, t₁)`, and the two derivative
relations of `value` and `phase` on `[t₁, 1)`). Nothing is asked of `s` on `[0, t₀]`: the leg may be singular at
its start (`TailCtx.win` shows the anchored lift `liftOf` satisfies them). -/
structure TailWin {n : ℕ} (S : ℕ) (f : CurveForm n) (x : Fin n → ℝ) (l : LegSpec n) (tail : TubePiece)
    (s : SheetLift) : Prop where
  h00 : (0 : ℝ) ≤ tail.t₀
  ht01 : (tail.t₀ : ℝ) < tail.t₁
  ht1 : (tail.t₁ : ℝ) < 1
  hyc : ContinuousOn s.y (Set.Ioo (tail.t₀ : ℝ) 1)
  hroot : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, f.poly.eval x ((l.at x).point t) (s.y t) = 0
  hPy : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) 1, (f.poly.pder .y).eval x ((l.at x).point t) (s.y t) ≠ 0
  hdisc : ∀ t ∈ Set.Ioo (tail.t₀ : ℝ) tail.t₁, tail.disc.Contains S (s.y t)
  hvc : ContinuousOn s.value (Set.Ico (tail.t₁ : ℝ) 1)
  hphc : ContinuousOn s.phase (Set.Ico (tail.t₁ : ℝ) 1)
  hvd : ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1,
    HasDerivAt s.value (f.secondDerivative.value x ((l.at x).point t) (s.y t) * (l.at x).velocity) t
  hphd : ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1, HasDerivAt s.phase (s.value t * (l.at x).velocity) t

/-- The anchored lift `liftOf` of a `TailCtx` satisfies the window facts. -/
theorem TailCtx.win {n S : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {l : LegSpec n} {tail : TubePiece}
    {yg : ℝ → ℂ} (ctx : TailCtx S f x l tail yg) (c1 c0 : ℂ) :
    TailWin S f x l tail (liftOf f x (l.at x) yg c1 c0) := by
  obtain ⟨hg, hv, hph⟩ := lift_continuous f x (l.at x) c1 c0 ctx.hyc ctx.hden
  have hm0 : ∀ t : ℝ, (tail.t₁ : ℝ) ≤ t → (0 : ℝ) ≤ t := fun t ht =>
    le_trans ctx.h00 (le_trans ctx.ht01.le ht)
  have hmI : Set.Ico (tail.t₁ : ℝ) 1 ⊆ Set.Ico (0 : ℝ) 1 := fun t ht => ⟨hm0 t ht.1, ht.2⟩
  have hmO : Set.Ioo (tail.t₀ : ℝ) 1 ⊆ Set.Ico (0 : ℝ) 1 := fun t ht => ⟨le_trans ctx.h00 ht.1.le, ht.2⟩
  have hmP : ∀ t ∈ Set.Ioo (tail.t₁ : ℝ) 1, t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨lt_of_le_of_lt (hm0 _ le_rfl) ht.1, ht.2⟩
  refine ⟨ctx.h00, ctx.ht01, ctx.ht1, ctx.hyc.mono hmO, fun t ht => ctx.hroot t (hmO ht),
    fun t ht => ctx.hPy t (hmO ht), ctx.hdisc, hv.mono hmI, hph.mono hmI, fun t ht => ?_, fun t ht => ?_⟩
  · exact prim0_hasDerivAt hg c1 (hmP t ht)
  · exact prim0_hasDerivAt (hv.mul continuousOn_const) c0 (hmP t ht)


/-- The family form of `TailCtx.win`: a family of lifts `s x` that are anchored `liftOf`s with `TailCtx` and
junction values in the balls `f1, f0` satisfies the window facts with the same junction values. -/
theorem TailCtx.win_family {n S : ℕ} {f : CurveForm n} {l : LegSpec n} {tail : TubePiece}
    (b : CertifiedParameters n) (s : (Fin n → ℝ) → SheetLift) {f1 f0 : FBall}
    (hlift : ∀ x, b.Mem x → ∃ (yg : ℝ → ℂ) (c1 c0 : ℂ), TailCtx S f x l tail yg ∧
      s x = liftOf f x (l.at x) yg c1 c0 ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁)) :
    ∀ x, b.Mem x → TailWin S f x l tail (s x) ∧ f1.Contains S ((s x).value tail.t₁) ∧
      f0.Contains S ((s x).phase tail.t₁) := by
  intro x hx
  obtain ⟨yg, c1, c0, ctx, hs, hf1, hf0⟩ := hlift x hx
  rw [hs] at hf1 hf0 ⊢
  exact ⟨ctx.win c1 c0, hf1, hf0⟩

end CatalanCore.Uniform.Decay.Machine
