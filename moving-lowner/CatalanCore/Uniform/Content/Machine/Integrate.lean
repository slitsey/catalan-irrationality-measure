module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityAETail
public import CatalanCore.Uniform.Content.Generic.UR.GuardedTermsTail

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Set MeasureTheory

private theorem headDensity_zero_outside (lo hi : ℚ) (head : List GuardedAffineTerm)
    {x : ℝ} (hx : x ∉ Ioo (lo : ℝ) (hi : ℝ)) :
    guardedAffineDensity .direct (guardedAffineEmit lo hi head) x = 0 := by
  unfold guardedAffineDensity
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hl, _, hr⟩ := guardedAffineEmit_bounds lo hi head hp
  have hl' : (lo : ℝ) ≤ (p.lower : ℝ) := by exact_mod_cast hl
  have hr' : (p.upper : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hr
  have hn : x ∉ Ioo (p.lower : ℝ) (p.upper : ℝ) := fun hx' =>
    hx ⟨hl'.trans_lt hx'.1, hx'.2.trans_le hr'⟩
  simp [GuardedAffineInterval.density, GuardedCoordinate.physicalWindow, indicator_of_notMem hn]

private theorem tailValue_wf (U P : ℚ) (tail : List GuardedTailInterval)
    (hU : 0 < U) (hP : 0 < P)
    (hTail : ∀ t ∈ tail, U ≤ t.lower ∧ t.lower < t.upper) :
    (guardedTailValue P tail).WF := by
  induction tail with
  | nil => simp [guardedTailValue, ClosedExpr.WF]
  | cons t ts ih =>
    have ht := hTail t List.mem_cons_self
    have hl : 0 < t.lower := hU.trans_le ht.1
    have hu : 0 < t.upper := hl.trans ht.2
    have hval : (t.value P).WF := by
      simp [GuardedTailInterval.value, ClosedExpr.WF, GuardedTailInterval.residues,
        GuardedTailInterval.endPoint, div_pos hl hP, div_pos hu hP]
    exact ClosedExpr.add_wf hval (ih fun s hs => hTail s (List.mem_cons_of_mem _ hs))

private theorem integrateEmitted (E : GExpr) {X : ℚ} (h : E.WFCore X)
    (t : E.TailAE X) (head : List GuardedAffineTerm)
    (hHead : E.cont =ᵐ[volume.restrict (Ioo (t.start : ℝ)⁻¹ (X : ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit (1 / t.start) X head))
    (hInt : IntegrableOn (guardedTailIntegrand t.start t.period
      (guardedTailEmit t.start t.period t.terms)) (Ioi (t.start : ℝ))) :
    let e := guardedIntegralValue .direct (guardedAffineEmit (1 / t.start) X head) t.period
      (guardedTailEmit t.start t.period t.terms)
    (∫ x in Ioo 0 (X : ℝ), E.cont x) = e.eval ∧ e.WF := by
  dsimp only
  let u : ℝ := (t.start : ℝ)⁻¹
  let H := guardedAffineDensity .direct (guardedAffineEmit (1 / t.start) X head)
  let T := guardedTailPhysicalDensity t.start t.period (guardedTailEmit t.start t.period t.terms)
  let W : Set ℝ := Ioo 0 (X : ℝ)
  have hu : 0 < u := inv_pos.mpr (Rat.cast_pos.mpr t.start_pos)
  have hCast : ((1 / t.start : ℚ) : ℝ) = u := by
    simp only [one_div, Rat.cast_inv, u]
  have huX : u ≤ (X : ℝ) := by
    have hQ : 1 / t.start ≤ X := (div_le_iff₀ t.start_pos).mpr
      (by simpa only [mul_comm X] using (div_le_iff₀ h.window_pos).mp t.start_ge)
    have hReal : ((1 / t.start : ℚ) : ℝ) ≤ (X : ℝ) := Rat.cast_le.mpr hQ
    rwa [hCast] at hReal
  have hH {x : ℝ} (hx : x ∉ Ioo u (X : ℝ)) : H x = 0 :=
    headDensity_zero_outside (1 / t.start) X head
      (by rwa [hCast])
  have hT {x : ℝ} (hx : x ∉ Ioo 0 u) : T x = 0 := by
    exact indicator_of_notMem hx _
  have hAE : E.cont =ᵐ[volume.restrict W] fun x => H x + T x := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hHead,
      (ae_restrict_iff' measurableSet_Ioo).mp t.agrees, volume.ae_ne u] with x hh ht hx hw
    rcases lt_or_gt_of_ne hx with hx | hx
    · rw [hH (fun m => hx.not_gt m.1), zero_add]
      exact ht ⟨hw.1, hx⟩
    · rw [hT (fun m => hx.not_gt m.2), add_zero]
      exact hh ⟨hx, hw.2⟩
  have hWhole : (∫ x in W, H x + T x) = ∫ x, H x + T x := by
    change (∫ x in Ioo 0 (X : ℝ), H x + T x) = ∫ x, H x + T x
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ Ioo 0 (X : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      change 0 = H x + T x
      rw [hH (fun m => hx ⟨hu.trans m.1, m.2⟩),
        hT (fun m => hx ⟨m.1, m.2.trans_le huX⟩), add_zero]
  refine ⟨(integral_congr_ae hAE).trans (hWhole.trans ?_), ?_⟩
  · exact guardedIntegral_guards_eval .direct (1 / t.start) X head t.start t.period t.terms
      (by intro he; cases he) t.start_pos t.period_pos hInt
  · apply ClosedExpr.collapseDigammaGrids_wf
    apply ClosedExpr.norm_wf
    apply ClosedExpr.add_wf (by simp [ClosedExpr.WF])
    exact tailValue_wf t.start t.period _ t.start_pos t.period_pos
      (fun s hs => ⟨(guardedTailEmit_bounds _ _ _ hs).1, (guardedTailEmit_bounds _ _ _ hs).2.1⟩)

section

variable (compileHead : GExpr → ℚ → ℚ → List GuardedAffineTerm)
  (tailEmit : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm))

/-- CS04. The shared integrator: tail emitter, then head compiler, then guardedIntegralValue. -/
def GExpr.integrate (E : GExpr) (X : ℚ) : Option ClosedExpr :=
  match tailEmit E X with
  | none => none
  | some (U, P, T) =>
      some (guardedIntegralValue .direct (guardedAffineEmit (1 / U) X (compileHead E X U)) P
        (guardedTailEmit U P T))

variable
  (compileHead_ae : ∀ (E : GExpr) {X : ℚ} (h : E.WFCore X) {U : ℚ} (hU : 0 < U)
    (hUX : 1 / X ≤ U),
    E.cont =ᵐ[volume.restrict (Ioo (U : ℝ)⁻¹ (X : ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit (1 / U) X (compileHead E X U)))
  (tailEmit_tailAE : ∀ (E : GExpr) {X : ℚ} (h : E.WFCore X) {U P : ℚ}
    {T : List RootTailTerm} (he : tailEmit E X = some (U, P, T)),
    ∃ t : E.TailAE X, t.start = U ∧ t.period = P ∧ t.terms = T)
  (tailEmit_integrable : ∀ (E : GExpr) {X : ℚ} (h : E.WFCore X) {U P : ℚ}
    {T : List RootTailTerm} (he : tailEmit E X = some (U, P, T)),
    IntegrableOn (guardedTailIntegrand U P (guardedTailEmit U P T)) (Ioi (U : ℝ)))

include compileHead_ae tailEmit_tailAE tailEmit_integrable in
theorem GExpr.integrate_eval (E : GExpr) {X : ℚ} (h : E.WFCore X) {e : ClosedExpr}
    (he : GExpr.integrate compileHead tailEmit E X = some e) :
    (∫ x in Ioo 0 (X : ℝ), E.cont x) = e.eval ∧ e.WF := by
  cases hTail : tailEmit E X with
  | none => simp [GExpr.integrate, hTail] at he
  | some out =>
    obtain ⟨U, P, T⟩ := out
    obtain ⟨t, hU, hP, hT⟩ := tailEmit_tailAE E h hTail
    subst U
    subst P
    subst T
    have he' : guardedIntegralValue .direct
        (guardedAffineEmit (1 / t.start) X (compileHead E X t.start)) t.period
        (guardedTailEmit t.start t.period t.terms) = e := by
      simpa only [GExpr.integrate, hTail, Option.some.injEq] using he
    subst e
    exact integrateEmitted E h t (compileHead E X t.start)
      (compileHead_ae E h t.start_pos t.start_ge) (tailEmit_integrable E h hTail)

#print axioms GExpr.integrate_eval

end

end CatalanCore.Uniform.Content.Generic.UR
