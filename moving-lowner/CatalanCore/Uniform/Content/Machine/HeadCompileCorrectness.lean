module

public import CatalanCore.Uniform.Content.Machine.HeadCompilePrimitives
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityEmit

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile
open GuardedDensity MeasureTheory Set Filter

theorem foldForms_sound {ι : Type} (parts : ι → List (Run Form)) (order : List ι)
    (F : ι → ℝ) (acc : List (Run Form)) (A x : ℝ)
    (ha : ∀ r ∈ acc, r.Active x → formValue r.value x = A)
    (hf : ∀ i ∈ order, ∀ r ∈ parts i, r.Active x → formValue r.value x = F i)
    (r : Run Form) (hr : r ∈ order.foldl (fun out i => Run.overlay addForms out (parts i)) acc)
    (hx : r.Active x) : formValue r.value x = A+(order.map F).sum := by
  induction order generalizing acc A r with
  | nil => simpa only [List.foldl_nil,List.map_nil,List.sum_nil,add_zero] using ha r hr hx
  | cons i is ih =>
    have hnew : ∀ p ∈ Run.overlay addForms acc (parts i), p.Active x →
        formValue p.value x = A+F i := by
      intro p hp hpx
      obtain ⟨a,ha',b,hb',hp⟩ := Run.overlay_sound addForms acc (parts i) p hp
      have hv := Run.overlap_active addForms a b p hp x hpx
      rw [hv.2.2,formValue_add,ha a ha' hv.1,hf i List.mem_cons_self b hb' hv.2.1]
    have htail := ih (acc := Run.overlay addForms acc (parts i)) (A := A+F i) hnew
      (fun j hj => hf j (List.mem_cons_of_mem _ hj)) r hr hx
    simpa only [List.foldl_cons,List.map_cons,List.sum_cons,add_assoc] using htail

theorem extrema_sound (isMin : Bool) (as bs : List (Run Form)) (A B x : ℝ)
    (ha : ∀ r ∈ as, r.Active x → formValue r.value x = A)
    (hb : ∀ r ∈ bs, r.Active x → formValue r.value x = B)
    (r : Run Form) (hr : r ∈ extrema isMin as bs) (hx : r.Active x) :
    formValue r.value x = if isMin then Min.min A B else Max.max A B := by
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  have hpx := (extremumRun_partition isMin p).active r hr x hx
  obtain ⟨a,ha',b,hb',hp⟩ := Run.overlay_sound Prod.mk as bs p hp
  have h := Run.overlap_active Prod.mk a b p hp x hpx
  have hv := extremumRun_sound isMin p r hr x hx
  simpa only [h.2.2,ha a ha' h.1,hb b hb' h.2.1] using hv

theorem compileAt_sound (E : GExpr) (env : List ℤ) (lo hi : ℚ) (hlo : 0 < lo)
    (r : Run Form) (hr : r ∈ compileAt env lo hi E) (x : ℝ) (hx : r.Active x) :
    formValue r.value x = E.contAt env x := by
  classical
  induction E generalizing env lo hi r with
  | affine a b offset =>
    rw [single_value _ _ _ r hr]
    rfl
  | integer a =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have h := integerRuns_sound env lo hi a hlo p hp x hx
    simpa only [Run.map,formValue,GExpr.contAt,Rat.cast_intCast,Rat.cast_zero,zero_mul,add_zero]
      using congrArg (fun z : ℤ => (z : ℝ)) h
  | add a b ha hb =>
    obtain ⟨p,hp,q,hq,hr⟩ := Run.overlay_sound addForms _ _ r hr
    have h := Run.overlap_active addForms p q r hr x hx
    change formValue r.value x = a.contAt env x+b.contAt env x
    rw [h.2.2,formValue_add,ha env lo hi hlo p hp h.1,hb env lo hi hlo q hq h.2.1]
  | scale c a ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    simpa only [Run.map,GExpr.contAt] using (formValue_scale c p.value x).trans
      (congrArg (fun v : ℝ => (c : ℝ)*v) (ha env lo hi hlo p hp hx))
  | indexScale c a ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    simpa only [Run.map,GExpr.contAt,Rat.cast_intCast] using
      (formValue_scale (c.eval env : ℚ) p.value x).trans
        (congrArg (fun v : ℝ => ((c.eval env : ℚ) : ℝ)*v) (ha env lo hi hlo p hp hx))
  | choose g a b ha hb =>
    obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
    have hpl : 0 < p.lower := hlo.trans_le ((guardRuns_partition env lo hi g hlo).bounds p hp).1
    by_cases hv : p.value = true
    · simp only [if_pos hv] at hr
      have hwin := (compileAt_partition a env p.lower p.upper hpl).active r hr x hx
      have hg := guardRuns_sound env lo hi g hlo p hp x hwin
      simpa only [GExpr.contAt,if_pos (hg.mp hv)] using ha env p.lower p.upper hpl r hr hx
    · simp only [if_neg hv] at hr
      have hwin := (compileAt_partition b env p.lower p.upper hpl).active r hr x hx
      have hg := guardRuns_sound env lo hi g hlo p hp x hwin
      have hn : ¬g.cont env x := fun h => hv (hg.mpr h)
      simpa only [GExpr.contAt,if_neg hn] using hb env p.lower p.upper hpl r hr hx
  | min a b ha hb =>
    simpa [GExpr.contAt] using extrema_sound true _ _ (a.contAt env x) (b.contAt env x) x
      (ha env lo hi hlo) (hb env lo hi hlo) r hr hx
  | max a b ha hb =>
    simpa [GExpr.contAt] using extrema_sound false _ _ (a.contAt env x) (b.contAt env x) x
      (ha env lo hi hlo) (hb env lo hi hlo) r hr hx
  | sum l u body ih =>
    obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
    have hbound := Run.partition_overlay Prod.mk lo hi _ _
      (integerRuns_partition env lo hi l hlo) (integerRuns_partition env lo hi u hlo)
    have hpl : 0 < p.lower := hlo.trans_le (hbound.bounds p hp).1
    let parts := fun i => compileAt (i::env) p.lower p.upper body
    have hpart := Run.partition_fold addForms p.lower p.upper parts (GExpr.indices p.value.1 p.value.2)
      (single p.lower p.upper (⟨0,0⟩ : Form)) (single_partition _ _ _)
      (fun i _ => compileAt_partition body (i::env) p.lower p.upper hpl)
    have hpx := hpart.active r hr x hx
    obtain ⟨a,ha',b,hb',hp⟩ := Run.overlay_sound Prod.mk _ _ p hp
    have hpair := Run.overlap_active Prod.mk a b p hp x hpx
    have hl : p.value.1 = l.cont env x := by
      rw [hpair.2.2]
      exact integerRuns_sound env lo hi l hlo a ha' x hpair.1
    have hu : p.value.2 = u.cont env x := by
      rw [hpair.2.2]
      exact integerRuns_sound env lo hi u hlo b hb' x hpair.2.1
    have hz : ∀ a ∈ single p.lower p.upper (⟨0,0⟩ : Form), a.Active x → formValue a.value x = 0 := by
      intro a ha hax
      rw [single_value _ _ _ a ha]
      simp [formValue]
    have h := foldForms_sound parts (GExpr.indices p.value.1 p.value.2)
      (fun i => body.contAt (i::env) x) _ 0 x hz
      (fun i _ => ih (i::env) p.lower p.upper hpl) r hr hx
    rw [hl,hu] at h
    simpa only [GExpr.contAt,zero_add] using h
  | labels order body ih =>
    have hz : ∀ a ∈ single lo hi (⟨0,0⟩ : Form), a.Active x → formValue a.value x = 0 := by
      intro a ha hax
      rw [single_value _ _ _ a ha]
      simp [formValue]
    simpa only [GExpr.contAt,zero_add] using foldForms_sound
      (fun i => compileAt (i::env) lo hi body) order (fun i => body.contAt (i::env) x)
      (single lo hi (⟨0,0⟩ : Form)) 0 x hz (fun i _ => ih (i::env) lo hi hlo) r hr hx
  | residue a =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have hb := floorRuns_bounds env lo hi a.toAffine p hp
    have hx0 := (Rat.cast_pos.mpr hlo).trans_le
      ((show (lo : ℝ) ≤ p.lower by exact_mod_cast hb.1).trans hx.1.le)
    have hv := floorRuns_sound env lo hi a.toAffine p hp x hx hx0
    have h := residue_formValue a env p.value x hx0
    rw [hv] at h
    simpa only [Run.map,GExpr.contAt,hv,ReciprocalAffine.cont] using h

theorem term_guard_iff (r : Run Form) (x : ℝ) :
    rootGuard (term r).guards x ↔ r.Active x := by
  constructor
  · intro h
    have hl := h (⟨1,-r.lower,true⟩ : RootAtom) (by simp [term])
    have hu := h (⟨-1,r.upper,true⟩ : RootAtom) (by simp [term])
    have hl : 0 < x-(r.lower : ℝ) := by simpa [RootAtom.holds] using hl
    have hu : 0 < -x+(r.upper : ℝ) := by simpa [RootAtom.holds] using hu
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  · intro h g hg
    have hg : g = (⟨1,-r.lower,true⟩ : RootAtom) ∨ g = (⟨-1,r.upper,true⟩ : RootAtom) := by
      simpa [term] using hg
    rcases hg with rfl | rfl
    · simp only [RootAtom.holds,ite_true,Rat.cast_one,Rat.cast_neg,one_mul]
      linarith only [h.1]
    · simp only [RootAtom.holds,ite_true,Rat.cast_neg,Rat.cast_one,neg_one_mul]
      linarith only [h.2]

/-- The generic exact clipper also supplies the direct-coordinate emitter lemma. -/
theorem termEmitDensity_direct_ae (t : GuardedAffineTerm) (lo hi : ℚ) :
    ∀ᵐ x : ℝ, termEmitDensity t lo hi .direct x =
      (by classical exact if x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x
        then formValue t.form x else 0) := by
  classical
  filter_upwards [guardedClip_mem_ae lo hi t.guards] with x hm
  let i := guardedClip lo hi t.guards
  have hb := guardedClip_bounds lo hi t.guards
  by_cases hlive : i.live = true
  · have hwidth : i.lower.toRat < i.upper.toRat :=
      (RootFraction.toRat_lt _ _ hb.1 hb.2.1).mp hlive
    have hemit : t.emit lo hi = some ⟨i.lower.toRat,i.upper.toRat,t.form.u,t.form.v⟩ := by
      change (if i.live then some (⟨i.lower.toRat,i.upper.toRat,t.form.u,t.form.v⟩ : GuardedAffineInterval) else none) = _
      simp only [if_pos hlive]
    by_cases hc : x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x
    · have hmem := hm.mpr hc
      simp only [termEmitDensity,hemit,GuardedAffineInterval.density,if_pos hwidth,
        GuardedCoordinate.physicalWindow]
      rw [Set.indicator_of_mem hmem,if_pos hc]
      rfl
    · have hmem : x ∉ Ioo (i.lower.toRat : ℝ) (i.upper.toRat : ℝ) := fun h => hc (hm.mp h)
      simp only [termEmitDensity,hemit,GuardedAffineInterval.density,if_pos hwidth,
        GuardedCoordinate.physicalWindow]
      rw [Set.indicator_of_notMem hmem,if_neg hc]
  · have hnotmem : x ∉ Ioo (i.lower.toRat : ℝ) (i.upper.toRat : ℝ) := by
      intro h
      exact hlive ((RootFraction.toRat_lt _ _ hb.1 hb.2.1).mpr (Rat.cast_lt.mp (h.1.trans h.2)))
    have hc : ¬(x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x) := fun h => hnotmem (hm.mpr h)
    have hemit : t.emit lo hi = none := by
      change (if i.live then some (⟨i.lower.toRat,i.upper.toRat,t.form.u,t.form.v⟩ : GuardedAffineInterval) else none) = _
      simp only [if_neg hlive]
    simp only [termEmitDensity,hemit,if_neg hc]

theorem emittedDensity_direct_ae (ts : List GuardedAffineTerm) (lo hi : ℚ) :
    ∀ᵐ x : ℝ, guardedAffineDensity .direct (guardedAffineEmit lo hi ts) x =
      (ts.map (fun t => (by classical exact if x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x then formValue t.form x else 0))).sum := by
  classical
  have hall := Run.eventually_all_mem ts
    (fun t x => termEmitDensity t lo hi .direct x =
      if x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x then formValue t.form x else 0)
    (fun t _ => termEmitDensity_direct_ae t lo hi)
  filter_upwards [hall] with x hx
  rw [emittedDensity_eq_sum]
  exact congrArg List.sum (List.map_congr_left hx)

theorem compileAt_emission_ae (E : GExpr) (env : List ℤ) (lo hi : ℚ) (hlo : 0 < lo) :
    (fun x : ℝ => E.contAt env x) =ᵐ[volume.restrict (Ioo (lo : ℝ) (hi : ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit lo hi ((compileAt env lo hi E).map term)) := by
  classical
  have hp := compileAt_partition E env lo hi hlo
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [emittedDensity_direct_ae ((compileAt env lo hi E).map term) lo hi,hp.covers]
    with x he hc hx
  obtain ⟨r,hr,hax⟩ := hc hx
  have hmap :
      (((compileAt env lo hi E).map term).map fun t =>
        if x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard t.guards x then formValue t.form x else 0) =
      ((compileAt env lo hi E).map fun a => if a.Active x then formValue a.value x else 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    change (if x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard (term a).guards x
      then formValue (term a).form x else 0) = _
    rw [term_guard_iff]
    simp only [hx,true_and]
    rfl
  have he' := he.trans (congrArg List.sum hmap)
  have hs := Run.sum_active_eq (compileAt env lo hi E) hp.ordered x
    (fun a => formValue a.value x) r hr hax
  exact ((he'.trans hs).trans (compileAt_sound E env lo hi hlo r hr x hax)).symm

#print axioms compileAt_emission_ae
#print axioms termEmitDensity_direct_ae
#print axioms compileAt_sound

end CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity MeasureTheory Set Filter

theorem GExpr.compileHead_ae (E : GExpr) {X : ℚ} (h : E.WFCore X) {U : ℚ} (hU : 0 < U)
    (hUX : 1 / X ≤ U) :
    E.cont =ᵐ[volume.restrict (Ioo (U : ℝ)⁻¹ (X : ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit (1 / U) X (E.compileHead X U)) := by
  have hcont : E.cont = fun x : ℝ => E.contAt [] x := by
    funext x
    simp only [GExpr.cont]
  rw [hcont]
  by_cases hw : 1/U < X
  · have hr : GExpr.HeadCompile.runs E X U = GExpr.HeadCompile.compileAt [] (1/U) X E := by
      unfold GExpr.HeadCompile.runs
      rw [if_pos ⟨hU,hw⟩]
    have he := GExpr.HeadCompile.compileAt_emission_ae E [] (1/U) X (one_div_pos.mpr hU)
    simpa only [GExpr.cont,GExpr.compileHead,GExpr.HeadCompile.Kernel.runs_eq,hr,Rat.cast_div,Rat.cast_one,one_div,Rat.cast_inv] using he
  · have hXR : (X : ℝ) ≤ ((1/U : ℚ) : ℝ) := Rat.cast_le.mpr (le_of_not_gt hw)
    have hX : (X : ℝ) ≤ (U : ℝ)⁻¹ := by
      simpa only [Rat.cast_div,Rat.cast_one,one_div,Rat.cast_inv] using hXR
    have hempty : Ioo (U : ℝ)⁻¹ (X : ℝ) = ∅ := Set.Ioo_eq_empty_of_le hX
    rw [hempty,Measure.restrict_empty]
    rw [ae_zero]
    exact Filter.eventually_bot

#print axioms GExpr.compileHead_ae
end CatalanCore.Uniform.Content.Generic.UR
