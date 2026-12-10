module

public import CatalanCore.Uniform.Content.Machine.Integrate
public import CatalanCore.Uniform.Content.Generic.UR.IntegrationPrimes
import all CatalanCore.Uniform.Content.Generic.UR.ClosedExpr

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Set MeasureTheory Finset

def unitResidues (M : ℕ) : List ℕ := (List.range M).filter (fun u => Nat.Coprime u M)

private theorem unitResidues_mem (M u : ℕ) :
    u ∈ unitResidues M ↔ u < M ∧ Nat.Coprime u M := by
  simp [unitResidues]

private theorem unitResidues_nodup (M : ℕ) : (unitResidues M).Nodup := by
  unfold unitResidues
  exact List.nodup_range.filter _

private theorem unitResidues_toFinset (M : ℕ) :
    (unitResidues M).toFinset = (Finset.range M).filter (fun u => M.Coprime u) := by
  ext u
  simp [unitResidues_mem, Nat.coprime_comm]

private theorem unitResidues_length (M : ℕ) : (unitResidues M).length = M.totient := by
  rw [← List.toFinset_card_of_nodup (unitResidues_nodup M), unitResidues_toFinset,
    Nat.totient_eq_card_coprime]

private theorem unitResidues_sum (M : ℕ) [NeZero M] (f : ℕ → ℝ) :
    ((unitResidues M).map f).sum = ∑ r ∈ unitClasses M, f r.val := by
  rw [← List.sum_toFinset _ (unitResidues_nodup M), unitResidues_toFinset]
  symm
  refine Finset.sum_nbij' (fun r => r.val) (fun u => (u : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_unitClasses] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt r, ?_⟩
    have hUnit : IsUnit ((r.val : ℕ) : ZMod M) := by rwa [ZMod.natCast_zmod_val]
    exact ((ZMod.isUnit_iff_coprime r.val M).mp hUnit).symm
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_range] at hu
    rw [mem_unitClasses]
    exact (ZMod.isUnit_iff_coprime u M).mpr hu.2.symm
  · intro r _
    exact ZMod.natCast_zmod_val r
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_range] at hu
    exact ZMod.val_natCast_of_lt hu.1
  · intro r _
    rfl

private theorem mapM_exists {α β : Type*} (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, f x ≠ none) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    obtain ⟨ys, hys⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hv : f a with
    | none => exact (ha hv).elim
    | some b => exact ⟨b :: ys, by simp [List.mapM_cons, hv, hys]⟩

private theorem eval_add_of_mapM {α : Type*} (f : α → Option ClosedExpr) (v : α → ℝ)
    (xs : List α) (es : List ClosedExpr) (h : xs.mapM f = some es)
    (hval : ∀ x ∈ xs, ∀ e, f x = some e → v x = e.eval ∧ e.WF) :
    let e := es.foldr ClosedExpr.add ⟨0, [], [], [], []⟩
    e.eval = (xs.map v).sum ∧ e.WF := by
  induction xs generalizing es with
  | nil =>
    have he : es = [] := by simpa using h.symm
    subst es
    simp [ClosedExpr.eval, ClosedExpr.evalTerms, ClosedExpr.WF]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨e, he, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es', hs, hout⟩ := Option.bind_eq_some_iff.mp h'
    change some (e :: es') = some es at hout
    obtain rfl := Option.some.inj hout
    obtain ⟨hv, hw⟩ := hval x List.mem_cons_self e he
    obtain ⟨hr, hwr⟩ := ih es' hs
      (fun a ha => hval a (List.mem_cons_of_mem _ ha))
    refine ⟨?_, ClosedExpr.add_wf hw hwr⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, ClosedExpr.eval_add, hv, hr]

private theorem closedSmul_wf (q : ℚ) {e : ClosedExpr} (h : e.WF) : (e.smul q).WF := by
  have preserve {α : Type} (p : α → Prop) (xs : List (α × ℚ)) (hx : ∀ a ∈ xs, p a.1) :
      ∀ a ∈ ClosedExpr.scaleTerms q xs, p a.1 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hx b hb
  exact ⟨preserve _ _ h.1, preserve _ _ h.2.1, preserve _ _ h.2.2.1, preserve _ _ h.2.2.2⟩

section

variable (compileHead : GExpr → ℚ → ℚ → List GuardedAffineTerm)
  (tailEmit : GExpr → ℚ → Option (ℚ × ℚ × List RootTailTerm))

def classIntegrate (M : ℕ) (E : ℕ → GExpr) (X : ℚ) : Option ClosedExpr :=
  let us := unitResidues M
  (us.mapM fun u => GExpr.integrate compileHead tailEmit (E u) X).map fun es =>
    (ClosedExpr.smul ((us.length : ℚ)⁻¹)
      (es.foldr ClosedExpr.add ⟨0, [], [], [], []⟩)).collapseDigammaGrids

theorem classIntegrate_success (M : ℕ) (E : ℕ → GExpr) (X : ℚ)
    (h : ∀ u < M, Nat.Coprime u M → tailEmit (E u) X ≠ none) :
    classIntegrate compileHead tailEmit M E X ≠ none := by
  obtain ⟨es, he⟩ := mapM_exists (fun u => GExpr.integrate compileHead tailEmit (E u) X)
    (unitResidues M) (fun u hu => by
      obtain ⟨hM, hUnit⟩ := (unitResidues_mem M u).mp hu
      cases ht : tailEmit (E u) X with
      | none => exact (h u hM hUnit ht).elim
      | some out =>
        obtain ⟨U, P, T⟩ := out
        simp [GExpr.integrate, ht])
  simp [classIntegrate, he]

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
theorem classIntegrate_eval (M : ℕ) [NeZero M] (E : ℕ → GExpr) {X : ℚ}
    (h : ∀ u < M, Nat.Coprime u M → (E u).WFCore X) {e : ClosedExpr}
    (he : classIntegrate compileHead tailEmit M E X = some e) :
    (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, ∫ x in Ioo 0 (X : ℝ), (E r.val).cont x) = e.eval ∧
      e.WF := by
  let read := fun u => GExpr.integrate compileHead tailEmit (E u) X
  let value := fun u => ∫ x in Ioo 0 (X : ℝ), (E u).cont x
  change ((unitResidues M).mapM read).map (fun es =>
    (ClosedExpr.smul ((unitResidues M).length : ℚ)⁻¹
      (es.foldr ClosedExpr.add ⟨0, [], [], [], []⟩)).collapseDigammaGrids) = some e at he
  cases hs : (unitResidues M).mapM read with
  | none => simp [hs] at he
  | some es =>
    let total := es.foldr ClosedExpr.add ⟨0, [], [], [], []⟩
    have he' : (ClosedExpr.smul ((unitResidues M).length : ℚ)⁻¹ total).collapseDigammaGrids = e := by
      simpa only [hs, Option.map_some, Option.some.injEq] using he
    subst e
    obtain ⟨hv, hw⟩ := eval_add_of_mapM read value (unitResidues M) es hs (fun u hu e he => by
      obtain ⟨hLt, hUnit⟩ := (unitResidues_mem M u).mp hu
      exact GExpr.integrate_eval compileHead tailEmit compileHead_ae tailEmit_tailAE
        tailEmit_integrable (E u) (h u hLt hUnit) he)
    refine ⟨?_, ClosedExpr.collapseDigammaGrids_wf (closedSmul_wf _ hw)⟩
    rw [ClosedExpr.eval_collapseDigammaGrids, ClosedExpr.eval_smul, Rat.cast_inv,
      Rat.cast_natCast, unitResidues_length, hv, unitResidues_sum]

#print axioms classIntegrate_success
#print axioms classIntegrate_eval

end

end CatalanCore.Uniform.Content.Generic.UR
