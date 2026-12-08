module

public import CatalanCore.Uniform.Decay.Machine.Curve
public import CatalanCore.Uniform.Decay.Machine.Period.LiftAux
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!# DF05 restated: the lift (PERIOD-SPEC §3.3), theory only, no computation

The m-sheeted covering over the regular base, legs, the continued sheet `SheetLift` (the root `y`, `F'`,
`F` along the leg parameter), admissibility on the INTERIOR of a leg, existence and uniqueness of lifts.
`Leg` and its topology lemmas are kept from the old `Period.lean`; `SheetLift` loses its `arity` index
(its coordinates become the single complex root `y`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open MeasureTheory Filter Topology

/-! ## The regular base and the covering (D031, D032, T4, T4b) -/

/-- The regular base: `lead ≠ 0` and the roots in `y` are simple (`Polynomial.Separable`). -/
noncomputable def CurvePoly.base {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) : Set ℂ :=
  {z | cpolyAt P.lead x z ≠ 0 ∧ (P.polyAt x z).Separable}

noncomputable def CurvePoly.sheets {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ P.base x ∧ P.eval x p.1 p.2 = 0}

theorem CurvePoly.mem_base_iff {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) :
    z ∈ P.base x ↔ cpolyAt P.lead x z ≠ 0 ∧ (P.polyAt x z).Separable := Iff.rfl

/-- T4: the projection `sheets → base` is an `m`-sheeted covering map. -/
theorem CurvePoly.isCoveringMap_sheets {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) :
    IsCoveringMap (fun p : P.sheets x => (⟨p.1.1, p.2.1⟩ : P.base x)) := by
  set f : P.sheets x → P.base x := fun p => ⟨p.1.1, p.2.1⟩ with hf
  have hcont : Continuous f :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk (fun p => p.2.1)
  -- the projection is an open map (implicit function theorem at every sheet point)
  have hopen : IsOpenMap f := by
    intro W hW
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨e, heW, rfl⟩
    obtain ⟨ψ, hψ, hev⟩ := P.exists_branch x e.1.1 e.1.2 e.2.2
      (P.pder_ne_zero_of_sheet x ((P.mem_base_iff x _).mp e.2.1).2 e.2.2)
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
    have heO : e.1 ∈ O := by
      have : e ∈ Subtype.val ⁻¹' O := by rw [hOW]; exact heW
      exact this
    have htend : Tendsto (fun z'' => (z'', ψ z'')) (𝓝 e.1.1) (𝓝 e.1) :=
      tendsto_id.prodMk_nhds hψ
    rw [mem_nhds_subtype]
    refine ⟨{z'' | (z'', ψ z'') ∈ O ∧ P.eval x z'' (ψ z'') = 0}, ?_, ?_⟩
    · filter_upwards [htend.eventually (hO.mem_nhds heO), htend.eventually hev] with z'' h1 h2
      exact ⟨h1, h2.mpr rfl⟩
    · intro b'' hb''
      have hq : (b''.1, ψ b''.1) ∈ P.sheets x := ⟨b''.2, hb''.2⟩
      refine ⟨⟨(b''.1, ψ b''.1), hq⟩, ?_, Subtype.ext rfl⟩
      have : (⟨(b''.1, ψ b''.1), hq⟩ : P.sheets x) ∈ Subtype.val ⁻¹' O := hb''.1
      rw [hOW] at this
      exact this
  -- local homeomorphism: injective on a nbhd (T7) and open
  have hloc : IsLocalHomeomorph f := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro e
    obtain ⟨Un, hUn, hinj⟩ := P.locallyInjective_aux x e.1.1 e.1.2
      (P.pder_ne_zero_of_sheet x ((P.mem_base_iff x _).mp e.2.1).2 e.2.2)
    have hUo : IsOpen {p : P.sheets x | p.1 ∈ interior Un} :=
      isOpen_interior.preimage continuous_subtype_val
    refine ⟨{p : P.sheets x | p.1 ∈ interior Un}, hUo.mem_nhds (mem_interior_iff_mem_nhds.mpr hUn), ?_⟩
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hcont.comp continuous_subtype_val) ?_ ?_
    · intro a b hab
      have h1 : a.1.1.1 = b.1.1.1 := congrArg Subtype.val hab
      have hb' : (a.1.1.1, b.1.1.2) ∈ Un := by rw [h1]; exact interior_subset b.2
      have hbe : P.eval x a.1.1.1 b.1.1.2 = 0 := by rw [h1]; exact b.1.2.2
      have h2 : a.1.1.2 = b.1.1.2 := hinj _ _ _ (interior_subset a.2) hb' a.1.2.2 hbe
      exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    · intro W hW
      have h1 : IsOpen (Subtype.val '' W) := hUo.isOpenMap_subtype_val W hW
      have h2 := hopen _ h1
      have : (({p : P.sheets x | p.1 ∈ interior Un}.domRestrict f) '' W) = f '' (Subtype.val '' W) := by
        rw [Set.image_image]; rfl
      rw [this]; exact h2
  -- closed: proper (compact preimages, Cauchy-type root bound)
  have hclosed : IsClosedMap f := by
    have hprop : IsProperMap f := by
      rw [isProperMap_iff_isCompact_preimage]
      refine ⟨hcont, fun K hK => ?_⟩
      have hKc : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
      have hKbase : ∀ z ∈ Subtype.val '' K, z ∈ P.base x := by
        rintro _ ⟨b, _, rfl⟩; exact b.2
      have hcs : ContinuousOn (fun z : ℂ => (∑ k ∈ Finset.range P.deg, ‖P.cval x z k‖) /
          ‖cpolyAt P.lead x z‖) (Subtype.val '' K) := by
        refine ContinuousOn.div (continuous_finsetSum _ fun k _ => (P.continuous_cval x k).norm).continuousOn
          (continuous_norm.comp (continuous_cpolyAt_z _ x)).continuousOn ?_
        intro z hz
        exact norm_ne_zero_iff.mpr ((P.mem_base_iff x z).mp (hKbase z hz)).1
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcs
      have hCset : IsCompact {q : ℂ × ℂ | q.1 ∈ Subtype.val '' K ∧ P.eval x q.1 q.2 = 0} := by
        refine (hKc.prod (isCompact_closedBall (0 : ℂ) (1 + C))).of_isClosed_subset ?_ ?_
        · exact (hKc.isClosed.preimage continuous_fst).inter
            (isClosed_eq (P.continuous_eval x) continuous_const)
        · rintro q ⟨hq1, hq2⟩
          refine ⟨hq1, ?_⟩
          rw [mem_closedBall_zero_iff]
          have hb := P.root_bound x ((P.mem_base_iff x _).mp (hKbase _ hq1)).1 hq2
          have hc := hC q.1 hq1
          have : (0 : ℝ) ≤ (∑ k ∈ Finset.range P.deg, ‖P.cval x q.1 k‖) / ‖cpolyAt P.lead x q.1‖ :=
            div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
          rw [Real.norm_of_nonneg this] at hc
          linarith
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      convert hCset using 1
      ext q
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨⟨f e, he, rfl⟩, e.2.2⟩
      · rintro ⟨⟨b, hb, hbq⟩, hq2⟩
        have hq : q ∈ P.sheets x := ⟨hbq ▸ b.2, hq2⟩
        refine ⟨⟨q, hq⟩, ?_, rfl⟩
        have : f ⟨q, hq⟩ = b := Subtype.ext hbq.symm
        show f ⟨q, hq⟩ ∈ K
        rw [this]; exact hb
    exact hprop.isClosedMap
  have hfin : ∀ b : P.base x, (f ⁻¹' {b}).Finite := by
    intro b
    have hl := ((P.mem_base_iff x _).mp b.2).1
    have hne := P.polyAt_ne_zero x b.1 hl
    refine Set.Finite.of_injOn (f := fun e : P.sheets x => e.1.2)
      (t := ((P.polyAt x b.1).roots.toFinset : Set ℂ)) ?_ ?_ (Finset.finite_toSet _)
    · intro e he
      have h1 : e.1.1 = b.1 := congrArg Subtype.val he
      have h2 := e.2.2
      rw [h1] at h2
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, P.eval_polyAt]
      exact h2
    · intro e1 he1 e2 he2 h
      have h1 : e1.1.1 = b.1 := congrArg Subtype.val he1
      have h2 : e2.1.1 = b.1 := congrArg Subtype.val he2
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun b _ => hfin b) ?_
  rw [Set.preimage_univ]
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp hloc

/-- T4b: the fibre over a base point has `deg` points. -/
theorem CurvePoly.fibre_card {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) {z : ℂ} (hz : z ∈ P.base x) :
    (P.polyAt x z).roots.toFinset.card = P.deg := by
  obtain ⟨hl, hs⟩ := (P.mem_base_iff x z).mp hz
  have hdeg := P.natDegree_polyAt x z hl
  have hroots : Multiset.card (P.polyAt x z).roots = (P.polyAt x z).natDegree := by
    first
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits_codomain _)
    | exact (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
    | exact (IsAlgClosed.card_roots_eq_natDegree)
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs), hroots, hdeg]

/-! ## Legs (kept from the old `Period.lean`) -/

inductive LegShape | chord | ray | bank

/-- A leg in the base plane. `chord`, `bank`: from `start` to `finish`, `t ∈ [0,1]`; `ray`: from `start` in
the direction `finish`, `t ∈ [0,∞)`. -/
structure Leg where
  shape : LegShape
  start : ℂ
  finish : ℂ

def Leg.point (l : Leg) (t : ℝ) : ℂ :=
  match l.shape with
  | .ray => l.start + t * l.finish
  | _ => l.start + t * (l.finish - l.start)

def Leg.velocity (l : Leg) : ℂ :=
  match l.shape with
  | .ray => l.finish
  | _ => l.finish - l.start

def Leg.domain (l : Leg) : Set ℝ :=
  match l.shape with
  | .ray => Set.Ici 0
  | _ => Set.Icc 0 1

/-- The domain without its end points: the phase and its derivative are required here only, so a leg may
end at a pole (P3). -/
def Leg.interior (l : Leg) : Set ℝ :=
  match l.shape with
  | .ray => Set.Ioi 0
  | _ => Set.Ioo 0 1

theorem Leg.interior_subset_domain (l : Leg) : l.interior ⊆ l.domain := by
  rcases hs : l.shape with _ | _ | _ <;>
    simp [Leg.interior, Leg.domain, hs, Set.Ioo_subset_Icc_self]

theorem Leg.isOpen_interior (l : Leg) : IsOpen l.interior := by
  rcases hs : l.shape with _ | _ | _ <;> simp [Leg.interior, hs, isOpen_Ioi, isOpen_Ioo]

theorem Leg.isPreconnected_interior (l : Leg) : IsPreconnected l.interior := by
  rcases hs : l.shape with _ | _ | _ <;> simp [Leg.interior, hs, isPreconnected_Ioi, isPreconnected_Ioo]

theorem Leg.isPreconnected_domain (l : Leg) : IsPreconnected l.domain := by
  rcases hs : l.shape with _ | _ | _ <;> simp [Leg.domain, hs, isPreconnected_Ici, isPreconnected_Icc]

theorem Leg.Ioo_subset_interior (l : Leg) : Set.Ioo (0:ℝ) 1 ⊆ l.interior := by
  rcases hs : l.shape with _ | _ | _ <;>
    simp [Leg.interior, hs, Set.Ioo_subset_Ioi_self]

theorem Leg.zero_mem_domain (l : Leg) : (0:ℝ) ∈ l.domain := by
  rcases hs : l.shape with _ | _ | _ <;> simp [Leg.domain, hs]

theorem Leg.one_mem_domain (l : Leg) : (1:ℝ) ∈ l.domain := by
  rcases hs : l.shape with _ | _ | _ <;> simp [Leg.domain, hs]

theorem Leg.continuous_point (l : Leg) : Continuous l.point := by
  unfold Leg.point
  split <;> fun_prop

theorem Leg.limit_eq_of_interior_eq (l : Leg) {f g : ℝ → ℂ} (hv : ∀ t ∈ l.interior, f t = g t)
    {a₁ a₂ : ℂ} (h1 : Tendsto f (nhdsWithin 1 (Set.Iio 1)) (nhds a₁))
    (h2 : Tendsto g (nhdsWithin 1 (Set.Iio 1)) (nhds a₂)) : a₁ = a₂ := by
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact hv t (l.Ioo_subset_interior ht)

/-- Functions with the same derivative on the interior of a leg and the same value at an interior point
agree on the interior. -/
theorem Leg.eq_of_hasDerivAt_pt {l : Leg} {f g d : ℝ → ℂ}
    (hf : ∀ t ∈ l.interior, HasDerivAt f (d t) t) (hg : ∀ t ∈ l.interior, HasDerivAt g (d t) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ l.interior) (h0 : f t₀ = g t₀) :
    ∀ t ∈ l.interior, f t = g t := by
  have hh : ∀ t ∈ l.interior, HasDerivAt (fun u => f u - g u) 0 t := fun t ht => by
    have h := (hf t ht).sub (hg t ht)
    rw [sub_self] at h
    exact h
  have hdiff : DifferentiableOn ℝ (fun u => f u - g u) l.interior := fun t ht =>
    (hh t ht).differentiableAt.differentiableWithinAt
  intro t ht
  have := l.isOpen_interior.is_const_of_deriv_eq_zero l.isPreconnected_interior hdiff
    (fun s hs => (hh s hs).deriv) ht ht₀
  have h2 : f t - g t = 0 := by rw [this, h0, sub_self]
  exact sub_eq_zero.mp h2

/-! ## The continued sheet and admissibility (D033, D034) -/

/-- The continued sheet along a leg: the root `y`, `F'` (`value`) and `F` (`phase`). -/
structure SheetLift where
  y : ℝ → ℂ
  value : ℝ → ℂ
  phase : ℝ → ℂ

instance : Inhabited SheetLift := ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0⟩⟩

/-- Admissible on the INTERIOR only. Simple root there; no local-injectivity at the ends. -/
def CurveForm.LiftAdmissible {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg) (s : SheetLift) : Prop :=
  ContinuousOn s.y l.interior ∧
  (∀ t ∈ l.interior, f.poly.eval x (l.point t) (s.y t) = 0 ∧
      (f.poly.pder .y).eval x (l.point t) (s.y t) ≠ 0 ∧ cpolyAt f.poly.lead x (l.point t) ≠ 0 ∧
      f.secondDerivative.den.eval x (l.point t) (s.y t) ≠ 0) ∧
  (∀ t ∈ l.interior,
    HasDerivAt s.value (f.secondDerivative.value x (l.point t) (s.y t) * l.velocity) t) ∧
  (∀ t ∈ l.interior, HasDerivAt s.phase (s.value t * l.velocity) t)

/-- T7: a simple root gives local injectivity of the projection, on a neighbourhood of `(z, y)` in
`ℂ × ℂ`, uniform in `z'`. -/
theorem CurvePoly.locallyInjective_of_dy {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ)
    (h : P.eval x z y = 0) (hy : (P.pder .y).eval x z y ≠ 0) :
    ∃ U ∈ nhds (z, y), ∀ z' y₁ y₂, (z', y₁) ∈ U → (z', y₂) ∈ U → P.eval x z' y₁ = 0 →
      P.eval x z' y₂ = 0 → y₁ = y₂ :=
  P.locallyInjective_aux x z y hy

/-- T5: existence and uniqueness (on the interior) of the lift of a leg in the base. -/
theorem CurveForm.leg_lift_exists_unique {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg)
    (hl : ∀ t ∈ l.interior, l.point t ∈ f.poly.base x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ l.interior) {y₀ : ℂ} (hy₀ : (l.point t₀, y₀) ∈ f.poly.sheets x) :
    ∃ y : ℝ → ℂ, (ContinuousOn y l.interior ∧ y t₀ = y₀ ∧
        ∀ t ∈ l.interior, (l.point t, y t) ∈ f.poly.sheets x) ∧
      ∀ y' : ℝ → ℂ, (ContinuousOn y' l.interior ∧ y' t₀ = y₀ ∧
        ∀ t ∈ l.interior, (l.point t, y' t) ∈ f.poly.sheets x) →
        ∀ t ∈ l.interior, y' t = y t := by
  classical
  have hcov := f.poly.isCoveringMap_sheets x
  have hconv : Convex ℝ l.interior := by
    rcases hs : l.shape with _ | _ | _ <;> simp [Leg.interior, hs, convex_Ioi, convex_Ioo]
  haveI : ContractibleSpace l.interior := hconv.contractibleSpace ⟨t₀, ht₀⟩
  haveI : LocallyPathConnectedSpace l.interior := l.isOpen_interior.locallyPathConnectedSpace
  let g : C(l.interior, f.poly.base x) :=
    ⟨fun t => ⟨l.point t, hl t t.2⟩, (l.continuous_point.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨G, ⟨hG0, hGg⟩, -⟩ := hcov.existsUnique_continuousMap_lifts g ⟨t₀, ht₀⟩
    ⟨(l.point t₀, y₀), hy₀⟩ rfl
  have hGp : ∀ a : l.interior, (G a).1.1 = l.point a := fun a => by
    have := congrArg Subtype.val (congrFun hGg a)
    exact this
  refine ⟨fun t => if ht : t ∈ l.interior then (G ⟨t, ht⟩).1.2 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_snd.comp (continuous_subtype_val.comp G.continuous)).congr (fun a => ?_)
    show (G a).1.2 = if ht : (a : ℝ) ∈ l.interior then (G ⟨a, ht⟩).1.2 else 0
    rw [dif_pos a.2]
  · show (if ht : t₀ ∈ l.interior then (G ⟨t₀, ht⟩).1.2 else 0) = y₀
    rw [dif_pos ht₀, hG0]
  · intro t ht
    show (l.point t, if ht : t ∈ l.interior then (G ⟨t, ht⟩).1.2 else 0) ∈ f.poly.sheets x
    rw [dif_pos ht]
    have e : (G ⟨t, ht⟩).1 = (l.point t, (G ⟨t, ht⟩).1.2) := Prod.ext (hGp ⟨t, ht⟩) rfl
    rw [← e]
    exact (G ⟨t, ht⟩).2
  · rintro y' ⟨hc, h0, hs⟩ t ht
    let G' : l.interior → f.poly.sheets x := fun a => ⟨(l.point a, y' a), hs a a.2⟩
    have hG'c : Continuous G' := by
      refine Continuous.subtype_mk ((l.continuous_point.comp continuous_subtype_val).prodMk ?_) _
      exact continuousOn_iff_continuous_domRestrict.mp hc
    have hcomp : (fun p : f.poly.sheets x => (⟨p.1.1, p.2.1⟩ : f.poly.base x)) ∘ G' =
        (fun p : f.poly.sheets x => (⟨p.1.1, p.2.1⟩ : f.poly.base x)) ∘ G := by
      funext a
      exact Subtype.ext (hGp a).symm
    have hat : G' ⟨t₀, ht₀⟩ = G ⟨t₀, ht₀⟩ := by
      refine Subtype.ext (Prod.ext (hGp ⟨t₀, ht₀⟩).symm ?_)
      show y' t₀ = (G ⟨t₀, ht₀⟩).1.2
      rw [hG0]; exact h0
    have := congrFun (hcov.eq_of_comp_eq hG'c G.continuous hcomp ⟨t₀, ht₀⟩ hat) ⟨t, ht⟩
    show y' t = if ht : t ∈ l.interior then (G ⟨t, ht⟩).1.2 else 0
    rw [dif_pos ht]
    exact congrArg (fun e : f.poly.sheets x => e.1.2) this

/-- T6: uniqueness of lifts, on the interior. -/
theorem CurveForm.lift_unique {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (l : Leg)
    (s₁ s₂ : SheetLift) (h₁ : f.LiftAdmissible x l s₁) (h₂ : f.LiftAdmissible x l s₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ l.interior)
    (hy : s₁.y t₀ = s₂.y t₀) (hv : s₁.value t₀ = s₂.value t₀) (hp : s₁.phase t₀ = s₂.phase t₀) :
    ∀ t ∈ l.interior, s₁.y t = s₂.y t ∧ s₁.value t = s₂.value t ∧ s₁.phase t = s₂.phase t := by
  obtain ⟨c₁, k₁, d₁, p₁⟩ := h₁
  obtain ⟨c₂, k₂, d₂, p₂⟩ := h₂
  have : PreconnectedSpace l.interior :=
    isPreconnected_iff_preconnectedSpace.mp l.isPreconnected_interior
  let g₁ : l.interior → ℂ := fun t => s₁.y t
  let g₂ : l.interior → ℂ := fun t => s₂.y t
  have hg₁ : Continuous g₁ := continuousOn_iff_continuous_domRestrict.mp c₁
  have hg₂ : Continuous g₂ := continuousOn_iff_continuous_domRestrict.mp c₂
  let S : Set l.interior := {t | g₁ t = g₂ t}
  have hclosed : IsClosed S := isClosed_eq hg₁ hg₂
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U, hU, hinj⟩ := f.poly.locallyInjective_of_dy x (l.point t) (s₁.y t) (k₁ t t.2).1
      (k₁ t t.2).2.1
    have hc : Continuous fun u : l.interior => ((l.point (u : ℝ), g₁ u) : ℂ × ℂ) :=
      (l.continuous_point.comp continuous_subtypeVal).prodMk hg₁
    have hc2 : Continuous fun u : l.interior => ((l.point (u : ℝ), g₂ u) : ℂ × ℂ) :=
      (l.continuous_point.comp continuous_subtypeVal).prodMk hg₂
    have e1 : ∀ᶠ u : l.interior in nhds t, ((l.point (u : ℝ), g₁ u) : ℂ × ℂ) ∈ U := hc.continuousAt.eventually_mem hU
    have e2 : ∀ᶠ u : l.interior in nhds t, ((l.point (u : ℝ), g₂ u) : ℂ × ℂ) ∈ U :=
      hc2.continuousAt.eventually_mem (by
        have h2 : s₂.y t = s₁.y t := ht.symm
        show U ∈ nhds (l.point (t : ℝ), s₂.y t)
        rw [h2]; exact hU)
    filter_upwards [e1, e2] with u hu1 hu2
    exact hinj _ _ _ hu1 hu2 (k₁ u u.2).1 (k₂ u u.2).1
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨t₀, ht₀⟩, hy⟩
  have hY : ∀ t ∈ l.interior, s₁.y t = s₂.y t := fun t ht => by
    have : (⟨t, ht⟩ : l.interior) ∈ S := by rw [huniv]; trivial
    exact this
  have hval : ∀ t ∈ l.interior, s₁.value t = s₂.value t := by
    refine Leg.eq_of_hasDerivAt_pt (d := fun t => f.secondDerivative.value x (l.point t) (s₁.y t) *
      l.velocity) d₁ (fun t ht => ?_) ht₀ hv
    have := d₂ t ht
    rwa [← hY t ht] at this
  have hph : ∀ t ∈ l.interior, s₁.phase t = s₂.phase t := by
    refine Leg.eq_of_hasDerivAt_pt (d := fun t => s₁.value t * l.velocity) p₁ (fun t ht => ?_) ht₀ hp
    have := p₂ t ht
    rwa [← hval t ht] at this
  exact fun t ht => ⟨hY t ht, hval t ht, hph t ht⟩

#print axioms CatalanCore.Uniform.Decay.Machine.CurveForm.lift_unique

end CatalanCore.Uniform.Decay.Machine
