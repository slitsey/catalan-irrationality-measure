module

public import CatalanCore.Uniform.Decay.Machine.EP

@[expose] public section

/-!# DF05 bridge: the continuum measure of an EP lives on its contour (`WeakHypConf.Γ_ae`)

`Arc.measure` is a sum of arc-length measures of segments and rays; each is concentrated on a compact (or
σ-compact) piece of `Arc.pts`. Hence `EP.contMeasure k`-almost every site lies in `EP.supportSet k`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory

/-- The compact pieces of the bounded part of the arc (its segments). -/
def Arc.finCore (a : Arc) (pt : ℕ → ℝ) : Set ℂ :=
  ⋃ s ∈ {s | s ∈ a.segs}, (fun t : ℝ => qc pt s.1 + (t : ℂ) * (qc pt s.2 - qc pt s.1)) '' Set.Icc 0 1

/-- The compact/σ-compact pieces of the arc (a measurable subset of `pts`). -/
def Arc.core (a : Arc) (pt : ℕ → ℝ) : Set ℂ :=
  a.finCore pt ∪
  (⋃ r ∈ {r | r ∈ a.rays}, ⋃ N : ℕ, (fun t : ℝ => qc pt r.1 + (t : ℂ) * qc pt (Endpoint.rational r.2.1, r.2.2)) '' Set.Icc 0 N)

theorem Arc.finCore_measurable (a : Arc) (pt : ℕ → ℝ) : MeasurableSet (a.finCore pt) := by
  unfold Arc.finCore
  refine MeasurableSet.biUnion (List.finite_toSet a.segs).countable fun s _ => ?_
  exact (isCompact_Icc.image (by fun_prop)).isClosed.measurableSet

theorem Arc.finCore_subset (a : Arc) (pt : ℕ → ℝ) : a.finCore pt ⊆ a.finPts pt := by
  intro z hz
  obtain ⟨s, hs, hz⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨t, ht, rfl⟩ := hz
  exact Or.inr ⟨s, hs, t, ht.1, ht.2, rfl⟩

theorem Arc.core_measurable (a : Arc) (pt : ℕ → ℝ) : MeasurableSet (a.core pt) := by
  unfold Arc.core
  refine MeasurableSet.union (a.finCore_measurable pt) ?_
  · refine MeasurableSet.biUnion (List.finite_toSet a.rays).countable fun r _ => ?_
    exact MeasurableSet.iUnion fun N =>
      (isCompact_Icc.image (by fun_prop)).isClosed.measurableSet

theorem Arc.core_subset (a : Arc) (pt : ℕ → ℝ) : a.core pt ⊆ a.pts pt := by
  intro z hz
  rcases hz with hz | hz
  · exact a.finPts_subset_pts pt (a.finCore_subset pt hz)
  · obtain ⟨r, hr, hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨N, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact Or.inr (Or.inr ⟨r, hr, t, ht.1, rfl⟩)

theorem listSum_ae {α : Type*} [MeasurableSpace α] (p : α → Prop) :
    ∀ L : List (Measure α), (∀ m ∈ L, ∀ᵐ z ∂m, p z) → ∀ᵐ z ∂L.sum, p z
  | [], _ => by simp
  | m :: L, h => by
    rw [List.sum_cons, ae_add_measure_iff]
    exact ⟨h m (List.mem_cons_self ..), listSum_ae p L fun m' hm' => h m' (List.mem_cons_of_mem _ hm')⟩

theorem ae_smul' {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop} (c : ENNReal)
    (h : ∀ᵐ z ∂μ, p z) : ∀ᵐ z ∂(c • μ), p z := by
  rw [ae_iff] at h ⊢
  simp [Measure.smul_apply, h]

theorem Arc.finMeasure_ae_core (a : Arc) (pt : ℕ → ℝ) : ∀ᵐ z ∂(a.finMeasure pt), z ∈ a.finCore pt := by
  unfold Arc.finMeasure
  refine listSum_ae _ _ fun m hm => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  unfold segMeasure
  set g : ℝ → ℂ := fun t => qc pt s.1 + (t : ℂ) * (qc pt s.2 - qc pt s.1) with hgdef
  have hg : Measurable g := by rw [hgdef]; fun_prop
  have hK : MeasurableSet (g '' Set.Icc 0 1) :=
    (isCompact_Icc.image (by rw [hgdef]; fun_prop)).isClosed.measurableSet
  have h2 : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), g t ∈ g '' Set.Icc 0 1 :=
    (ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun t ht => ⟨t, ht, rfl⟩)
  have h1 : ∀ᵐ z ∂(Measure.map g (volume.restrict (Set.Icc (0 : ℝ) 1))), z ∈ g '' Set.Icc 0 1 :=
    (ae_map_iff hg.aemeasurable hK).2 h2
  exact ae_smul' _ (h1.mono fun z hz => Set.mem_iUnion₂.mpr ⟨s, hs, hz⟩)

theorem Arc.measure_ae_core (a : Arc) (pt : ℕ → ℝ) : ∀ᵐ z ∂(a.measure pt), z ∈ a.core pt := by
  unfold Arc.measure
  rw [ae_add_measure_iff]
  constructor
  · exact (a.finMeasure_ae_core pt).mono fun z hz => Or.inl hz
  · unfold Arc.rayPart
    refine listSum_ae _ _ fun m hm => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    unfold rayMeasure
    set g : ℝ → ℂ := fun t => qc pt r.1 + (t : ℂ) * qc pt (Endpoint.rational r.2.1, r.2.2) with hgdef
    have hg : Measurable g := by rw [hgdef]; fun_prop
    have hK : MeasurableSet (⋃ N : ℕ, g '' Set.Icc 0 N) :=
      MeasurableSet.iUnion fun N =>
        (isCompact_Icc.image (by rw [hgdef]; fun_prop)).isClosed.measurableSet
    have h2 : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), g t ∈ ⋃ N : ℕ, g '' Set.Icc 0 N :=
      (ae_restrict_iff' measurableSet_Ici).2
        (Filter.Eventually.of_forall fun t ht => by
          obtain ⟨N, hN⟩ := exists_nat_ge t
          exact Set.mem_iUnion.mpr ⟨N, t, ⟨ht, hN⟩, rfl⟩)
    have h1 : ∀ᵐ z ∂(Measure.map g (volume.restrict (Set.Ici (0 : ℝ)))), z ∈ ⋃ N : ℕ, g '' Set.Icc 0 N :=
      (ae_map_iff hg.aemeasurable hK).2 h2
    exact ae_smul' _ (h1.mono fun z hz => Or.inr (Set.mem_iUnion₂.mpr ⟨r, hr, hz⟩))

/-- `Γ_ae`: the continuum measure of species `k` is concentrated on its contour. -/
theorem EP.contMeasure_ae (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) :
    ∀ᵐ s ∂(ep.contMeasure pt k),
      s.2.1 = 0 ∧ s.1 ∈ ⋃ a ∈ (ep.species k).contour.getD [], a.pts pt := by
  unfold EP.contMeasure
  set L : List Arc := (ep.species k).contour.getD [] with hL
  set K : Set ℂ := ⋃ a ∈ {a | a ∈ L}, a.core pt with hK
  have hKm : MeasurableSet K :=
    MeasurableSet.biUnion (List.finite_toSet L).countable fun a _ => a.core_measurable pt
  have hT : MeasurableSet {s : ℂ × ℕ × ℕ | s.2.1 = 0 ∧ s.1 ∈ K} :=
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton (0 : ℕ))).inter (measurable_fst hKm)
  refine listSum_ae _ _ fun m hm => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hf : Measurable (fun z : ℂ => ((z, 0, a.bank) : ℂ × ℕ × ℕ)) := by fun_prop
  have h0 : ∀ᵐ z ∂(a.measure pt), z ∈ K :=
    (a.measure_ae_core pt).mono fun z hz => Set.mem_iUnion₂.mpr ⟨a, ha, hz⟩
  have h1 := (ae_map_iff hf.aemeasurable hT).2 (h0.mono fun z hz => (⟨rfl, hz⟩ :
    ((z, 0, a.bank) : ℂ × ℕ × ℕ).2.1 = 0 ∧ ((z, 0, a.bank) : ℂ × ℕ × ℕ).1 ∈ K))
  refine h1.mono fun s hs => ⟨hs.1, ?_⟩
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp hs.2
  exact Set.mem_iUnion₂.mpr ⟨a, ha, a.core_subset pt hz⟩

/-- The bounded part of the continuum measure of species `k` is concentrated on the bounded part of its contour. -/
theorem EP.finContMeasure_ae (ep : EP) (pt : ℕ → ℝ) (k : Fin ep.nSp) :
    ∀ᵐ s ∂(ep.finContMeasure pt k),
      s.2.1 = 0 ∧ s.1 ∈ ⋃ a ∈ (ep.species k).contour.getD [], a.finPts pt := by
  unfold EP.finContMeasure
  set L : List Arc := (ep.species k).contour.getD [] with hL
  set K : Set ℂ := ⋃ a ∈ {a | a ∈ L}, a.finCore pt with hK
  have hKm : MeasurableSet K :=
    MeasurableSet.biUnion (List.finite_toSet L).countable fun a _ => a.finCore_measurable pt
  have hT : MeasurableSet {s : ℂ × ℕ × ℕ | s.2.1 = 0 ∧ s.1 ∈ K} :=
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton (0 : ℕ))).inter (measurable_fst hKm)
  refine listSum_ae _ _ fun m hm => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  have hf : Measurable (fun z : ℂ => ((z, 0, a.bank) : ℂ × ℕ × ℕ)) := by fun_prop
  have h0 : ∀ᵐ z ∂(a.finMeasure pt), z ∈ K :=
    (a.finMeasure_ae_core pt).mono fun z hz => Set.mem_iUnion₂.mpr ⟨a, ha, hz⟩
  have h1 := (ae_map_iff hf.aemeasurable hT).2 (h0.mono fun z hz => (⟨rfl, hz⟩ :
    ((z, 0, a.bank) : ℂ × ℕ × ℕ).2.1 = 0 ∧ ((z, 0, a.bank) : ℂ × ℕ × ℕ).1 ∈ K))
  refine h1.mono fun s hs => ⟨hs.1, ?_⟩
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp hs.2
  exact Set.mem_iUnion₂.mpr ⟨a, ha, a.finCore_subset pt hz⟩

end CatalanCore.Uniform.Decay.Machine
