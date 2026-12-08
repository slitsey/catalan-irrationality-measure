module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

/-!# DF09 (7 Dec): the contour as a parameter

The contour of a species is made of the curve's own paths, straight legs and free arcs. A contour is a list of
arbitrary paths (`ContourPath`): a total function `γ : ℝ → ℂ`, a parameter set `J` and a bank. Its measure is
arc length `‖deriv γ‖ dt` on `J`, carried to the site `(γ t, 0, bank)`; its support is the set of those sites.

The definitions need no regularity: a path whose parameter map or whose point set is not measurable gets the
zero measure (`ContourPath.Tame`), so a.e. membership in the support holds for every path
(`ContourPath.measure_ae_support`). -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory

/-- One path of a contour: the parameter map `γ`, the parameter set `J`, the bank (index in the species' banks). -/
structure ContourPath where
  γ : ℝ → ℂ
  J : Set ℝ
  bank : ℕ := 0

/-- The site of a path at parameter `t`: `(γ t, 0, bank)`. -/
def ContourPath.site (p : ContourPath) (t : ℝ) : ℂ × ℕ × ℕ := (p.γ t, 0, p.bank)

/-- The point set of the path on `Site = ℂ × ℕ × ℕ`. -/
def ContourPath.support (p : ContourPath) : Set (ℂ × ℕ × ℕ) := p.site '' p.J

/-- A path the measure sees: a condition on the path over `J` only (the parameter set and the parameter map are
measurable on it, and the point set is measurable). What `γ` does off `J` is irrelevant. -/
def ContourPath.Tame (p : ContourPath) : Prop :=
  MeasurableSet p.J ∧ AEMeasurable p.γ (volume.restrict p.J) ∧ MeasurableSet p.support

open Classical in
/-- Arc length of the path (`‖deriv γ‖ dt` on `J`) at the sites `(γ t, 0, bank)`; zero for a path that is not `Tame`. -/
noncomputable def ContourPath.measure (p : ContourPath) : Measure (ℂ × ℕ × ℕ) :=
  if p.Tame then
    Measure.map p.site ((volume.restrict p.J).withDensity fun t => ENNReal.ofReal ‖deriv p.γ t‖)
  else 0

theorem ContourPath.aemeasurable_site {p : ContourPath} (h : AEMeasurable p.γ (volume.restrict p.J))
    {μ : Measure ℝ} (hμ : μ ≪ volume.restrict p.J) : AEMeasurable p.site μ :=
  (h.mono_ac hμ).prodMk aemeasurable_const

/-- Almost every point of the measure of a path lies in its support. -/
theorem ContourPath.measure_ae_support (p : ContourPath) : ∀ᵐ x ∂p.measure, x ∈ p.support := by
  unfold ContourPath.measure
  split_ifs with h
  · obtain ⟨hJ, hγ, hS⟩ := h
    have hf := ContourPath.aemeasurable_site hγ
      (withDensity_absolutelyContinuous (volume.restrict p.J) fun t => ENNReal.ofReal ‖deriv p.γ t‖)
    rw [ae_iff]
    change Measure.map _ _ p.supportᶜ = 0
    rw [Measure.map_apply_of_aemeasurable hf hS.compl, withDensity_apply' _ _]
    have hz : (volume.restrict p.J) (p.site ⁻¹' p.supportᶜ) = 0 := by
      refine measure_mono_null (t := p.Jᶜ) ?_ ?_
      · intro t ht h2
        exact ht ⟨t, h2, rfl⟩
      · rw [Measure.restrict_apply' hJ]; simp
    rw [Measure.restrict_eq_zero.mpr hz]
    simp
  · simp

/-- A path with `J` an open interval and `γ` continuous on `J` is tame (its support is σ-compact, hence
measurable); nothing is asked of `γ` off `J`. -/
theorem ContourPath.tame_of_Ioo {p : ContourPath} {a b : ℝ} (hJ : p.J = Set.Ioo a b)
    (hc : ContinuousOn p.γ p.J) : p.Tame := by
  have hm : MeasurableSet p.J := hJ ▸ measurableSet_Ioo
  refine ⟨hm, ContinuousOn.aemeasurable hc hm, ?_⟩
  have hs : ContinuousOn p.site p.J := hc.prodMk continuousOn_const
  have hσ : IsSigmaCompact p.J := by
    rw [hJ, isSigmaCompact_iff_sigmaCompactSpace]
    haveI := (isOpen_Ioo (a := a) (b := b)).locallyCompactSpace
    infer_instance
  obtain ⟨K, hK, hU⟩ := hσ.image_of_continuousOn hs
  show MeasurableSet (p.site '' p.J)
  rw [← hU]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

/-- A contour: a list of arbitrary paths. -/
abbrev Contour := List ContourPath

/-- The measure of a contour: the sum of the measures of its paths. -/
noncomputable def Contour.measure (Γ : Contour) : Measure (ℂ × ℕ × ℕ) := (Γ.map ContourPath.measure).sum

/-- The support of a contour: the union of the supports of its paths. -/
def Contour.support (Γ : Contour) : Set (ℂ × ℕ × ℕ) := {x | ∃ p ∈ Γ, x ∈ p.support}

/-- Almost every point of the measure of a contour lies in its support. -/
theorem Contour.measure_ae_support (Γ : Contour) : ∀ᵐ x ∂Γ.measure, x ∈ Γ.support := by
  induction Γ with
  | nil => simp [Contour.measure]
  | cons p l ih =>
    have e : Contour.measure (p :: l) = p.measure + Contour.measure l := by simp [Contour.measure]
    rw [e, ae_add_measure_iff]
    refine ⟨p.measure_ae_support.mono fun x hx => ⟨p, List.mem_cons_self, hx⟩,
      ih.mono fun x ⟨q, hq, hx⟩ => ⟨q, List.mem_cons_of_mem _ hq, hx⟩⟩

end CatalanCore.Uniform.Decay.Machine
