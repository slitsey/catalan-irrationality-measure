/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section
/-!
Carried from TauCeti/MeasureTheory/Integral/Pi.lean (the three lower-integral
product lemmas) and TauCeti/MeasureTheory/Measure/PiWithDensity.lean (the two
coordinatewise density lemmas).  no TauCeti
module is imported or compiled. Proofs retained; namespace changed only.
-/
open Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace CatalanCore.Carried.Pi
private theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {α : Fin n → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      -- Peel off the zeroth coordinate: `Measure.pi μ` becomes a binary product measure.
      have hprodm : Measurable fun z : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
          ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j) :=
        Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
      calc ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ
          = ∫⁻ x : ∀ i, α i, f 0 ((MeasurableEquiv.piFinSuccAbove α 0 x).1)
              * ∏ j, f ((0 : Fin (n + 1)).succAbove j)
                  ((MeasurableEquiv.piFinSuccAbove α 0 x).2 j) ∂Measure.pi μ :=
            lintegral_congr fun x => Fin.prod_univ_succAbove (fun i => f i (x i)) 0
        _ = ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
              ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
            ((measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv
              (fun z : α 0 × ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
                f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j))
              (MeasurableEquiv.piFinSuccAbove α 0)).symm
        _ = (∫⁻ y, f 0 y ∂μ 0)
              * ∫⁻ z, ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j)
                  ∂Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j) :=
            lintegral_prod_mul (hf 0).aemeasurable hprodm.aemeasurable
        _ = (∫⁻ y, f 0 y ∂μ 0) * ∏ j, ∫⁻ y, f ((0 : Fin (n + 1)).succAbove j) y
              ∂μ ((0 : Fin (n + 1)).succAbove j) := by rw [ih fun j => hf _]
        _ = ∏ i, ∫⁻ y, f i y ∂μ i :=
            (Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂μ i) 0).symm

/-- **The product formula for lower integrals over a finite product measure.** The lower integral
of `∏ i, f i (x i)` against `MeasureTheory.Measure.pi μ` is `∏ i, ∫⁻ y, f i y ∂μ i`.

This is the `ℝ≥0∞` analogue of `MeasureTheory.integral_fintype_prod_eq_prod`; unlike the Bochner
statement it needs no integrability of the factors. See
`TauCeti.lintegral_fintype_prod_eq_prod₀` for the almost everywhere measurable version, which is
obtained from this one by passing to measurable representatives. -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  -- Transfer the index type to `Fin (card ι)` and apply the `Fin`-indexed statement.
  let e := (Fintype.equivFin ι).symm
  calc ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ
      = ∫⁻ y : ∀ j, α (e j), ∏ i, f i (MeasurableEquiv.piCongrLeft α e y i)
          ∂Measure.pi fun j => μ (e j) :=
        (measurePreserving_piCongrLeft μ e).lintegral_map_equiv _
          (MeasurableEquiv.piCongrLeft α e)
    _ = ∫⁻ y : ∀ j, α (e j), ∏ j, f (e j) (y j) ∂Measure.pi fun j => μ (e j) := by
        refine lintegral_congr fun y => ?_
        rw [← e.prod_comp fun i => f i (MeasurableEquiv.piCongrLeft α e y i)]
        exact Finset.prod_congr rfl fun j _ => by
          simp [MeasurableEquiv.piCongrLeft_apply_apply]
    _ = ∏ j, ∫⁻ z, f (e j) z ∂μ (e j) := lintegral_fin_nat_prod_eq_prod fun j => hf _
    _ = ∏ i, ∫⁻ y, f i y ∂μ i := e.prod_comp fun i => ∫⁻ y, f i y ∂μ i

/-- **The product formula for lower integrals over a finite product measure**, for almost
everywhere measurable factors; see `TauCeti.lintegral_fintype_prod_eq_prod` for the measurable
version. -/
theorem lintegral_fintype_prod_eq_prod₀ {ι : Type*} [Fintype ι] {α : ι → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  -- Each factor may be replaced by a measurable representative: a `μ i`-null exceptional set
  -- pulls back to a `Measure.pi μ`-null one along the `i`-th coordinate.
  have hae : ∀ᵐ x : ∀ i, α i ∂Measure.pi μ, ∀ i, f i (x i) = (hf i).mk (f i) (x i) :=
    Filter.eventually_all.2 fun i => tendsto_eval_ae_ae.eventually (hf i).ae_eq_mk
  rw [lintegral_congr_ae (hae.mono fun x hx => Finset.prod_congr rfl fun i _ => hx i),
    lintegral_fintype_prod_eq_prod μ fun i => (hf i).measurable_mk]
  exact Finset.prod_congr rfl fun i _ => (lintegral_congr_ae (hf i).ae_eq_mk).symm

variable {ι : Type*} [Fintype ι] {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)}

/-- **Coordinatewise densities multiply.** For a finite family of σ-finite measures `μ i` and
almost everywhere measurable densities `f i`, the product of the weighted measures
`(μ i).withDensity (f i)` is the product measure weighted by the product density
`x ↦ ∏ i, f i (x i)`.

The σ-finiteness assumption on the weighted factors is what `MeasureTheory.Measure.pi_eq` needs to
recognize the left-hand side as *the* product measure; it is automatic when the weighted factors
are finite (as for probability densities). -/
theorem pi_withDensity₀ (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (μ i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i))
      = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  -- On a measurable box the product density truncates coordinatewise.
  have hbox : ∀ x : ∀ i, α i, (Set.pi Set.univ s).indicator (fun x => ∏ i, f i (x i)) x
      = ∏ i, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (Set.mem_univ_pi.1 hx i) (f i)).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ := not_forall.1 fun h => hx (Set.mem_univ_pi.2 h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr hbox,
    lintegral_fintype_prod_eq_prod₀ μ fun i => (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

/-- **Coordinatewise densities multiply**, for measurable densities; see
`TauCeti.pi_withDensity₀` for the almost everywhere measurable version. -/
theorem pi_withDensity (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i))
      = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) :=
  pi_withDensity₀ μ fun i => (hf i).aemeasurable


end CatalanCore.Carried.Pi

