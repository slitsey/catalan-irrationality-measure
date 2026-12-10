module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIdentity
public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Continuation
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open LownerField

/-- A nonconstant real-analytic coordinate has finite fibers on a compact interval.
Only the fiber through the first point can be an identically vertical arc. -/
theorem analyticLeg_real_fiber_finite (L : AnalyticLeg) {x : ℝ} (hx : x ≠ (L.γ 0).re) :
    {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (L.γ (t : ℂ)).re = x}.Finite := by
  let f : ℝ → ℝ := fun t => (L.γ (t : ℂ)).re - x
  have hf : AnalyticOnNhd ℝ f (Icc (0 : ℝ) 1) := by
    intro t ht
    have hγ := (L.analyticOnNhd (t : ℂ) (L.Icc_subset t ht)).restrictScalars (𝕜 := ℝ)
    have ho := hγ.comp (Complex.ofRealCLM.analyticAt t)
    exact ((Complex.reCLM.analyticAt _).comp ho).sub analyticAt_const
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with he | he
  · have hh := he (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    have hh' : (L.γ 0).re = x := by simpa only [f, ofReal_zero, Pi.zero_apply, sub_eq_zero] using hh
    exact False.elim (hx hh'.symm)
  · have hh := isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin he
    convert hh using 1
    ext t
    simp [f, sub_eq_zero]

theorem analyticLeg_vertical_countable (L : AnalyticLeg) {x : ℝ} (hx : x ≠ (L.γ 0).re) :
    {y : ℝ | vertical x y ∈ L.range}.Countable := by
  have hf := (analyticLeg_real_fiber_finite L hx).countable.image (fun t : ℝ => (L.γ (t : ℂ)).im)
  apply hf.mono
  rintro y ⟨t,ht,he⟩
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · simpa [vertical] using congrArg Complex.re he
  · simpa [vertical] using congrArg Complex.im he

/-- The dense countable-section hypothesis of the potential theorem is automatic
for every finite analytic leg system; no slit connectedness is needed. -/
theorem legSystem_dense_vertical_countable {ι : Type} [Fintype ι] (S : LegSystem ι) :
    Dense {x : ℝ | {y : ℝ | vertical x y ∈ S.supp}.Countable} := by
  let B : Set ℝ := Set.range (fun i => ((S.L i).γ 0).re)
  have hB : B.Countable := (Set.finite_range _).countable
  apply (hB.dense_compl (𝕜 := ℝ)).mono
  intro x hx
  have hlegs : (⋃ i, {y : ℝ | vertical x y ∈ (S.L i).range}).Countable := by
    apply Set.countable_iUnion
    intro i
    apply analyticLeg_vertical_countable
    intro he
    exact hx ⟨i,he.symm⟩
  have hinj : Function.Injective (vertical x) := by
    intro a b he
    simpa [vertical] using congrArg Complex.im he
  have hs : {y : ℝ | vertical x y ∈ S.Sg}.Countable := (S.Sg_finite.preimage (f := vertical x) hinj.injOn).countable
  apply (hlegs.union hs).mono
  intro y hy
  rcases hy with h | h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
  · exact Or.inr h

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.legSystem_dense_vertical_countable
