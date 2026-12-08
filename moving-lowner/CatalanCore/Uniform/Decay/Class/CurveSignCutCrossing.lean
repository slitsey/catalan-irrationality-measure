module

public import CatalanCore.Uniform.Decay.Class.CurveSignGraphCount
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open scoped BigOperators

/-- An orientation of the edges in the finite normalized graph, retaining graph
subdivision vertices. The cut map uses that same orientation on both cut banks. -/
structure GraphOrientation {V : Type*} (G : SimpleGraph V) where
  start : G.edgeSet → V
  finish : G.edgeSet → V
  endpoints : ∀ e : G.edgeSet, s(start e, finish e) = e.val

section Incidence

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Terminal vertex minus initial vertex, summed against the edge coefficients. -/
noncomputable def GraphOrientation.incidence (orientation : GraphOrientation G) :
    (G.edgeSet → ℝ) →ₗ[ℝ] (V → ℝ) :=
  LinearMap.pi fun v => ∑ e : G.edgeSet,
    ((if orientation.finish e = v then 1 else 0) -
      (if orientation.start e = v then 1 else 0) : ℝ) •
        (LinearMap.proj e : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ)

theorem GraphOrientation.incidence_apply (orientation : GraphOrientation G)
    (c : G.edgeSet → ℝ) (v : V) :
    orientation.incidence c v = ∑ e : G.edgeSet,
      ((if orientation.finish e = v then 1 else 0) -
        (if orientation.start e = v then 1 else 0) : ℝ) * c e := by
  simp [GraphOrientation.incidence, LinearMap.sum_apply, smul_eq_mul]

noncomputable abbrev GraphOrientation.Circulation (orientation : GraphOrientation G) :=
  orientation.incidence.ker

end Incidence

/-- The finite oriented intersection list. Each occurrence is a separate crossing,
including separate normalized crossings that project to the same point. -/
structure SignedCutCrossings (E : Type*) (h n : ℕ) where
  cut : Fin n → Fin h
  edge : Fin n → E
  positive : Fin n → Bool

/-- The signed coefficient sum on each marked cut. -/
noncomputable def SignedCutCrossings.readout {E : Type*} {h n : ℕ}
    (crossings : SignedCutCrossings E h n) :
    (E → ℝ) →ₗ[ℝ] (Fin h → ℝ) :=
  LinearMap.pi fun j => ∑ i : Fin n,
    (if crossings.cut i = j then (if crossings.positive i then 1 else -1) else 0 : ℝ) •
      (LinearMap.proj (crossings.edge i) : (E → ℝ) →ₗ[ℝ] ℝ)

theorem SignedCutCrossings.readout_apply {E : Type*} {h n : ℕ}
    (crossings : SignedCutCrossings E h n) (c : E → ℝ) (j : Fin h) :
    crossings.readout c j = ∑ i : Fin n,
      (if crossings.cut i = j then (if crossings.positive i then 1 else -1) else 0 : ℝ) *
        c (crossings.edge i) := by
  simp only [SignedCutCrossings.readout, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

section CrossingMap

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

noncomputable def crossingMap (orientation : GraphOrientation G) {h n : ℕ}
    (crossings : SignedCutCrossings G.edgeSet h n) :
    orientation.Circulation →ₗ[ℝ] (Fin h → ℝ) :=
  crossings.readout.comp orientation.incidence.ker.subtype

theorem crossingMap_apply (orientation : GraphOrientation G) {h n : ℕ}
    (crossings : SignedCutCrossings G.edgeSet h n)
    (c : orientation.Circulation) (j : Fin h) :
    crossingMap orientation crossings c j = ∑ i : Fin n,
      (if crossings.cut i = j then (if crossings.positive i then 1 else -1) else 0 : ℝ) *
        c.val (crossings.edge i) :=
  crossings.readout_apply c.val j

/-- The linear-algebra step after the cut-disc jump argument establishes
injectivity of the geometric crossing map. -/
theorem circulation_rank_le_cut_count (orientation : GraphOrientation G) {h n : ℕ}
    (crossings : SignedCutCrossings G.edgeSet h n)
    (injective : Function.Injective (crossingMap orientation crossings)) :
    Module.finrank ℝ orientation.Circulation ≤ h := by
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective injective

end CrossingMap

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.GraphOrientation.incidence_apply
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SignedCutCrossings.readout_apply
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.circulation_rank_le_cut_count
