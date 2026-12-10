module

public import CatalanCore.Uniform.Decay.Class.CurveSignCutCrossing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open scoped BigOperators Classical

section Rank

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [Fintype G.edgeSet] [DecidableEq G.edgeSet]

/-- Sum the vertex coefficients separately on each connected component. -/
private noncomputable def componentSum (G : SimpleGraph V) :
    (V → ℝ) →ₗ[ℝ] (G.ConnectedComponent → ℝ) := by
  classical
  exact LinearMap.pi fun k => ∑ v : V,
    (if G.connectedComponentMk v = k then 1 else 0 : ℝ) •
      (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ)

private theorem componentSum_apply (G : SimpleGraph V) (f : V → ℝ)
    (k : G.ConnectedComponent) :
    componentSum G f k = ∑ v : V, if G.connectedComponentMk v = k then f v else 0 := by
  classical
  simp only [componentSum, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]

private theorem componentSum_single (G : SimpleGraph V) (v : V) (r : ℝ) :
    componentSum G (Pi.single v r) = (Pi.single (G.connectedComponentMk v) r : G.ConnectedComponent → ℝ) := by
  classical
  ext k
  rw [componentSum_apply, Fintype.sum_eq_single v]
  · simp [Pi.single_apply, eq_comm]
  · intro w hw
    simp [Pi.single_apply, hw, Ne.symm hw]

private theorem representative_exists (G : SimpleGraph V) :
    ∃ root : G.ConnectedComponent → V, ∀ k, G.connectedComponentMk (root k) = k := by
  classical
  have h (k : G.ConnectedComponent) : ∃ w : V, G.connectedComponentMk w = k :=
    SimpleGraph.ConnectedComponent.ind (fun w => ⟨w, rfl⟩) k
  exact ⟨fun k => (h k).choose, fun k => (h k).choose_spec⟩

private theorem componentSum_surjective (G : SimpleGraph V) :
    Function.Surjective (componentSum G) := by
  classical
  obtain ⟨root, hroot⟩ := representative_exists G
  intro y
  refine ⟨fun v => if root (G.connectedComponentMk v) = v
    then y (G.connectedComponentMk v) else 0, ?_⟩
  ext k
  rw [componentSum_apply, Fintype.sum_eq_single (root k)]
  · simp [hroot]
  · intro v hv
    by_cases h : G.connectedComponentMk v = k
    · simp [h, Ne.symm hv]
    · simp [h]

private theorem incidence_single (orientation : GraphOrientation G) (edge : G.edgeSet)
    (r : ℝ) : orientation.incidence (Pi.single edge r) =
      Pi.single (orientation.finish edge) r - Pi.single (orientation.start edge) r := by
  classical
  ext v
  rw [orientation.incidence_apply, Fintype.sum_eq_single edge]
  · simp [Pi.single_apply, sub_mul, ite_mul, eq_comm]
  · intro other h
    simp [Pi.single_apply, h, Ne.symm h]

/-- A weighted oriented step in an actual graph walk. -/
noncomputable def GraphOrientation.stepFlow (orientation : GraphOrientation G)
    {v w : V} (adj : G.Adj v w) (weight : ℝ) : G.edgeSet → ℝ :=
  let edge : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr adj⟩
  if orientation.start edge = v then Pi.single edge weight else -(Pi.single edge weight)

private theorem stepFlow_incidence (orientation : GraphOrientation G)
    {v w : V} (adj : G.Adj v w) (weight : ℝ) :
    orientation.incidence (orientation.stepFlow adj weight) =
      Pi.single w weight - Pi.single v weight := by
  let edge : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr adj⟩
  have hEdge : s(orientation.start edge, orientation.finish edge) = s(v, w) :=
    orientation.endpoints edge
  change orientation.incidence
    (if orientation.start edge = v then Pi.single edge weight else -(Pi.single edge weight)) = _
  rcases Sym2.eq_iff.mp hEdge with h | h
  · rw [ite_eq_left h.1, incidence_single, h.1, h.2]
  · have hNe : orientation.start edge ≠ v := by simpa only [h.1] using adj.ne.symm
    rw [ite_eq_right hNe, map_neg, incidence_single, h.1, h.2, neg_sub]

/-- The signed edge coefficients of a weighted walk. -/
noncomputable def GraphOrientation.walkFlow (orientation : GraphOrientation G) (weight : ℝ)
    {v w : V} (walk : G.Walk v w) : G.edgeSet → ℝ :=
  match walk with
  | .nil => 0
  | .cons adj tail => orientation.stepFlow adj weight + orientation.walkFlow weight tail

theorem GraphOrientation.walkFlow_incidence (orientation : GraphOrientation G) (weight : ℝ)
    {v w : V} (walk : G.Walk v w) :
    orientation.incidence (orientation.walkFlow weight walk) =
      Pi.single w weight - Pi.single v weight := by
  induction walk with
  | nil => simp [GraphOrientation.walkFlow]
  | cons adj tail ih =>
    rw [GraphOrientation.walkFlow, map_add, stepFlow_incidence, ih]
    abel

/-- Zero-weight routes do not contribute to the circulation decomposition. -/
theorem GraphOrientation.walkFlow_zero (orientation : GraphOrientation G)
    {v w : V} (walk : G.Walk v w) : orientation.walkFlow 0 walk = 0 := by
  induction walk with
  | nil => rfl
  | cons adj tail ih => simp [GraphOrientation.walkFlow, GraphOrientation.stepFlow, ih]

private theorem single_sub_mem_range_of_reachable (orientation : GraphOrientation G)
    {v w : V} (reachable : G.Reachable v w) (r : ℝ) :
    Pi.single w r - Pi.single v r ∈ orientation.incidence.range := by
  obtain ⟨path⟩ := reachable
  exact ⟨orientation.walkFlow r path, orientation.walkFlow_incidence r path⟩

private theorem sum_pi_single {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ) :
    (∑ i : I, Pi.single i (f i)) = f := by
  ext j
  rw [Finset.sum_apply, Fintype.sum_eq_single j]
  · simp
  · intro i hi
    simp [Pi.single_apply, hi, Ne.symm hi]

private theorem sum_rootDifferences_eq_of_sum_zero
    (root : G.ConnectedComponent → V) (hroot : ∀ k, G.connectedComponentMk (root k) = k)
    (f : V → ℝ) (hSum : componentSum G f = 0) :
    (∑ v : V, (Pi.single v (f v) - Pi.single (root (G.connectedComponentMk v)) (f v))) = f := by
  classical
  have hCorrection (w : V) :
      ∑ v : V, (Pi.single (root (G.connectedComponentMk v)) (f v) : V → ℝ) w = 0 := by
    by_cases hw : root (G.connectedComponentMk w) = w
    · have ht (v : V) : root (G.connectedComponentMk v) = w ↔
          G.connectedComponentMk v = G.connectedComponentMk w := by
        constructor
        · intro h
          calc
            G.connectedComponentMk v = G.connectedComponentMk (root (G.connectedComponentMk v)) :=
              (hroot _).symm
            _ = G.connectedComponentMk w := congrArg G.connectedComponentMk h
        · intro h
          exact (congrArg root h).trans hw
      have hSum : componentSum G f (G.connectedComponentMk w) = 0 :=
        congrFun hSum _
      rw [componentSum_apply] at hSum
      calc
        _ = ∑ v : V, if G.connectedComponentMk v = G.connectedComponentMk w
              then f v else 0 := by
                apply Finset.sum_congr rfl
                intro v _
                by_cases h : G.connectedComponentMk v = G.connectedComponentMk w
                · have he := (ht v).2 h
                  rw [he, Pi.single_eq_same, ite_eq_left h]
                · have he : root (G.connectedComponentMk v) ≠ w :=
                    fun e => h ((ht v).1 e)
                  simp [Pi.single_apply, h, he, Ne.symm he]
        _ = 0 := hSum
    · apply Finset.sum_eq_zero
      intro v _
      have hne : root (G.connectedComponentMk v) ≠ w := by
        intro he
        have hc : G.connectedComponentMk v = G.connectedComponentMk w := by
          rw [← he, hroot]
        exact hw ((congrArg root hc).symm.trans he)
      simp [Pi.single_apply, hne, Ne.symm hne]
  rw [Finset.sum_sub_distrib, sum_pi_single]
  ext w
  rw [Pi.sub_apply, Finset.sum_apply, hCorrection, sub_zero]

private theorem incidence_range_eq_ker (orientation : GraphOrientation G) :
    orientation.incidence.range = (componentSum G).ker := by
  classical
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    conv_lhs => rw [← sum_pi_single c]
    rw [map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro e _
    have hadj : G.Adj (orientation.start e) (orientation.finish e) := by
      apply G.mem_edgeSet.mp
      rw [orientation.endpoints e]
      exact e.property
    rw [incidence_single, map_sub, componentSum_single, componentSum_single,
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj, sub_self]
  · intro f hf
    obtain ⟨root, hroot⟩ := representative_exists G
    have hDecomp := sum_rootDifferences_eq_of_sum_zero root hroot f (LinearMap.mem_ker.mp hf)
    rw [← hDecomp]
    apply Submodule.sum_mem
    intro v _
    apply single_sub_mem_range_of_reachable orientation _ (f v)
    exact SimpleGraph.ConnectedComponent.exact (hroot _)

/-- The rank of the real circulation space is the finite Euler cycle rank. -/
theorem circulation_finrank (orientation : GraphOrientation G) :
    Module.finrank ℝ orientation.Circulation = graphCycleRank G := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hIncidence := orientation.incidence.finrank_range_add_finrank_ker
  have hComponents := (componentSum G).finrank_range_add_finrank_ker
  rw [incidence_range_eq_ker orientation, Module.finrank_pi,
    Set.fintypeCard_eq_ncard] at hIncidence
  rw [LinearMap.range_eq_top_of_surjective _ (componentSum_surjective G),
    finrank_top, Module.finrank_pi, Module.finrank_pi] at hComponents
  have hEuler := graphCycleRank_add_vertex_card G
  simp only [Nat.card_eq_fintype_card] at hEuler
  change Module.finrank ℝ orientation.incidence.ker = graphCycleRank G
  omega

/-- Incidence in the cut-disc forest has no nonzero circulation. -/
theorem forest_circulation_eq_zero (orientation : GraphOrientation G)
    (forest : G.IsAcyclic) (c : orientation.Circulation) : c = 0 := by
  have hRank : Module.finrank ℝ orientation.Circulation = 0 := by
    rw [circulation_finrank, (graphCycleRank_eq_zero_iff G).2 forest]
  have : Subsingleton orientation.Circulation := Module.finrank_zero_iff.mp hRank
  exact Subsingleton.elim _ _

/-- On a forest, all flow is routed along paths between the marked
nonzero-divergence leaves. Terms with zero weight make no contribution. -/
theorem forest_flow_path_decomposition (orientation : GraphOrientation G)
    (forest : G.IsAcyclic) (coefficients : G.edgeSet → ℝ) (allowed : Finset V)
    (support : ∀ v ∉ allowed, orientation.incidence coefficients v = 0) :
    ∃ (root : G.ConnectedComponent → V)
      (paths : ∀ v, G.Path (root (G.connectedComponentMk v)) v),
      (∀ v, orientation.incidence coefficients v ≠ 0 →
        v ∈ allowed ∧ root (G.connectedComponentMk v) ∈ allowed) ∧
      coefficients = ∑ v : V,
        orientation.walkFlow (orientation.incidence coefficients v) (paths v).val := by
  classical
  let divergence := orientation.incidence coefficients
  obtain ⟨base, hBase⟩ := representative_exists G
  let root (k : G.ConnectedComponent) : V :=
    if h : ∃ v, G.connectedComponentMk v = k ∧ divergence v ≠ 0
    then h.choose else base k
  have hRoot (k : G.ConnectedComponent) : G.connectedComponentMk (root k) = k := by
    dsimp only [root]
    split
    · rename_i h
      exact h.choose_spec.1
    · exact hBase k
  have hPath (v : V) : Nonempty (G.Path (root (G.connectedComponentMk v)) v) := by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hRoot (G.connectedComponentMk v))
    exact ⟨w.toPath⟩
  let paths (v : V) := Classical.choice (hPath v)
  refine ⟨root, paths, ?_, ?_⟩
  · intro v hNonzero
    have hv : divergence v ≠ 0 := hNonzero
    have hRef : ∃ w, G.connectedComponentMk w = G.connectedComponentMk v ∧ divergence w ≠ 0 :=
      ⟨v, rfl, hv⟩
    constructor
    · by_contra hvOutside
      exact hv (support v hvOutside)
    · by_contra hRootOutside
      have hRootNonzero : divergence (root (G.connectedComponentMk v)) ≠ 0 := by
        simpa only [root, dite_eq_left hRef] using hRef.choose_spec.2
      exact hRootNonzero (support _ hRootOutside)
  · let routed : G.edgeSet → ℝ :=
      ∑ v : V, orientation.walkFlow (divergence v) (paths v).val
    have hSum : componentSum G divergence = 0 := by
      have hrange : divergence ∈ orientation.incidence.range := ⟨coefficients, rfl⟩
      rw [incidence_range_eq_ker orientation] at hrange
      exact LinearMap.mem_ker.mp hrange
    have hDiv : orientation.incidence routed = divergence := by
      simp only [routed, map_sum, GraphOrientation.walkFlow_incidence]
      exact sum_rootDifferences_eq_of_sum_zero root hRoot divergence hSum
    have hResidual : coefficients - routed ∈ orientation.incidence.ker := by
      rw [LinearMap.mem_ker, map_sub, hDiv]
      exact sub_self _
    have hZero : (⟨coefficients - routed, hResidual⟩ : orientation.Circulation) = 0 :=
      forest_circulation_eq_zero orientation forest _
    exact sub_eq_zero.mp (congrArg Subtype.val hZero)

end Rank

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.GraphOrientation.walkFlow_incidence
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.circulation_finrank
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.forest_circulation_eq_zero
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.forest_flow_path_decomposition
