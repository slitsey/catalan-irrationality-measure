module

public import CatalanCore.Uniform.Content.Generic.UR.DensityBound
public import CatalanCore.Uniform.Content.Generic.UR.DensityLip
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Density, the bound passes from a cell to its closure (hbd at piece ends, C01 step 9)

For a cell model whose sums are the sums of the rungs behind its counts (`Cons`: `s_i(v) = v n_i(v) - Σ_{w<v} n_i(w)`
and `s_i = 0` below `vlo`; true for the closed counts `rcnt`/`rsum` of every list, proved per row), the cell
ladder is `phiMax y = max_{c ∈ [vlo, vhi]} (H c - Σ_{vlo ≤ w < c} N(w; y))` (`DensityLip`), a continuous function
of `y`.  Hence a bound on the ladder at the cut on the open cell holds on the closed cell
(`ladF_closure_bound`): the values at the structural breakpoints and the piece ends are limits of interior
values.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology

namespace CatalanCore.Uniform.Content.Generic.UR

namespace CellModel

variable {ι : Type} [Fintype ι] (M : CellModel ι)

/-- The sums are the sums of the rungs behind the counts. -/
def Cons : Prop :=
  (∀ i v, v < M.vlo → M.s i v = 0) ∧
    ∀ i v, M.s i v = v * (M.n i v : ℤ) - ∑ w ∈ Finset.Ico M.vlo v, (M.n i w : ℤ)

/-- `L(c; y)`. -/
noncomputable def gF (c : ℤ) (y : ℝ) : ℝ := LF (fun v => M.N v y) (M.H : ℝ) M.vlo c

lemma N_continuous (v : ℤ) : Continuous (fun y : ℝ => M.N v y) := by
  unfold N
  fun_prop

lemma gF_continuous (c : ℤ) : Continuous (M.gF c) := by
  unfold gF LF Lsum
  exact continuous_const.sub (continuous_finsetSum _ fun w _ => M.N_continuous w)

lemma S_eq_cons (hc : M.Cons) (y : ℝ) (v : ℤ) :
    M.S v y = v * M.N v y - Lsum (fun w => M.N w y) M.vlo v := by
  have h2 : ∀ i, ((M.s i v : ℤ) : ℝ) =
      (v : ℝ) * (M.n i v : ℝ) - ∑ w ∈ Finset.Ico M.vlo v, (M.n i w : ℝ) := fun i => by
    rw [hc.2 i v]; push_cast; ring
  unfold S N Lsum
  calc ∑ i, ((M.wa i : ℝ) + M.wb i * y) * (M.s i v : ℝ)
      = ∑ i, ((v : ℝ) * (((M.wa i : ℝ) + M.wb i * y) * (M.n i v : ℝ)) -
          ∑ w ∈ Finset.Ico M.vlo v, ((M.wa i : ℝ) + M.wb i * y) * (M.n i w : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2 i, mul_sub, ← Finset.mul_sum]; ring
    _ = (v : ℝ) * ∑ i, ((M.wa i : ℝ) + M.wb i * y) * (M.n i v : ℝ) -
          ∑ w ∈ Finset.Ico M.vlo v, ∑ i, ((M.wa i : ℝ) + M.wb i * y) * (M.n i w : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]

/-- The cell ladder is a finite maximum of the affine functions `gF c`. -/
noncomputable def phiMax (y : ℝ) : ℝ :=
  if h : (Finset.Icc M.vlo M.vhi).Nonempty then (Finset.Icc M.vlo M.vhi).sup' h (fun c => M.gF c y)
  else 0

lemma phiMax_continuous (hne : (Finset.Icc M.vlo M.vhi).Nonempty) : Continuous M.phiMax := by
  have : M.phiMax = fun y => (Finset.Icc M.vlo M.vhi).sup' hne (fun c => M.gF c y) := by
    funext y; unfold phiMax; rw [dif_pos hne]
  rw [this]
  exact Continuous.finset_sup'_apply hne fun c _ => M.gF_continuous c

/-- At a cut, the ladder is `phiMax`. -/
theorem ladF_eq_phiMax (hc : M.Cons) {y : ℝ} (hW : ∀ i, 0 ≤ (M.wa i : ℝ) + M.wb i * y) {c : ℤ}
    (hlo : M.vlo ≤ c) (hhi : c ≤ M.vhi) (hcut : IsCutF (fun v => M.N v y) (M.H : ℝ) c) :
    ladF (fun v => M.N v y) (fun v => M.S v y) (M.H : ℝ) c = M.phiMax y := by
  have hne : (Finset.Icc M.vlo M.vhi).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩
  rw [ladF_eq_LF (fun v hv => M.N_low hv) (M.S_eq_cons hc y) hlo]
  unfold phiMax
  rw [dif_pos hne]
  apply le_antisymm
  · exact Finset.le_sup' (fun c => M.gF c y) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  · refine Finset.sup'_le _ _ fun c' hc' => ?_
    exact LF_le_at_cut (M.N_mono_at hW) hcut hlo (Finset.mem_Icc.mp hc').1

/-- **The bound passes to the closed cell.**  If `|Φ| ≤ C` at the cut on the open interval `(l', r')`, it holds at
every point of `[l', r']` where the weights are nonnegative and the capacity holds. -/
theorem ladF_closure_bound (hc : M.Cons) {l' r' C : ℝ} (hlr : l' < r')
    (hW : ∀ y ∈ Icc l' r', ∀ i, 0 ≤ (M.wa i : ℝ) + M.wb i * y)
    (hhi : ∀ y ∈ Icc l' r', (M.H : ℝ) ≤ M.N M.vhi y)
    (hC : ∀ y ∈ Ioo l' r', ∀ c : ℤ, M.vlo ≤ c → c ≤ M.vhi → IsCutF (fun v => M.N v y) (M.H : ℝ) c →
      |ladF (fun v => M.N v y) (fun v => M.S v y) (M.H : ℝ) c| ≤ C) :
    ∀ y ∈ Icc l' r', ∀ c : ℤ, M.vlo ≤ c → c ≤ M.vhi → IsCutF (fun v => M.N v y) (M.H : ℝ) c →
      |ladF (fun v => M.N v y) (fun v => M.S v y) (M.H : ℝ) c| ≤ C := by
  intro y hy c hlo hch hcut
  rw [M.ladF_eq_phiMax hc (hW y hy) hlo hch hcut]
  have hne : (Finset.Icc M.vlo M.vhi).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨hlo, hch⟩⟩
  have hcl : IsClosed {y : ℝ | |M.phiMax y| ≤ C} :=
    isClosed_le (M.phiMax_continuous hne).abs continuous_const
  have hsub : Ioo l' r' ⊆ {y : ℝ | |M.phiMax y| ≤ C} := by
    intro y' hy'
    have hy'c : y' ∈ Icc l' r' := Ioo_subset_Icc_self hy'
    obtain ⟨c', h1, h2, h3⟩ := M.cut_exists_at (hW y' hy'c) (hhi y' hy'c)
    have := hC y' hy' c' h1 h2 h3
    rwa [M.ladF_eq_phiMax hc (hW y' hy'c) h1 h2 h3] at this
  have := closure_minimal hsub hcl
  rw [closure_Ioo hlr.ne] at this
  exact this hy

end CellModel

end CatalanCore.Uniform.Content.Generic.UR
