module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Cells
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
open Set Filter Topology

def openCell (cuts p : Finset ℝ) : Set ℝ := {x | x∈Band.cutCell cuts p ∧ x∉cuts}
 theorem openCell_convex (cuts p : Finset ℝ) : Convex ℝ (openCell cuts p) := by
  refine convex_iff_ordConnected.mpr ⟨?_⟩
  intro x hx y hy z hz
  refine ⟨(Band.cutCell_convex cuts p).ordConnected.out' hx.1 hy.1 hz,?_⟩
  intro hzc
  have he := Band.cutCell_no_cross hx.1 hy.1 hzc hz
  exact hx.2 (he ▸ hzc)
 theorem openCell_compare {cuts p : Finset ℝ} {x y q : ℝ}
    (hx : x∈openCell cuts p) (hy : y∈openCell cuts p) (hq : q∈cuts) :
    (x<q ↔ y<q) ∧ (q<x ↔ q<y) := by
  have he : q≤x ↔ q≤y := (hx.1 q hq).symm.trans (hy.1 q hq)
  have hnx : x≠q := by intro hh; exact hx.2 (hh ▸ hq)
  have hny : y≠q := by intro hh; exact hy.2 (hh ▸ hq)
  constructor
  · simpa only [not_le] using not_congr he
  · exact ⟨fun h => lt_of_le_of_ne (he.mp h.le) (Ne.symm hny),
      fun h => lt_of_le_of_ne (he.mpr h.le) (Ne.symm hnx)⟩
noncomputable def patterns (cuts : Finset ℝ) : Finset (Finset ℝ) := by
  classical
  exact cuts.powerset.filter (fun p => (openCell cuts p).Nonempty)
noncomputable def representative (cuts p : Finset ℝ) : ℝ := by
  classical
  exact if hp : (openCell cuts p).Nonempty then Classical.choose hp else 0
 theorem representative_mem {cuts p : Finset ℝ} (hp : p∈patterns cuts) :
    representative cuts p∈openCell cuts p := by
  classical
  have hh := (Finset.mem_filter.mp hp).2
  simpa only [representative,dif_pos hh] using Classical.choose_spec hh
 theorem exists_pattern {cuts : Finset ℝ} {x : ℝ} (hx : x∉cuts) :
    ∃ p∈patterns cuts,x∈openCell cuts p := by
  classical
  let p := cuts.filter (fun q => q≤x)
  have hxp : x∈openCell cuts p := ⟨(by intro q hq; simp only [p,Finset.mem_filter,and_iff_right hq]),hx⟩
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),⟨x,hxp⟩⟩,hxp⟩
 theorem positive_on_connected_of_nonzero {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (hn : ∀ x∈s,f x≠0)
    {q : ℝ} (hq : q∈s) (hp : 0<f q) : ∀ x∈s,0<f x := by
  intro x hx
  by_contra hh
  obtain ⟨y,hy,he⟩ := hs.intermediate_value hx hq hf ⟨le_of_not_gt hh,hp.le⟩
  exact hn y hy he
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.TraceSigns.openCell_convex
