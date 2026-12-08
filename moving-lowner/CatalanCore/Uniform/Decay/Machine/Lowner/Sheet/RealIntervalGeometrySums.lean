module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIntervalGeometryNumbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealNumbersMeasure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex Filter Topology MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Uniform.Decay.Machine.Lowner
 theorem numbersInterval_list_nodup {D : ClassDRationalDesign} (n : Numbers D) :
    (n.gapPairs++n.intervals).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨n.gapPairs_nodup,n.intervals_nodup,?_⟩
  apply List.disjoint_left.mpr
  intro iv hi hb
  rcases (n.gap_pair_properties hi).2.2 iv hb with hh|hh <;> linarith [(n.gap_pair_properties hi).1]
private theorem list_toFinset_sum {α A : Type*} [DecidableEq α] [AddCommMonoid A]
    (xs : List α) (hn : xs.Nodup) (f : α → A) :
    (∑ x∈xs.toFinset,f x)=(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hx),ih ht]
    rfl
 theorem numbersInterval_sum {D : ClassDRationalDesign} (n : Numbers D) {A : Type*} [AddCommMonoid A]
    (f : ℝ × ℝ → A) :
    (∑ i : numbersIntervalSet n,f i.val)=(n.gapPairs.map f).sum+(n.intervals.map f).sum := by
  classical
  rw [Finset.sum_coe_sort]
  change (∑ iv∈(n.gapPairs++n.intervals).toFinset,f iv)=_
  rw [list_toFinset_sum _ (numbersInterval_list_nodup n),List.map_append,List.sum_append]
 theorem cauchyTransform_fintype_sum {ι : Type*} [Fintype ι] (μ : ι → Measure ℂ) (z : ℂ)
    (hi : ∀ i,Integrable (fun s : ℂ => (z-s)⁻¹) (μ i)) :
    cauchyTransform (∑ i,μ i) z=∑ i,cauchyTransform (μ i) z :=
  integral_finsetSum_measure (fun i _ => hi i)
#print axioms numbersInterval_sum
end CatalanCore.Uniform.Decay.Machine.LownerSheet
