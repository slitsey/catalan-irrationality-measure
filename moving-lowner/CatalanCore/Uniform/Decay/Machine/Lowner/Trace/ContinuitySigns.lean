module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Set
 theorem negative_on_Iio_of_nonzero {f : ℝ → ℝ} {b a : ℝ}
    (hf : ContinuousOn f (Iio b)) (ha : a < b) (hfa : f a < 0)
    (hn : ∀ t < b, f t ≠ 0) : ∀ t < b, f t < 0 := by
  intro t ht
  by_contra hh
  have hp : 0 ≤ f t := le_of_not_gt hh
  have hc : ContinuousOn f (uIcc a t) := hf.mono (by
    intro y hy
    rcases mem_uIcc.mp hy with hy|hy <;> exact lt_of_le_of_lt hy.2 (by assumption))
  obtain ⟨y,hy,he⟩ := intermediate_value_uIcc hc (show (0:ℝ) ∈ uIcc (f a) (f t) from
    mem_uIcc.mpr (Or.inl ⟨hfa.le,hp⟩))
  have hyb : y < b := by
    rcases mem_uIcc.mp hy with hy|hy <;> exact lt_of_le_of_lt hy.2 (by assumption)
  exact hn y hyb he


end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

