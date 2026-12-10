module
public import CatalanCore.Uniform.Decay.Machine.Lowner.PartialFractions
public import CatalanCore.Uniform.Decay.Machine.Lowner.RationalEval
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open scoped BigOperators
variable {ι : Type*}

noncomputable def simpleSum (s : Finset ι) (a c : ι → ℚ) : RatFun :=
  ∑ j ∈ s, algebraMap ℚ RatFun (c j) * (RatFunc.X - algebraMap ℚ RatFun (a j))⁻¹

noncomputable def simpleResidue (s : Finset ι) (a c : ι → ℚ) (z : ℂ) : ℂ :=
  ∑ j ∈ s, if (a j : ℂ) = z then (c j : ℂ) else 0

theorem simpleSum_eval (s : Finset ι) (a c : ι → ℚ) {z : ℂ}
    (hz : ∀ j ∈ s, z ≠ (a j : ℂ)) :
    RegularAt (simpleSum s a c) z ∧ (simpleSum s a c).evalC z = ∑ j ∈ s, (c j : ℂ) / (z - (a j : ℂ)) := by
  constructor
  · exact regularAt_sum s _ fun j hj => (simplePole_eval (c j) (a j) (hz j hj)).1
  · rw [simpleSum, eval_sum s _ (fun j hj => (simplePole_eval (c j) (a j) (hz j hj)).1)]
    exact Finset.sum_congr rfl fun j hj => (simplePole_eval (c j) (a j) (hz j hj)).2

/-- Grouping repeated poles does not impose a distinctness condition on the design. -/
theorem sum_simpleResidue (s : Finset ι) (a c : ι → ℚ) (S : Finset ℂ)
    (hS : ∀ j ∈ s, (a j : ℂ) ∈ S) (F : ℂ → ℂ) :
    (∑ z ∈ S, simpleResidue s a c z * F z) = ∑ j ∈ s, (c j : ℂ) * F (a j) := by
  classical
  unfold simpleResidue
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single (a j : ℂ)]
  · simp
  · intro b hb hba
    simp [Ne.symm hba]
  · exact fun h => False.elim (h (hS j hj))

private theorem mult_zero_of_not_mem (f : RatFun) {a : ℂ} (ha : a ∉ f.poles) : f.mult a = 0 := by
  classical
  simpa only [RatFun.mult, RatFun.poles, Multiset.count_eq_zero, Multiset.mem_toFinset] using ha

private noncomputable def shiftedPF (f : RatFun) (a : ℂ) (j : ℕ) : ℂ :=
  if j = 0 then 0 else f.pfC a (j - 1)

private theorem shiftedPF_sum (f : RatFun) (a z : ℂ) :
    (∑ j : Fin (f.mult a + 1), shiftedPF f a j / (z - a) ^ (f.mult a + 1 - j.val)) =
      ∑ j ∈ Finset.range (f.mult a), f.pfC a j / (z - a) ^ (f.mult a - j) := by
  rw [Fin.sum_univ_succ]
  simp only [shiftedPF, Fin.val_zero, ite_true, zero_div, zero_add, Fin.val_succ,
    Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Nat.add_sub_add_right]
  rw [Finset.sum_range]

private theorem shiftedPF_on_superset (f : RatFun) (S : Finset ℂ) (hS : f.poles ⊆ S) (z : ℂ)
    (hz : ∀ a ∈ f.poles, z ≠ a) :
    f.pfQ.eval z + (∑ a ∈ S, ∑ j : Fin (f.mult a + 1),
      shiftedPF f a j / (z - a) ^ (f.mult a + 1 - j.val)) = f.evalC z := by
  rw [f.pf_spec z hz]
  congr 1
  simp_rw [shiftedPF_sum]
  exact (Finset.sum_subset hS fun a ha hnot => by rw [mult_zero_of_not_mem f hnot]; simp).symm


private theorem lastFraction_sum (m : ℕ) (r w : ℂ) :
    (∑ j : Fin (m + 1), (if j.val = m then r else 0) / w ^ (m + 1 - j.val)) = r / w := by
  rw [Fin.sum_univ_castSucc]
  have hzero : (∑ j : Fin m, (if j.val = m then r else 0) / w ^ (m + 1 - j.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [Nat.ne_of_lt j.isLt]
  simpa only [Fin.val_castSucc, Fin.val_last, ite_true, Nat.add_sub_cancel_left, pow_one, hzero, zero_add]

/-- The canonical primitive of a sum of simple rational poles is the same sum
of the explicit logarithmic primitives, including cancellation and repeated poles. -/
theorem simpleSum_doublePrimitive (s : Finset ι) (a c : ι → ℚ) (z : ℂ) :
    (simpleSum s a c).doublePrimitive z =
      ∑ j ∈ s, (c j : ℂ) * Gterm 1 (z - (a j : ℂ)) := by
  classical
  let f := simpleSum s a c
  let r := simpleResidue s a c
  let S : Finset ℂ := f.poles ∪ s.image (fun j => (a j : ℂ))
  have hSp : f.poles ⊆ S := Finset.subset_union_left
  have hSa (j : ι) (hj : j ∈ s) : (a j : ℂ) ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  obtain ⟨hq, hc⟩ := partialFractions_unique S (fun a => f.mult a + 1) f.pfQ 0
    (shiftedPF f) (fun a j => if j = f.mult a then r a else 0) (by
      intro w hw
      rw [shiftedPF_on_superset f S hSp w (fun a ha => hw a (hSp ha))]
      simp only [Polynomial.eval_zero, zero_add]
      simp_rw [lastFraction_sum]
      calc
        f.evalC w = ∑ j ∈ s, (c j : ℂ) / (w - (a j : ℂ)) :=
          (simpleSum_eval s a c (fun j hj => hw (a j) (hSa j hj))).2
        _ = ∑ b ∈ S, r b / (w - b) := by
          simpa only [div_eq_mul_inv] using (sum_simpleResidue s a c S hSa (fun b => (w - b)⁻¹)).symm)
  have hcoeff (b : ℂ) (hb : b ∈ f.poles) (j : ℕ) (hj : j < f.mult b) :
      f.pfC b j = if j + 1 = f.mult b then r b else 0 := by
    have hh := hc b (hSp hb) (j + 1) (by omega)
    simpa only [shiftedPF, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using hh
  have hrzero (b : ℂ) (hb : b ∈ S) (hnot : b ∉ f.poles) : r b = 0 := by
    have hm := mult_zero_of_not_mem f hnot
    have hh := hc b hb 0 (by omega)
    simp only [shiftedPF, ite_true, hm] at hh
    exact hh.symm
  have hsum (b : ℂ) (hb : b ∈ f.poles) :
      (∑ j ∈ Finset.range (f.mult b), f.pfC b j * Gterm (f.mult b - j) (z - b)) = r b * Gterm 1 (z - b) := by
    have hm : 0 < f.mult b := by simpa [RatFun.mult, RatFun.poles] using hb
    rw [Finset.sum_eq_single (f.mult b - 1)]
    · rw [hcoeff b hb _ (by omega)]
      simp only [show f.mult b - 1 + 1 = f.mult b by omega, ite_true,
        show f.mult b - (f.mult b - 1) = 1 by omega]
    · intro j hj hne
      rw [hcoeff b hb j (Finset.mem_range.mp hj), if_neg (show j + 1 ≠ f.mult b by omega), zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  change f.doublePrimitive z = _
  unfold RatFun.doublePrimitive
  rw [hq]
  simp only [polyDP, Polynomial.natDegree_zero, Polynomial.coeff_zero, zero_mul, zero_div, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_congr rfl hsum]
  calc
    _ = ∑ b ∈ S, r b * Gterm 1 (z - b) :=
      Finset.sum_subset hSp fun b hb hnot => by rw [hrzero b hb hnot, zero_mul]
    _ = _ := sum_simpleResidue s a c S hSa (fun b => Gterm 1 (z - b))
end CatalanCore.Uniform.Decay.Machine.Lowner


