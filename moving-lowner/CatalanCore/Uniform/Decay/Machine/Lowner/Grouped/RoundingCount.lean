module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Rounding
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

def InteriorLabel (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) (q : GroupedResidueLabel D) : Prop :=
  min ((D.pole q.1.val).head r) (D.crossingCut x q.1.val) + roundingBuffer D q.1.val ≤ q.2.1 ∧
  q.2.1 + roundingBuffer D q.1.val ≤ max ((D.pole q.1.val).head r) (D.crossingCut x q.1.val)

noncomputable def badLabels (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) : Finset (GroupedResidueLabel D) :=
  by
    classical
    exact (groupedResidueLabels D r x).filter (fun q => ¬InteriorLabel D r x q)

noncomputable def roundingBound (D : ClassDRationalDesign) : ℕ :=
  ∑ j : HelperGroup D, 2 * roundingBuffer D j.val * helperGroupOrder D j.val

/-- Only a bounded number of labels can be affected by rounding either endpoint. -/
theorem badLabels_card (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) :
    (badLabels D r x).card ≤ roundingBound D := by
  classical
  let W (j : HelperGroup D) : Finset ℕ :=
    Finset.Ico (min ((D.pole j.val).head r) (D.crossingCut x j.val))
      (min ((D.pole j.val).head r) (D.crossingCut x j.val) + roundingBuffer D j.val) ∪
    Finset.Ico (max ((D.pole j.val).head r) (D.crossingCut x j.val) - roundingBuffer D j.val)
      (max ((D.pole j.val).head r) (D.crossingCut x j.val))
  have hsub : badLabels D r x ⊆ Finset.univ.sigma (fun j => (W j).product (Finset.univ : Finset (Fin (helperGroupOrder D j.val)))) := by
    intro q hq
    simp only [badLabels, Finset.mem_filter] at hq
    obtain ⟨hact, hbad⟩ := hq
    unfold groupedResidueLabels at hact
    have hact' := (Finset.mem_product.mp (Finset.mem_sigma.mp hact).2).1
    simp only [Finset.mem_union, Finset.mem_Ico] at hact'
    have hbad' := hbad
    simp only [InteriorLabel] at hbad'
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
    simp only [W, Finset.mem_union, Finset.mem_Ico]
    have hmin := Nat.min_le_left ((D.pole q.1.val).head r) (D.crossingCut x q.1.val)
    have hmin' := Nat.min_le_right ((D.pole q.1.val).head r) (D.crossingCut x q.1.val)
    have hmax := Nat.le_max_left ((D.pole q.1.val).head r) (D.crossingCut x q.1.val)
    have hmax' := Nat.le_max_right ((D.pole q.1.val).head r) (D.crossingCut x q.1.val)
    omega
  calc
    _ ≤ (Finset.univ.sigma (fun j => (W j).product (Finset.univ : Finset (Fin (helperGroupOrder D j.val))))).card := Finset.card_le_card hsub
    _ = ∑ j, (W j).card * helperGroupOrder D j.val := by simp [Finset.card_sigma]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have hW : (W j).card ≤ 2 * roundingBuffer D j.val := by
        have hh := Finset.card_union_le
          (Finset.Ico (min ((D.pole j.val).head r) (D.crossingCut x j.val))
            (min ((D.pole j.val).head r) (D.crossingCut x j.val) + roundingBuffer D j.val))
          (Finset.Ico (max ((D.pole j.val).head r) (D.crossingCut x j.val) - roundingBuffer D j.val)
            (max ((D.pole j.val).head r) (D.crossingCut x j.val)))
        simp only [Nat.card_Ico] at hh
        dsimp [W]
        omega
      exact Nat.mul_le_mul_right (helperGroupOrder D j.val) hW

end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped


