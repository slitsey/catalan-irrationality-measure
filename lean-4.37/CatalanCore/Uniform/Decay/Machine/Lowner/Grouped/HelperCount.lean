module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Helper
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.RoundingCount
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

theorem helper_labels_card_linear (D : ClassDRationalDesign) (x : ℝ) (hx : x<0) :
    ∃ C : ℕ, ∀ n r : ℕ, 0<n → D.stride*r=n →
      (groupedResidueLabels D r ((n : ℝ)*x)).card ≤ C*n := by
  classical
  obtain ⟨A,hA,hbound⟩ := active_helper_bound D x hx
  let C : ℕ := ⌈A⌉₊+6
  have hC : A+6 ≤ (C : ℝ) := by dsimp [C]; push_cast; linarith [Nat.le_ceil A]
  refine ⟨C*Fintype.card (KeptHelper D), ?_⟩
  intro n r hn hs
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : groupedResidueLabels D r ((n : ℝ)*x) ⊆
      Finset.univ.sigma (fun j : HelperGroup D => (Finset.range (C*n)).product
        (Finset.univ : Finset (Fin (helperGroupOrder D j.val)))) := by
    intro q hq
    have hb := hbound n r hn hs q hq
    have he := (abs_le.mp (helper_index_error D ((n : ℝ)*x) q)).2
    have hre : (helperCoordinate D ((n : ℝ)*x) q : ℝ) = (helperPoint D ((n : ℝ)*x) q).re := by
      simp [helperPoint]
    have hp := Complex.abs_re_le_norm (helperPoint D ((n : ℝ)*x) q)
    have hkp : (q.2.1 : ℝ) ≤ A*n+4 := by rw [hre] at he; linarith [neg_abs_le (helperPoint D ((n : ℝ)*x) q).re]
    have hlt : (q.2.1 : ℝ) < (C*n : ℕ) := by
      push_cast
      have hh := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ n)
      nlinarith
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by exact_mod_cast hlt), Finset.mem_univ _⟩⟩
  apply (Finset.card_le_card hsub).trans_eq
  have hhelper : Fintype.card (KeptHelper D) = ∑ j : HelperGroup D,helperGroupOrder D j.val := by
    rw [← Fintype.card_congr (groupHelperEquivKept D)]
    simp [GroupHelper,Fintype.card_sigma]
  rw [hhelper, Finset.card_sigma]
  change (∑ j : HelperGroup D, ((Finset.range (C*n)).product
    (Finset.univ : Finset (Fin (helperGroupOrder D j.val)))).card) = _
  simp_rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum]
  ring
end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped




