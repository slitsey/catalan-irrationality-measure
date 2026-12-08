module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Configuration
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Rounding

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

/-- A helper never approaches any integer node closer than its fixed rational grid denominator. -/
theorem helper_integer_clearance (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) (m : ℕ) :
    1/(helperDenom D:ℝ) ≤ ‖helperPoint D x q-(m:ℂ)‖ := by
  have hD : (0:ℚ)<helperDenom D := by dsimp [helperDenom]; positivity
  have hne : helperNumerator D x q-(m:ℤ)*helperDenom D ≠ 0 := by
    intro he
    apply helperCoordinate_ne_int D x q (m:ℤ)
    rw [helperCoordinate_num]
    have hh : helperNumerator D x q=(m:ℤ)*helperDenom D := sub_eq_zero.mp he
    rw [hh]
    push_cast
    field_simp
  have hi : (1:ℤ)≤|helperNumerator D x q-(m:ℤ)*helperDenom D| := by
    have := abs_pos.mpr hne
    omega
  have hq : (1:ℚ)/helperDenom D ≤ |helperCoordinate D x q-(m:ℚ)| := by
    rw [helperCoordinate_num,div_sub' hD.ne',abs_div,abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    rw [mul_comm (helperDenom D:ℚ) (m:ℚ)]
    exact_mod_cast hi
  have hr : (1:ℝ)/helperDenom D ≤ |(helperCoordinate D x q:ℝ)-(m:ℝ)| := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hq
    push_cast at hh
    simpa [helperDenom] using hh
  have he : helperPoint D x q-(m:ℂ)=(((helperCoordinate D x q:ℝ)-(m:ℝ):ℝ):ℂ) := by
    simp [helperPoint]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact hr

theorem helper_upper (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) :
    (helperPoint D x q).re ≤ 4 := by
  have h := (abs_le.mp (helper_index_error D x q)).2
  have he : (helperPoint D x q).re=(helperCoordinate D x q:ℝ) := by simp [helperPoint]
  rw [he]
  linarith [Nat.cast_nonneg (α := ℝ) q.2.1]

theorem helper_near_index (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D)
    (hq : -1<(helperPoint D x q).re) : q.2.1<5 := by
  have h := (abs_le.mp (helper_index_error D x q)).2
  have he : (helperPoint D x q).re=(helperCoordinate D x q:ℝ) := by simp [helperPoint]
  rw [he] at hq
  have hh : (q.2.1:ℝ)<5 := by linarith
  exact_mod_cast hh

noncomputable def nearHelperLabels (D : ClassDRationalDesign) : Finset (GroupedResidueLabel D) :=
  Finset.univ.sigma fun j : HelperGroup D => (Finset.range 5).product (Finset.univ : Finset (Fin (helperGroupOrder D j.val)))

theorem nearHelperLabels_mem (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D)
    (hq : -1<(helperPoint D x q).re) : q ∈ nearHelperLabels D := by
  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (helper_near_index D x q hq),Finset.mem_univ _⟩⟩

theorem nearHelperLabels_card (D : ClassDRationalDesign) :
    (nearHelperLabels D).card=5*Fintype.card (KeptHelper D) := by
  rw [← Fintype.card_congr (groupHelperEquivKept D)]
  simp [nearHelperLabels,GroupHelper,Fintype.card_sigma,Finset.mul_sum]

/-- All active helpers stay in one bounded scaled interval, including the few
helpers outside the canonical limiting arm support. -/
theorem active_helper_bound (D : ClassDRationalDesign) (x : ℝ) (hx : x<0) :
    ∃ A : ℝ,1≤A ∧ ∀ n r : ℕ,0<n → D.stride*r=n →
      ∀ q ∈ groupedResidueLabels D r ((n:ℝ)*x),‖helperPoint D ((n:ℝ)*x) q‖ ≤ A*n := by
  let H : ℝ := ∑ j, (|((D.pole j).headRate:ℝ)|+|(D.pole j).headError|)
  have hH : 0≤H := by dsimp [H]; exact Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨5+|x|+H,by linarith [abs_nonneg x],?_⟩
  intro n r hn hs q hq
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hj : |((D.pole q.1.val).headRate:ℝ)|+|(D.pole q.1.val).headError|≤H :=
    by
      dsimp [H]
      exact Finset.single_le_sum (f:=fun j => |((D.pole j).headRate:ℝ)|+|(D.pole j).headError|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ q.1.val)
  have hh := (abs_le.mp (D.head_close r q.1.val)).2
  rw [hs] at hh
  have hhead : ((D.pole q.1.val).head r:ℝ)≤H*n := by
    have h1 := le_mul_of_one_le_right (abs_nonneg (D.pole q.1.val).headError) hnR
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self ((D.pole q.1.val).headRate:ℝ)) hn0.le
    have h3 := mul_le_mul_of_nonneg_right hj hn0.le
    linarith [le_abs_self (D.pole q.1.val).headError]
  have hc := (abs_le.mp (crossingCut_error D (mul_neg_of_pos_of_neg hn0 hx) q.1.val)).2
  have hcut : (D.crossingCut ((n:ℝ)*x) q.1.val:ℝ)≤(1+|x|)*n := by
    have h1 := neg_le_abs x
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    nlinarith
  have hk : q.2.1≤(D.pole q.1.val).head r+D.crossingCut ((n:ℝ)*x) q.1.val := by
    have hm := (Finset.mem_product.mp (Finset.mem_sigma.mp hq).2).1
    simp only [Finset.mem_union,Finset.mem_Ico] at hm
    omega
  have hkR : (q.2.1:ℝ)≤((D.pole q.1.val).head r:ℝ)+(D.crossingCut ((n:ℝ)*x) q.1.val:ℝ) := by exact_mod_cast hk
  have hhidx := abs_le.mp (helper_index_error D ((n:ℝ)*x) q)
  have hnorm : ‖helperPoint D ((n:ℝ)*x) q‖≤(q.2.1:ℝ)+4 := by
    have he : helperPoint D ((n:ℝ)*x) q=((helperCoordinate D ((n:ℝ)*x) q:ℝ):ℂ) := by simp [helperPoint]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hhidx.1,hhidx.2,Nat.cast_nonneg (α := ℝ) q.2.1]
  nlinarith

#print axioms helper_integer_clearance
#print axioms active_helper_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped


