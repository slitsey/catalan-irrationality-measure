module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Opening
public import CatalanCore.Uniform.Decay.Machine.Lowner.ProbeGas
public import CatalanCore.Uniform.Decay.Machine.Lowner.RegularMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperCount
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Budget
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

theorem allHelperSites_bounded (D : ClassDRationalDesign) (x : ℝ) (hx : x<0) :
    ∃ R : ℝ,0≤R ∧ ∀ n r : ℕ,0<n → D.stride*r=n → ∀ a∈allHelperSites D r x n,
      a.1.im=0 ∧ ‖a.1‖≤R ∧ a.2.1<(helperCosets D++probeCosets D).length := by
  classical
  obtain ⟨A,hA,hbound⟩ := Pointwise.active_helper_bound D x hx
  refine ⟨A,by linarith,?_⟩
  intro n r hn hs a ha
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
  refine ⟨by simp [helperSite],?_,helperSite_valid D x n q⟩
  rw [helperSite_point,norm_div]
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  simpa using (div_le_iff₀ hnR).mpr (hbound n r hn hs q hq)

theorem interiorHelperSites_card_linear (D : ClassDRationalDesign) (x : ℝ) (hx : x<0) :
    ∃ C : ℕ,∀ n r : ℕ,0<n → D.stride*r=n → (interiorHelperSites D r x n).card≤C*n := by
  classical
  obtain ⟨C,hC⟩ := helper_labels_card_linear D x hx
  refine ⟨C,fun n r hn hs => ?_⟩
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (hC n r hn hs)

theorem opened_count_linear (D : ClassDRationalDesign) :
    ∃ K : ℕ,∀ n : ℕ,0<n → ∀ i : D.familyOf.ι,D.toClassDDesign.nativeScale i=n →
      ∀ T : Finset i.2,T.card+(D.geometry i.1).k+(D.toClassDDesign.probeNodes i T).card≤K*n := by
  classical
  obtain ⟨H,hH,hcount⟩ := Pointwise.configuration_size_bound D
  refine ⟨⌈H⌉₊,?_⟩
  intro n hn i hs T
  have hS : D.toClassDDesign.probeNodes i T ⊆ D.toClassDDesign.common i := by
    rw [D.toClassDDesign.probeNodes_eq_sdiff]
    exact Finset.sdiff_subset
  have hnodes := minorNodes_spec D i T
  have hb := hcount n hn i hs _ hS _ (minorRows D i T) hnodes.1 hnodes.2.2.1
  have hceil := mul_le_mul_of_nonneg_right (Nat.le_ceil H) (Nat.cast_nonneg (α := ℝ) n)
  exact_mod_cast hb.trans hceil

#print axioms allHelperSites_bounded
#print axioms opened_count_linear
end CatalanCore.Uniform.Decay.Machine.Lowner
