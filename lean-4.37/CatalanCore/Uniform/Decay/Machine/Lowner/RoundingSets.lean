module
public import CatalanCore.Uniform.Decay.Machine.Lowner.InteriorHelpers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

noncomputable def allHelperSites (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) (n : ℕ) : Finset Site := by
  classical
  exact (groupedResidueLabels D r ((n : ℝ)*x)).image (helperSite D x n)

noncomputable def interiorHelperSites (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) (n : ℕ) : Finset Site := by
  classical
  exact ((groupedResidueLabels D r ((n : ℝ)*x)).filter (InteriorLabel D r ((n : ℝ)*x))).image (helperSite D x n)

noncomputable def badHelperSites (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) (n : ℕ) : Finset Site := by
  classical
  exact (badLabels D r ((n : ℝ)*x)).image (helperSite D x n)

theorem allHelperSites_eq_union (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) (n : ℕ) :
    allHelperSites D r x n = interiorHelperSites D r x n ∪ badHelperSites D r x n := by
  classical
  unfold allHelperSites interiorHelperSites badHelperSites badLabels
  rw [← Finset.image_union]
  congr 1
  ext q
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

theorem badHelperSites_card (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) (n : ℕ) :
    (badHelperSites D r x n).card ≤ roundingBound D := by
  classical
  exact Finset.card_image_le.trans (badLabels_card D r ((n : ℝ)*x))

theorem interiorHelperSites_subset (D : ClassDRationalDesign) (r : ℕ) {x : ℝ} (hx : x<0)
    {n : ℕ} (hn : 0<n) (hs : D.stride*r=n) :
    interiorHelperSites D r x n ⊆ (ep D).sites (resolve D x) n 0 := by
  classical
  intro s hs'
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs'
  exact helperSite_mem D r hx hn hs q (Finset.mem_filter.mp hq).2 0

theorem helperSites_disjoint (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) {n : ℕ} (hn : 0<n) :
    Disjoint (interiorHelperSites D r x n) (badHelperSites D r x n) := by
  classical
  apply Finset.disjoint_left.mpr
  intro s hgood hbad
  obtain ⟨q,hq,hqs⟩ := Finset.mem_image.mp hgood
  obtain ⟨w,hw,hws⟩ := Finset.mem_image.mp hbad
  have hqw := helperSite_injective D x hn (hqs.trans hws.symm)
  subst w
  exact (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hq).2

end CatalanCore.Uniform.Decay.Machine.Lowner

