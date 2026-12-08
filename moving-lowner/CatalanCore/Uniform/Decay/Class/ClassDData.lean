module

public import CatalanCore.Uniform.Support.SeqFamily
public import Mathlib.Data.Complex.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class

open Filter
open CatalanCore.Uniform.Support

/-- The rationally recentered pencil and the native index of a class-D design. -/
structure ClassDDesign where
  centre : ℝ
  stride : ℕ
  stride_pos : 0 < stride
  geometry : NodeFamily
  value : ℕ → ℕ → ℚ
  diagonal : ℕ → ℕ → ℚ
  depth : ℕ → ℕ
  depthBound : ℕ
  depth_le : ∀ᶠ r : ℕ in atTop, depth r ≤ depthBound

namespace ClassDDesign

/-- The full and paired-deleted members of the same recentered pencil. -/
noncomputable def familyOf (D : ClassDDesign) : PolyFamily where
  const := D.centre
  ι := D.geometry.Index
  deg := fun i => i.2.card
  Adm := fun i => (D.geometry i.1).C.card - i.2.card ≤ D.depth i.1
  Q := fun i => SeqFamily.poly (D.value i.1) (D.diagonal i.1) D.geometry i

/-- The common rank in physical units for both full and deleted members. -/
def nativeScale (D : ClassDDesign) (i : D.familyOf.ι) : ℕ :=
  D.stride * i.1

/-- Naturals that remain in the common block of this family member. -/
def common (D : ClassDDesign) (i : D.familyOf.ι) : Finset ℕ :=
  i.2.image Subtype.val

theorem common_subset (D : ClassDDesign) (i : D.familyOf.ι) :
    D.common i ⊆ (D.geometry i.1).C := by
  intro j hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
  exact k.2

theorem card_common (D : ClassDDesign) (i : D.familyOf.ι) :
    (D.common i).card = i.2.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

/-- The bounded initial deletion, before a displacement coefficient chooses
any additional probe labels. -/
def deleted (D : ClassDDesign) (i : D.familyOf.ι) : Finset ℕ :=
  (D.geometry i.1).C \ D.common i

def rows (D : ClassDDesign) (i : D.familyOf.ι) : Finset ℕ :=
  D.common i ∪ (D.geometry i.1).X'

def cols (D : ClassDDesign) (i : D.familyOf.ι) : Finset ℕ :=
  D.common i ∪ (D.geometry i.1).Y'

theorem rows_eq_sdiff (D : ClassDDesign) (i : D.familyOf.ι) :
    D.rows i = (D.geometry i.1).rows \ D.deleted i := by
  unfold rows CatalanCore.Rect.Geometry.rows deleted
  have h := D.common_subset i
  have hdisj := Finset.disjoint_left.mp (D.geometry i.1).disjCX
  ext j
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hj | hj)
    · exact ⟨Or.inl (h hj), fun hn => hn.2 hj⟩
    · exact ⟨Or.inr hj, fun hn => hdisj hn.1 hj⟩
  · rintro ⟨hj | hj, hn⟩
    · exact Or.inl (of_not_not fun hnot => hn ⟨hj, hnot⟩)
    · exact Or.inr hj

theorem cols_eq_sdiff (D : ClassDDesign) (i : D.familyOf.ι) :
    D.cols i = (D.geometry i.1).cols \ D.deleted i := by
  unfold cols CatalanCore.Rect.Geometry.cols deleted
  have h := D.common_subset i
  have hdisj := Finset.disjoint_left.mp (D.geometry i.1).disjCY
  ext j
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hj | hj)
    · exact ⟨Or.inl (h hj), fun hn => hn.2 hj⟩
    · exact ⟨Or.inr hj, fun hn => hdisj hn.1 hj⟩
  · rintro ⟨hj | hj, hn⟩
    · exact Or.inl (of_not_not fun hnot => hn ⟨hj, hnot⟩)
    · exact Or.inr hj

theorem deleted_card_le (D : ClassDDesign) (i : D.familyOf.ι) (hi : D.familyOf.Adm i) :
    (D.deleted i).card ≤ D.depth i.1 := by
  rw [deleted, Finset.card_sdiff_of_subset (D.common_subset i), D.card_common]
  exact hi

def commonLabel (D : ClassDDesign) (i : D.familyOf.ι) (j : i.2) : ℕ := j.1.1

theorem commonLabel_injective (D : ClassDDesign) (i : D.familyOf.ι) :
    Function.Injective (D.commonLabel i) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- Nodes selected as probes for this displacement coefficient. -/
def probeNodes (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) : Finset ℕ :=
  ((Finset.univ : Finset i.2) \ T).image (D.commonLabel i)

/-- Common nodes remaining in the ordinary part of the coefficient. -/
def retainedNodes (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) : Finset ℕ :=
  T.image (D.commonLabel i)

theorem image_commonLabel (D : ClassDDesign) (i : D.familyOf.ι) :
    Finset.univ.image (D.commonLabel i) = D.common i := by
  ext j
  simp only [common, Finset.mem_image, Finset.mem_univ, true_and, commonLabel]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem probeNodes_card (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    (D.probeNodes i T).card = i.2.card - T.card := by
  rw [probeNodes, Finset.card_image_of_injective _ (D.commonLabel_injective i),
    Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_coe]

theorem retainedNodes_card (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    (D.retainedNodes i T).card = T.card :=
  Finset.card_image_of_injective _ (D.commonLabel_injective i)

theorem probeNodes_eq_sdiff (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    D.probeNodes i T = D.common i \ D.retainedNodes i T := by
  rw [probeNodes, Finset.image_sdiff _ _ (D.commonLabel_injective i), D.image_commonLabel, retainedNodes]

theorem retainedNodes_subset (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    D.retainedNodes i T ⊆ D.common i := by
  rw [← D.image_commonLabel i]
  exact Finset.image_subset_image (Finset.subset_univ T)

theorem common_sdiff_probeNodes (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    D.common i \ D.probeNodes i T = D.retainedNodes i T := by
  rw [D.probeNodes_eq_sdiff]
  exact Finset.sdiff_sdiff_eq_self (D.retainedNodes_subset i T)

theorem rows_sdiff_probeNodes (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    D.rows i \ D.probeNodes i T = D.retainedNodes i T ∪ (D.geometry i.1).X' := by
  unfold rows
  rw [Finset.union_sdiff_distrib, D.common_sdiff_probeNodes]
  have hd : Disjoint (D.geometry i.1).X' (D.probeNodes i T) :=
    (D.geometry i.1).disjCX.symm.mono_right (fun j hj =>
      D.common_subset i (by rw [D.probeNodes_eq_sdiff] at hj; exact (Finset.mem_sdiff.mp hj).1))
  rw [Finset.sdiff_eq_self_iff_disjoint.mpr hd]

theorem cols_sdiff_probeNodes (D : ClassDDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    D.cols i \ D.probeNodes i T = D.retainedNodes i T ∪ (D.geometry i.1).Y' := by
  unfold cols
  rw [Finset.union_sdiff_distrib, D.common_sdiff_probeNodes]
  have hd : Disjoint (D.geometry i.1).Y' (D.probeNodes i T) :=
    (D.geometry i.1).disjCY.symm.mono_right (fun j hj =>
      D.common_subset i (by rw [D.probeNodes_eq_sdiff] at hj; exact (Finset.mem_sdiff.mp hj).1))
  rw [Finset.sdiff_eq_self_iff_disjoint.mpr hd]

/-- The central minor retains T within the common block of the member i. -/
noncomputable def centralMinor (D : ClassDDesign) (i : D.geometry.Index)
    (T : Finset i.2) : ℂ :=
  (seqFullN (D.value i.1) (D.diagonal i.1)
    (fun a : T => (((a.1 : i.2).1 : (D.geometry i.1).C) : ℕ))
    (D.geometry i.1).xs (D.geometry i.1).ys (D.centre : ℂ)).det

end ClassDDesign
end CatalanCore.Uniform.Decay.Class
