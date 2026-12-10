module
public import CatalanCore.Uniform.Decay.Machine.Lowner.CosetMembership
public import CatalanCore.Uniform.Decay.Machine.Lowner.RoundingCount
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

noncomputable def helperCosetAt (D : ClassDRationalDesign) (h : Helper D) : Coset :=
  { offset := helperOffset D h,
    support := [(.place (1 + h.1.val), .place (1 + D.poleCount + h.1.val))],
    jetOrd := 0, fugacity := 1, atomField := atomField D, step := 1 }

noncomputable def helperSlot (D : ClassDRationalDesign) (h : Helper D) : ℕ :=
  (Fintype.equivFin (Helper D) h).val

noncomputable def helperSite (D : ClassDRationalDesign) (x : ℝ) (n : ℕ) (q : (GroupedResidueLabel D)) : Site :=
  ((helperCoordinate D ((n : ℝ) * x) q / n : ℚ), helperSlot D (groupedResidueHelper D q), 0)

theorem site_mem_of_coset (E : EP) (pt : ℕ → ℝ) (n : ℕ) (k : Fin E.nSp)
    (c : Fin (E.species k).cosets.length) {y : ℚ} (hy : y ∈ ((E.species k).cosets.get c).sites pt n) :
    (((y : ℂ), c.val, 0) : Site) ∈ E.sites pt n k := by
  classical
  unfold EP.sites
  apply Finset.mem_biUnion.mpr
  refine ⟨c, by simp, Finset.mem_image.mpr ⟨y, hy, ?_⟩⟩
  norm_cast

theorem helperSlot_lt (D : ClassDRationalDesign) (k : Fin (ep D).nSp) (h : Helper D) :
    helperSlot D h < ((ep D).species k).cosets.length := by
  simp only [ep, List.length_append, helperCosets, List.length_ofFn]
  exact (Fintype.equivFin (Helper D) h).isLt.trans_le (Nat.le_add_right _ _)

theorem helperCoset_get (D : ClassDRationalDesign) (k : Fin (ep D).nSp) (h : Helper D) :
    ((ep D).species k).cosets.get ⟨helperSlot D h, helperSlot_lt D k h⟩ = helperCosetAt D h := by
  have hlt : helperSlot D h < (helperCosets D).length := by
    simpa [helperCosets, helperSlot] using (Fintype.equivFin (Helper D) h).isLt
  simp only [ep, List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  simp [helperCosets, helperSlot, helperCosetAt]

end CatalanCore.Uniform.Decay.Machine.Lowner


