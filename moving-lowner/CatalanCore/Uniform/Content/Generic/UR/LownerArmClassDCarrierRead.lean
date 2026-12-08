module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDMeasure

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.ClassD

open Finset Polynomial
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Support
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

private theorem strictMono_fin_append {a b : ℕ} {f : Fin a → ℤ} {g : Fin b → ℤ}
    (hf : StrictMono f) (hg : StrictMono g) (hfg : ∀ i j, f i < g j) :
    StrictMono (Sum.elim f g ∘ (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)).symm) := by
  intro x y hxy
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective x
  · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective y
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left] at hxy
      exact hf (show i.val < j.val from hxy)
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using hfg i j
  · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective y
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left] at hxy
      have hv : a + i.val < j.val := hxy
      omega
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      apply hg
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right] at hxy
      have hv : a + i.val < a + j.val := hxy
      exact Nat.lt_of_add_lt_add_left hv

variable (C : ClassDDesign)
variable (hCommon : ∀ j, (C.geometry j).C = Finset.range (C.stride * j))

include hCommon in
private theorem retained_nodes (i : C.familyOf.ι) :
    C.common i = Finset.range (C.stride * i.1) \ C.deleted i := by
  rw [← hCommon i.1]
  have hSub := C.common_subset i
  ext j
  by_cases h : j ∈ C.common i
  · have hC := hSub h
    simp [ClassDDesign.deleted, h, hC]
  · simp [ClassDDesign.deleted, h]

include hCommon in
private theorem cell_core (i : C.familyOf.ι) (I : List ℕ)
    (hI : I.toFinset = C.deleted i) :
    coreSet (C.stride * i.1) I =
      (C.common i).image (fun t : ℕ => (t : ℤ)) := by
  unfold coreSet
  congr 1
  rw [retained_nodes C hCommon i, ← hI]
  ext t
  simp

private noncomputable def retainedOrder (i : C.familyOf.ι) : Fin i.2.card ≃o i.2 :=
  i.2.orderIsoOfFin rfl

private noncomputable def retainedInt (i : C.familyOf.ι) (j : Fin i.2.card) : ℤ :=
  ((retainedOrder C i j).1.1 : ℕ)

private theorem retainedInt_mem (i : C.familyOf.ι) (j : Fin i.2.card) :
    retainedInt C i j ∈ (C.common i).image (fun t : ℕ => (t : ℤ)) := by
  apply Finset.mem_image.mpr
  refine ⟨(retainedOrder C i j).1.1, ?_, rfl⟩
  exact Finset.mem_image.mpr ⟨(retainedOrder C i j).1, (retainedOrder C i j).2, rfl⟩

include hCommon in
private theorem retainedInt_lt (i : C.familyOf.ι) (j : Fin i.2.card) :
    retainedInt C i j < (C.stride * i.1 : ℕ) := by
  have hC (v : ℕ) : v ∈ (C.geometry i.1).C ↔ v < C.stride * i.1 := by
    rw [hCommon, Finset.mem_range]
  have h := (hC _).mp (retainedOrder C i j).1.2
  unfold retainedInt
  exact_mod_cast h

private noncomputable def cellLabel (i : C.familyOf.ι) (offset : ℕ)
    (t : Fin (i.2.card + (C.geometry i.1).k)) : ℤ :=
  Sum.elim (retainedInt C i) (fun j : Fin (C.geometry i.1).k =>
    ((C.stride * i.1 + 2 * j.val + offset : ℕ) : ℤ)) (finSumFinEquiv.symm t)

include hCommon in
private theorem cellLabel_strict (i : C.familyOf.ι) (offset : ℕ) : StrictMono (cellLabel C i offset) := by
  apply strictMono_fin_append
  · intro a b hab
    have h := (retainedOrder C i).strictMono hab
    change (retainedOrder C i a).1.1 < (retainedOrder C i b).1.1 at h
    unfold retainedInt
    exact_mod_cast h
  · intro a b hab
    change a.val < b.val at hab
    change ((C.stride * i.1 + 2 * a.val + offset : ℕ) : ℤ) <
      ((C.stride * i.1 + 2 * b.val + offset : ℕ) : ℤ)
    exact_mod_cast (by omega : C.stride * i.1 + 2 * a.val + offset <
      C.stride * i.1 + 2 * b.val + offset)
  · intro a b
    have h := retainedInt_lt C hCommon i a
    have h' : ((C.stride * i.1 : ℕ) : ℤ) ≤ ((C.stride * i.1 + 2 * b.val + offset : ℕ) : ℤ) := by
      exact_mod_cast (by omega : C.stride * i.1 ≤ C.stride * i.1 + 2 * b.val + offset)
    exact h.trans_le h'

include hCommon in
private theorem cell_layout (i : C.familyOf.ι) (I : List ℕ)
    (hI : I.toFinset = C.deleted i) :
    let r := C.stride * i.1
    let k := (C.geometry i.1).k
    ∃ hr : (rowSet r k I).card = i.2.card + k,
      ∃ hc : (colSet r k I).card = i.2.card + k,
      ⇑((rowSet r k I).orderEmbOfFin hr) = cellLabel C i 0 ∧
        ⇑((colSet r k I).orderEmbOfFin hc) = cellLabel C i 1 := by
  let r := C.stride * i.1
  let k := (C.geometry i.1).k
  have hcore : (coreSet r I).card = i.2.card := by
    rw [cell_core C hCommon i I hI, Finset.card_image_of_injective _ Nat.cast_injective]
    exact C.card_common i
  have hr : (rowSet r k I).card = i.2.card + k := (rowSet_card r k I).trans (by rw [hcore])
  have hc : (colSet r k I).card = i.2.card + k := (colSet_card r k I).trans (by rw [hcore])
  refine ⟨hr, hc, (Finset.orderEmbOfFin_unique hr ?_ (cellLabel_strict C hCommon i 0)).symm,
    (Finset.orderEmbOfFin_unique hc ?_ (cellLabel_strict C hCommon i 1)).symm⟩
  · intro t
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective t
    · apply Finset.mem_union_left
      simp only [cellLabel, Equiv.symm_apply_apply, Sum.elim_inl]
      rw [cell_core C hCommon i I hI]
      exact retainedInt_mem C i j
    · apply Finset.mem_union_right
      simp only [cellLabel, Equiv.symm_apply_apply, Sum.elim_inr]
      apply Finset.mem_image.mpr
      exact ⟨j.val, Finset.mem_range.mpr j.2, by dsimp [r]⟩
  · intro t
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective t
    · apply Finset.mem_union_left
      simp only [cellLabel, Equiv.symm_apply_apply, Sum.elim_inl]
      rw [cell_core C hCommon i I hI]
      exact retainedInt_mem C i j
    · apply Finset.mem_union_right
      simp only [cellLabel, Equiv.symm_apply_apply, Sum.elim_inr]
      apply Finset.mem_image.mpr
      exact ⟨j.val, Finset.mem_range.mpr j.2, by unfold r; push_cast; ring⟩

include hCommon in
private theorem cell_det (i : C.familyOf.ι) (I : List ℕ)
    (hI : I.toFinset = C.deleted i) (D : RatData ℚ) (offset x : ℚ)
    (hPrefix : ∀ t : ℕ, D.f t = C.value i.1 t)
    (hDiagonal : ∀ t : ℕ, -offset + D.dsum t = -C.diagonal i.1 t)
    (hxs : ∀ j : Fin (C.geometry i.1).k, (C.geometry i.1).xs j = C.stride * i.1 + 2 * j.val)
    (hys : ∀ j : Fin (C.geometry i.1).k, (C.geometry i.1).ys j = C.stride * i.1 + 2 * j.val + 1) :
    let r := C.stride * i.1
    let G := C.geometry i.1
    (frameOfCell D (x - offset) r G.k I).lowner.det =
      (seqFullN (C.value i.1) (C.diagonal i.1)
        (fun c : i.2 => ((c.1 : G.C) : ℕ)) G.xs G.ys x).det := by
  classical
  let r := C.stride * i.1
  let G := C.geometry i.1
  let c (u : i.2) : ℕ := (u.1 : G.C)
  let rows : i.2 ⊕ Fin G.k → ℕ := Sum.elim c G.xs
  let cols : i.2 ⊕ Fin G.k → ℕ := Sum.elim c G.ys
  let x₀ : ℚ := x - offset
  let F : CauchyFrame ℚ := frameOfCell D x₀ r G.k I
  obtain ⟨hr, hc, hrow, hcol⟩ := cell_layout C hCommon i I hI
  let e₀ : i.2 ⊕ Fin G.k ≃ Fin (i.2.card + G.k) :=
    (Equiv.sumCongr (retainedOrder C i).symm.toEquiv (Equiv.refl (Fin G.k))).trans finSumFinEquiv
  let e : i.2 ⊕ Fin G.k ≃ Fin F.n := e₀.trans (finCongr hr.symm)
  have hSplit (a : i.2 ⊕ Fin G.k) :
      finSumFinEquiv.symm (e₀ a) =
        Equiv.sumCongr (retainedOrder C i).symm.toEquiv (Equiv.refl (Fin G.k)) a :=
    finSumFinEquiv.symm_apply_apply _
  have hx (a : i.2 ⊕ Fin G.k) : F.xs (e a) = (rows a : ℤ) := by
    have he : F.xs (e a) = (rowSet r G.k I).orderEmbOfFin hr (e₀ a) := by
      simp only [F, frameOfCell, CauchyFrame.ofRat, Finset.orderEmbOfFin_apply]
      rfl
    rw [he, congrFun hrow (e₀ a)]
    rcases a with a | a
    · simp [rows, c, cellLabel, retainedInt, hSplit]
    · simp [rows, cellLabel, hxs, G, hSplit]
  have hy (a : i.2 ⊕ Fin G.k) : F.ys (e a) = (cols a : ℤ) := by
    have he : F.ys (e a) = (colSet r G.k I).orderEmbOfFin hc (e₀ a) := by
      simp only [F, frameOfCell, CauchyFrame.ofRat, Finset.orderEmbOfFin_apply]
      rfl
    rw [he, congrFun hcol (e₀ a)]
    rcases a with a | a
    · simp [cols, c, cellLabel, retainedInt, hSplit]
    · simp [cols, cellLabel, hys, G, hSplit]
  have hf (t : ℕ) : F.f (t : ℤ) = C.value i.1 t :=
    (frameOfCell_f D x₀ r G.k I t).trans (hPrefix t)
  have hd (t : ℕ) : F.d (t : ℤ) = x - C.diagonal i.1 t := by
    rw [frameOfCell_d, mul_one, sub_zero]
    have h := hDiagonal t
    change -offset + ∑ k ∈ Finset.range t, D.dr (k : ℚ) = _ at h
    unfold x₀
    linarith only [h]
  have hL (a b : i.2 ⊕ Fin G.k) :
      F.lowner (e a) (e b) =
        lw (C.value i.1) (C.diagonal i.1) (rows a) (cols b) +
          (if rows a = cols b then x else 0) := by
    by_cases he : rows a = cols b
    · have he' : F.xs (e a) = F.ys (e b) := by rw [hx, hy, he]
      rw [F.lowner_apply_diag _ _ he', hx, hd, lw, ite_eq_left he, ite_eq_left he]
      ring
    · have he' : F.xs (e a) ≠ F.ys (e b) := by
        rw [hx, hy]
        exact_mod_cast he
      rw [F.lowner_apply_ne _ _ he', hx, hy, hf, hf, lw, ite_eq_right he, ite_eq_right he, add_zero]
      push_cast
      ring
  have hc_lt (a : i.2) : c a < r := by
    have h (n : ℕ) : n ∈ G.C ↔ n < r := by rw [show G.C = Finset.range r from hCommon i.1, Finset.mem_range]
    exact (h _).mp a.1.2
  have hc_inj : Function.Injective c := fun a b hab => Subtype.ext (Subtype.ext hab)
  have hM : F.lowner.submatrix e e =
      seqFullN (C.value i.1) (C.diagonal i.1) c G.xs G.ys x := by
    ext a b
    rw [Matrix.submatrix_apply, hL]
    rcases a with a | a <;> rcases b with b | b
    · have h : (c a = c b) ↔ a = b := hc_inj.eq_iff
      simp [rows, cols, h, seqFullN, CatalanCore.Rect.Blk, Matrix.one_apply]
    · have h : c a ≠ G.ys b := by rw [hys]; have := hc_lt a; omega
      simp [rows, cols, h, seqFullN, CatalanCore.Rect.Blk]
    · have h : G.xs a ≠ c b := by rw [hxs]; have := hc_lt b; omega
      simp [rows, cols, h, seqFullN, CatalanCore.Rect.Blk]
    · have h : G.xs a ≠ G.ys b := by rw [hxs, hys]; omega
      simp [rows, cols, h, seqFullN, CatalanCore.Rect.Blk]
  change F.lowner.det = _
  rw [← Matrix.det_submatrix_equiv_self e F.lowner, hM]


include hCommon in
/-- The native read of a recentered rational carrier on its alternating
geometry, for any retained set of common nodes. -/
theorem classD_arm_polynomial_eq (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (i : C.familyOf.ι)
    (hk : (C.geometry i.1).k = armModeSuffixAt M (C.nativeScale i))
    (hxs : ∀ j : Fin (C.geometry i.1).k, (C.geometry i.1).xs j = C.nativeScale i + 2 * j.val)
    (hys : ∀ j : Fin (C.geometry i.1).k, (C.geometry i.1).ys j = C.nativeScale i + 2 * j.val + 1)
    (hPrefix : ∀ t : ℕ,
      (RatData.ofTerms (armModeTermsAt D M (C.nativeScale i)) : RatData ℚ).f t = C.value i.1 t)
    (hDiagonal : ∀ t : ℕ,
      -armModeOffsetAt D M (C.nativeScale i) +
        (RatData.ofTerms (armModeTermsAt D M (C.nativeScale i)) : RatData ℚ).dsum t =
          -C.diagonal i.1 t) :
    C.familyOf.Q i = armMemberPolynomial D M (C.nativeScale i) (C.deleted i).toList := by
  apply Polynomial.funext
  intro x
  have hQ := SeqFamily.evalQ_poly (C.value i.1) (C.diagonal i.1) C.centre
    C.geometry (C.depth i.1) i x
  change (C.familyOf.Q i).eval x = _ at hQ
  rw [hQ]
  change _ = Polynomial.aeval x (armMemberPolynomial D M (C.nativeScale i) (C.deleted i).toList)
  rw [arm_member_polynomial_eval]
  unfold armNativeFrame
  rw [← hk]
  exact (cell_det C hCommon i (C.deleted i).toList (Finset.toList_toFinset _)
    _ _ x hPrefix hDiagonal hxs hys).symm

#print axioms classD_arm_polynomial_eq

end CatalanCore.Uniform.ClassD
