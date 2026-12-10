module

public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedFormulaRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowFibre
import CatalanCore.Uniform.Content.Generic.UR.LownerJointMomentsKernel
import Mathlib.Data.List.NodupEquivFin
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied

open Finset Matrix

private def armListIndex (xs : List ℕ) (hxs : xs.Nodup) : Fin xs.length ≃ xs.toFinset :=
  (List.Nodup.getEquiv xs hxs).trans (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)

private theorem armHeld_reindex {r c s t : Type*} [Fintype r] [Fintype c] [Fintype s] [Fintype t]
    (A : Matrix r c ℚ) (er : s ≃ r) (ec : t ≃ c) (V : c → ℚ) (z : ℚ) :
    lownerLambdaHeld (A.submatrix er ec) (V ∘ ec) z = lownerLambdaHeld A V z := by
  rw [lownerLambda_held_eq_rank, lownerLambda_held_eq_rank, Fintype.card_congr ec]
  have he : lownerLambda_appendRow (A.submatrix er ec) (fun i => (V ∘ ec) i - z) =
      (lownerLambda_appendRow A (fun i => V i - z)).submatrix
        (Equiv.sumCongr er (Equiv.refl Unit)) ec := by
    ext i j
    cases i <;> rfl
  rw [he, Matrix.rank_submatrix]

private theorem armSide_held (m : List (ℚ × ℚ)) (e : ℕ) (z : ℚ) :
    (⟨m, e⟩ : LownerArmSide).held z = m.length -
      if (∀ v ∈ m, v.2 = z * v.1) then 0 else 1 := by
  classical
  have he : (m.any fun (a, b) => b != z * a) = false ↔ ∀ v ∈ m, v.2 = z * v.1 := by
    simp [List.any_eq_false]
  unfold LownerArmSide.held
  by_cases h : ∀ v ∈ m, v.2 = z * v.1
  · rw [if_pos h]
    simp [he.mpr h]
  · have ht : (m.any fun (a, b) => b != z * a) = true := by
      cases hd : (m.any fun (a, b) => b != z * a)
      · exact (h (he.mp hd)).elim
      · rfl
    rw [if_neg h]
    simp [ht]

private theorem armEarly_card (digits : ℕ → LownerDigit) (early : ℕ → Bool)
    (rs cs : List ℕ) (hcs : cs.Nodup) (z : ℚ) (P : Bool) :
    let A : ArmFibreClass := ⟨rs.toFinset, cs.toFinset,
      fun r c => lownerBlockEntry digits r.val c.val,
      fun j => (digits j).value, fun j => early j = true, P⟩
    (armFibreEarlyCols A z).card = if z = 0 then lownerArmEarlyCount digits early rs cs else 0 := by
  classical
  let A : ArmFibreClass := ⟨rs.toFinset, cs.toFinset,
    fun r c => lownerBlockEntry digits r.val c.val,
    fun j => (digits j).value, fun j => early j = true, P⟩
  change (armFibreEarlyCols A z).card = _
  by_cases hz : z = 0
  · subst z
    rw [if_pos rfl]
    let good := cs.filter fun j => early j && rs.all (fun i => lownerBlockEntry digits i j == 0)
    have hImage : (armFibreEarlyCols A 0).image Subtype.val = good.toFinset := by
      ext j
      simp only [Finset.mem_image, armFibreEarlyCols_mem, List.mem_toFinset, good, List.mem_filter,
        Bool.and_eq_true, List.all_eq_true, beq_iff_eq, true_and]
      constructor
      · rintro ⟨k, ⟨he, hz⟩, rfl⟩
        exact ⟨List.mem_toFinset.mp k.property, he, fun i hi => hz ⟨i, List.mem_toFinset.mpr hi⟩⟩
      · rintro ⟨hj, he, hz⟩
        exact ⟨⟨j, List.mem_toFinset.mpr hj⟩, ⟨he, fun i => hz i.val (List.mem_toFinset.mp i.property)⟩, rfl⟩
    rw [← Finset.card_image_of_injective (armFibreEarlyCols A 0) Subtype.val_injective, hImage]
    exact List.toFinset_card_of_nodup (hcs.filter _)
  · simp [armFibreEarlyCols, hz]

private theorem armTransposeEarly {r c : Finset ℕ} (A : Matrix r c ℚ)
    (V : ℕ → ℚ) (E : ℕ → Prop) (z : ℚ) (P : Bool) :
    armFibreEarlyRows ⟨r, c, A, V, E, P⟩ z = armFibreEarlyCols ⟨c, r, A.transpose, V, E, P⟩ z := by
  ext i
  rw [armFibreEarlyRows_mem, armFibreEarlyCols_mem]
  rfl

private theorem armRestricted_transpose {r c : Finset ℕ} (A : Matrix r c ℚ)
    (V : ℕ → ℚ) (E : ℕ → Prop) (z : ℚ) (P : Bool) :
    armFibreRestrictedCount ⟨c, r, A.transpose, V, E, P⟩ z =
      armFibreRestrictedCount ⟨r, c, A, V, E, P⟩ z := by
  unfold armFibreRestrictedCount
  dsimp only
  rw [transpose_transpose, ← armTransposeEarly A V E z P, armTransposeEarly A.transpose V E z P]
  simp only [transpose_transpose, Nat.sub_sub]
  ac_rfl

/-- On the mass line the held dimension depends only on the first coordinates of the moments:
the kernel dimension minus one if some basis vector carries mass. -/
private theorem armKernel_heldInf {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (C : Fin n → ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] A.mulVecLin.ker) :
    lownerLambdaHeld A (fun _ => 1) 0 =
      (lownerJointKernelMoments A (fun j => (1, C j)) e).length -
        if (lownerJointKernelMoments A (fun j => (1, C j)) e).any (fun (a, _) => a != 0)
        then 1 else 0 := by
  classical
  have h := lownerJointKernelMoments_held A (fun _ => 1) e 0
  rw [h, lownerJointKernelMoments_length, lownerJointKernelMoments_length]
  have hiff : (∀ t ∈ lownerJointKernelMoments A (fun j => (1, (fun _ : Fin n => (1 : ℚ)) j)) e,
      t.2 = 0 * t.1) ↔
      ¬ ((lownerJointKernelMoments A (fun j => (1, C j)) e).any (fun (a, _) => a != 0) = true) := by
    unfold lownerJointKernelMoments
    simp [List.any_eq_true, List.mem_ofFn]
  by_cases h2 : (lownerJointKernelMoments A (fun j => (1, C j)) e).any (fun (a, _) => a != 0) = true
  · have h3 : ¬ (∀ t ∈ lownerJointKernelMoments A (fun j => (1, (fun _ : Fin n => (1 : ℚ)) j)) e,
        t.2 = 0 * t.1) := fun hh => (hiff.mp hh) h2
    rw [if_neg h3, if_pos h2]
  · have h3 := hiff.mpr h2
    rw [if_pos h3, if_neg h2]

/-- Both sides of the joint fast reader recover the held count on the mass line. -/
private theorem armJointMoments_heldInf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (R : Fin m → ℚ) (C : Fin n → ℚ) :
    let M := lownerJointMoments (lownerJointFrameOfMatrix A (fun i => (1, R i)) (fun j => (1, C j)))
    (lownerLambdaHeld A (fun _ => 1) 0 = M.1.length -
      if M.1.any (fun (a, _) => a != 0) then 1 else 0) ∧
    (lownerLambdaHeld A.transpose (fun _ => 1) 0 = M.2.length -
      if M.2.any (fun (a, _) => a != 0) then 1 else 0) := by
  classical
  obtain ⟨dc, dr, ec, er, he⟩ :=
    lownerJointMoments_kernel A (fun i => (1, R i)) (fun j => (1, C j))
  dsimp only
  rw [he]
  exact ⟨armKernel_heldInf A C ec, armKernel_heldInf A.transpose R er⟩

/-- One actual counted layer records the sum of the two parity-oriented
determinant multiplicities on the actual occupied period lists. -/
theorem armCountedLayerWeight_fibres (a : LownerArmClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (level : ArmCountedLevel)
    (hBounds : (armCountedWindowBounds i w).lower ≤ (armCountedWindowBounds i w).upper) :
    armCountedLayerWeight level (armCountedWindowCount i w a.periods
      (a.heads.map LownerArmHead.label) a.prefixes) =
      armFibreCandidateCount (armCountedWindowFibre a i w 0) level +
      armFibreCandidateCount (armCountedWindowFibre a i w 1) level := by
  classical
  let B := armCountedWindowBounds i w
  let rs := B.labels 0
  let cs := B.labels 1
  let D := armCountedWindowDigit i w a.periods a.prefixes
  let E := armCountedWindowEarly i w (a.heads.map LownerArmHead.label)
  let V (j : ℕ) := (D j).value
  let A : Matrix rs.toFinset cs.toFinset ℚ := fun r c => lownerBlockEntry D r.val c.val
  let er := armListIndex rs (armCounted_labels_nodup B 0)
  let ec := armListIndex cs (armCounted_labels_nodup B 1)
  let T := A.submatrix er ec
  let R := V ∘ Subtype.val ∘ er
  let C := V ∘ Subtype.val ∘ ec
  have hF : lownerJointFrameOfMatrix T (fun r => (1, R r)) (fun c => (1, C c)) =
      ⟨cs.map fun j => (1, V j), rs.map fun j => ⟨(1, V j), cs.map (lownerBlockEntry D j)⟩⟩ := by
    unfold lownerJointFrameOfMatrix
    congr 1
    · exact List.ofFn_getElem_eq_map cs (fun j => (1, V j))
    · rw [← List.ofFn_getElem_eq_map rs (fun j => (⟨(1, V j), cs.map (lownerBlockEntry D j)⟩ : LownerJointRow ℚ))]
      congr 1
      funext j
      congr 1
      exact List.ofFn_getElem_eq_map cs (lownerBlockEntry D (rs.get j))
  have hSwap : armCountedWindowFibre a i w 1 = ⟨cs.toFinset, rs.toFinset, A.transpose, V,
      fun j => E j = true, lownerArmPaired a.prefixes⟩ := by
    change (⟨cs.toFinset, rs.toFinset, _, V, fun j => E j = true, lownerArmPaired a.prefixes⟩ : ArmFibreClass) = _
    congr 1
    ext r c
    exact (lownerBlockEntry_swap D r.val c.val).symm
  rw [hSwap]
  rw [armCountedWindow_count_eq _ _ _ _ _ hBounds]
  change armCountedLayerWeight level ⟨w.weight, ⟨_, lownerArmEarlyCount D E rs cs⟩,
    ⟨_, lownerArmEarlyCount D E cs rs⟩, lownerArmPaired a.prefixes⟩ =
    armFibreCandidateCount ⟨rs.toFinset, cs.toFinset, A, V, fun j => E j = true, lownerArmPaired a.prefixes⟩ level +
    armFibreCandidateCount ⟨cs.toFinset, rs.toFinset, A.transpose, V, fun j => E j = true, lownerArmPaired a.prefixes⟩ level
  rw [← hF]
  cases level with
  | first =>
    have h := (lownerJointMoments_kernel T (fun r => (1, R r)) (fun c => (1, C c))).lengths
    simp only [armCountedLayerWeight, armFibreCandidateCount, h.1, h.2]
    exact congrArg₂ (· + ·) (lownerJointKernelReindex A er ec).finrank_eq
      (lownerJointKernelReindex A.transpose ec er).finrank_eq
  | infinity =>
    have h := armJointMoments_heldInf T R C
    dsimp only at h
    have hC : lownerLambdaHeld T (fun _ => 1) 0 =
        lownerLambdaHeld A (fun _ => 1) 0 :=
      armHeld_reindex A er ec (fun _ => 1) 0
    have hR : lownerLambdaHeld T.transpose (fun _ => 1) 0 =
        lownerLambdaHeld A.transpose (fun _ => 1) 0 :=
      armHeld_reindex A.transpose ec er (fun _ => 1) 0
    rw [hC, hR] at h
    have e1 := armFibreRestrictedCount_infinity
      (⟨rs.toFinset, cs.toFinset, A, V, fun j => E j = true, lownerArmPaired a.prefixes⟩ : ArmFibreClass)
    have e2 := armFibreRestrictedCount_infinity
      (⟨cs.toFinset, rs.toFinset, A.transpose, V, fun j => E j = true, lownerArmPaired a.prefixes⟩ : ArmFibreClass)
    simp only [armCountedLayerWeight, LownerArmWindowCount.restrictedInf, LownerArmSide.heldInf,
      armFibreCandidateCount]
    rw [e1, e2, ← h.1, ← h.2]
    change 2 * (if lownerArmPaired a.prefixes = true then
        lownerLambdaHeld A (fun _ => 1) 0 + lownerLambdaHeld A.transpose (fun _ => 1) 0
        else max (lownerLambdaHeld A (fun _ => 1) 0) (lownerLambdaHeld A.transpose (fun _ => 1) 0)) =
      (if lownerArmPaired a.prefixes = true then
        lownerLambdaHeld A (fun _ => 1) 0 + lownerLambdaHeld A.transpose (fun _ => 1) 0
        else max (lownerLambdaHeld A (fun _ => 1) 0) (lownerLambdaHeld A.transpose (fun _ => 1) 0)) +
      (if lownerArmPaired a.prefixes = true then
        lownerLambdaHeld A.transpose (fun _ => 1) 0 + lownerLambdaHeld A (fun _ => 1) 0
        else max (lownerLambdaHeld A.transpose (fun _ => 1) 0) (lownerLambdaHeld A (fun _ => 1) 0))
    generalize lownerLambdaHeld A (fun _ => 1) 0 = x
    generalize lownerLambdaHeld A.transpose (fun _ => 1) 0 = y
    split_ifs <;> omega
  | finite z =>
    have h := lownerJointMoments_held T R C z
    dsimp only at h
    have hC : lownerLambdaHeld T C z = lownerLambdaHeld A (V ∘ Subtype.val) z :=
      armHeld_reindex A er ec (V ∘ Subtype.val) z
    have hR : lownerLambdaHeld T.transpose R z = lownerLambdaHeld A.transpose (V ∘ Subtype.val) z :=
      armHeld_reindex A.transpose ec er (V ∘ Subtype.val) z
    rw [hC, hR] at h
    have hEarlyC := armEarly_card D E rs cs (armCounted_labels_nodup B 1) z (lownerArmPaired a.prefixes)
    have hEarlyR := armEarly_card D E cs rs (armCounted_labels_nodup B 0) z (lownerArmPaired a.prefixes)
    change (armFibreEarlyCols ⟨rs.toFinset, cs.toFinset, A, V, fun j => E j = true, lownerArmPaired a.prefixes⟩ z).card = _ at hEarlyC
    have hEntries : (fun (r : cs.toFinset) (c : rs.toFinset) => lownerBlockEntry D r.val c.val) =
        A.transpose := by
      ext r c
      exact (lownerBlockEntry_swap D r.val c.val).symm
    have hRows : (armFibreEarlyRows ⟨rs.toFinset, cs.toFinset, A, V, fun j => E j = true, lownerArmPaired a.prefixes⟩ z).card =
        if z = 0 then lownerArmEarlyCount D E cs rs else 0 := by
      rw [armTransposeEarly A V (fun j => E j = true) z (lownerArmPaired a.prefixes), ← hEntries]
      exact hEarlyR
    simp only [armCountedLayerWeight, LownerArmWindowCount.restricted, armSide_held,
      armFibreCandidateCount]
    rw [armRestricted_transpose A V (fun j => E j = true) z (lownerArmPaired a.prefixes)]
    simp only [armFibreRestrictedCount, h.1, h.2, hEarlyC, hRows, Nat.sub_sub, two_mul]
    have hEarly : (if z = 0 then lownerArmEarlyCount D E rs cs + lownerArmEarlyCount D E cs rs else 0) =
        (if z = 0 then lownerArmEarlyCount D E rs cs else 0) +
          (if z = 0 then lownerArmEarlyCount D E cs rs else 0) := by
      split_ifs <;> simp
    rw [hEarly]

#print axioms armCountedLayerWeight_fibres

end CatalanCore.Uniform.Content.Generic.UR
