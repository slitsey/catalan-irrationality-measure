module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Idx

/-! # Beta B0 ⊆ family

Every index of `betaB0Idx` is admitted by the law's static admission `betaAdmit`, hence lies in
`betaFamilyIdx` (`betaB0Idx_mem_family`).  Only the type guards `2 ≤ d ≤ 8`, `σ ∈ betaPlusOrders`
are used (the type tree's own leaves).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL CatalanCore.Uniform.Content.Generic.Eval

noncomputable section

theorem betaB0Rows_nodup : betaB0Rows.Nodup := by decide

theorem betaB0Common_nodup (S : List (List BetaModelRow)) (a b : ℕ) :
    (betaB0Common S a b).Nodup :=
  betaB0Rows_nodup.filter _

theorem betaB0Wit_spec (S : List (List BetaModelRow)) (k : ℕ) {w : List BetaModelRow}
    (hw : w ∈ betaB0Wit S k) : w.length = k ∧ w.Nodup := by
  unfold betaB0Wit at hw
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hw
  have h := (List.mem_filter.mp hab).2
  simp only [betaB0MaxRange, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, (betaB0Common_nodup S _ _).sublist (List.take_sublist _ _)⟩
  rw [List.length_take]
  omega

theorem betaB0Active_nodup (cuts : List (Fin 4)) (i : Fin 5) : (betaB0Active cuts i).Nodup := by
  unfold betaB0Active
  dsimp only
  split_ifs <;> decide

theorem betaB0Diff_nodup (A : List BetaModelRow) : (betaB0Diff betaB0Rows A).Nodup :=
  betaB0Rows_nodup.filter _

/-- The pivot facts of the six plus orders. -/
theorem betaPlus_pivot : ∀ σ ∈ betaPlusOrders, ∀ m : Fin 3,
    ((σ[m.val]?.getD 0) ∈ (σ.drop m.val).toFinset ∧
      (∀ k ∈ (σ.drop m.val).toFinset, σ.idxOf (σ[m.val]?.getD 0) ≤ σ.idxOf k) ∧
      (σ.drop m.val).toFinset.card = 3 - m.val) ∧
    ((σ[m.val]?.getD 0) ∈ (σ.take (m.val + 1)).toFinset ∧
      (∀ k ∈ (σ.take (m.val + 1)).toFinset, σ.idxOf k ≤ σ.idxOf (σ[m.val]?.getD 0)) ∧
      (σ.take (m.val + 1)).toFinset.card = m.val + 1) := by
  decide

theorem betaB0_line_admit (D : BetaB0Sig) (ε : Bool) (X : List BetaModelRow) (m : ℕ) (hm : m < 3)
    (hσ : D.plusOrder ∈ betaPlusOrders) (hX : X.Nodup)
    (hc : betaCombPositiveCoordinate D.dimension ε X.length <
      betaCombPositiveCoordinate D.dimension ε ((3 - m) + X.length)) :
    betaAdmit D.spec ((BetaB0Idx.line ε X m).toIdx D.plusOrder) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := betaPlus_pivot _ hσ ⟨m, hm⟩
  have hcard : X.toFinset.card = X.length := List.toFinset_card_of_nodup hX
  refine ⟨h1, h2, ?_⟩
  simp only [BetaB0Sig.spec, h3, hcard]
  exact hc

theorem betaB0_plane_admit (D : BetaB0Sig) (ε : Bool) (X : List BetaModelRow) (m : ℕ) (hm : m < 3)
    (hσ : D.plusOrder ∈ betaPlusOrders) (hX : X.Nodup)
    (hc : betaCombNegativeCoordinate D.dimension ε X.length <
      betaCombNegativeCoordinate D.dimension ε ((m + 1) + X.length)) :
    betaAdmit D.spec ((BetaB0Idx.plane ε X m).toIdx D.plusOrder) := by
  obtain ⟨-, h1, h2, h3⟩ := betaPlus_pivot _ hσ ⟨m, hm⟩
  have hcard : X.toFinset.card = X.length := List.toFinset_card_of_nodup hX
  refine ⟨h1, h2, ?_⟩
  simp only [BetaB0Sig.spec, h3, hcard]
  exact hc


theorem betaB0Rows_length : betaB0Rows.length = 6 := rfl

theorem betaB0Act_spec (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) :
    ∀ A ∈ betaB0Act (betaB0Sig d π σ),
      A.Nodup ∧ (betaB0Diff betaB0Rows A).length + A.length = 6 := by
  intro A hA
  have key : ∀ i : Fin 5, (betaB0Active π i).Nodup ∧
      (betaB0Diff betaB0Rows (betaB0Active π i)).length + (betaB0Active π i).length = 6 := by
    intro i
    refine ⟨betaB0Active_nodup π i, ?_⟩
    unfold betaB0Active betaB0Diff betaB0Rows
    dsimp only
    split_ifs <;> decide
  simp only [betaB0Act, betaB0Sig, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact key _

theorem betaPos_unfold (d : ℕ) (ε : Bool) (a : ℕ) :
    betaCombPositiveCoordinate d ε a =
      ((a : ℤ) - (9 - ((d : ℤ) - 1 + (if ε then 1 else 0)))).toNat := rfl

theorem betaNeg_unfold (d : ℕ) (ε : Bool) (a : ℕ) :
    betaCombNegativeCoordinate d ε a =
      ((a : ℤ) - ((d : ℤ) - 1 + (if ε then 1 else 0))).toNat := rfl

theorem betaB0Sig_dimension (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) :
    (betaB0Sig d π σ).dimension = d := rfl

theorem betaB0_take_length (k : ℕ) (hk : k ≤ 6) : (betaB0Rows.take k).length = k := by
  rw [List.length_take, betaB0Rows_length]; omega

theorem betaB0_take_nodup (k : ℕ) : (betaB0Rows.take k).Nodup :=
  betaB0Rows_nodup.sublist (List.take_sublist _ _)

theorem betaB0_pure_admit (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (hd2 : 2 ≤ d)
    (hσ : σ ∈ betaPlusOrders) :
    ∀ a ∈ betaB0Pure (betaB0Sig d π σ), betaAdmit (betaB0Sig d π σ).spec (a.toIdx σ) := by
  intro a ha
  unfold betaB0Pure at ha
  dsimp only [betaB0Sig] at ha
  by_cases h4 : 4 ≤ d
  · rw [if_pos h4] at ha
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at ha
    rcases ha with ((((rfl | ⟨-, rfl⟩) | ⟨-, rfl⟩) | rfl) | ⟨-, rfl⟩) <;> exact h4
  · rw [if_neg h4] at ha
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at ha
    rcases ha with ((rfl | ⟨hc, rfl⟩) | ⟨-, rfl⟩)
    · exact betaB0_plane_admit _ _ _ _ (by norm_num) hσ (betaB0_take_nodup _)
        (by
          rw [betaB0_take_length _ (by omega)]
          simp only [betaNeg_unfold, betaB0Sig_dimension]
          simp <;> omega)
    · have hd3 : d = 3 := by simpa using (Bool.and_eq_true_iff.mp hc).2
      subst hd3
      exact betaB0_line_admit _ _ _ _ (by norm_num) hσ (betaB0_take_nodup _)
        (by
          rw [betaB0_take_length _ (by omega)]
          simp only [betaPos_unfold, betaB0Sig_dimension]
          simp <;> omega)
    · exact betaB0_plane_admit _ _ _ _ (by norm_num) hσ (betaB0_take_nodup _)
        (by
          rw [betaB0_take_length _ (by omega)]
          simp only [betaNeg_unfold, betaB0Sig_dimension]
          simp <;> omega)

theorem betaB0_fibre_admit (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (hd2 : 2 ≤ d)
    (hd8 : d ≤ 8) (hσ : σ ∈ betaPlusOrders) :
    ∀ a ∈ betaB0Fibre (betaB0Sig d π σ), betaAdmit (betaB0Sig d π σ).spec (a.toIdx σ) := by
  intro a ha
  unfold betaB0Fibre at ha
  dsimp only [betaB0Sig] at ha
  obtain ⟨A, hA, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨hnd, hlen⟩ := betaB0Act_spec d π σ A hA
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at ha
  rcases ha with ⟨h1, rfl⟩ | ⟨h2, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩
  · exact betaB0_plane_admit _ _ _ _ (by norm_num) hσ hnd
      (by simp only [betaNeg_unfold, betaB0Sig_dimension]; simp <;> omega)
  · exact betaB0_plane_admit _ _ _ _ (by norm_num) hσ hnd
      (by simp only [betaNeg_unfold, betaB0Sig_dimension]; simp <;> omega)
  · exact betaB0_line_admit _ _ _ _ (by norm_num) hσ (betaB0Diff_nodup A)
      (by simp only [betaPos_unfold, betaB0Sig_dimension]; simp <;> omega)

theorem betaB0_range_admit (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (hd2 : 2 ≤ d)
    (hd8 : d ≤ 8) (hσ : σ ∈ betaPlusOrders) :
    ∀ a ∈ betaB0Range (betaB0Sig d π σ), betaAdmit (betaB0Sig d π σ).spec (a.toIdx σ) := by
  intro a ha
  unfold betaB0Range at ha
  dsimp only [betaB0Sig] at ha
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_map] at ha
  rcases ha with ((((⟨-, w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨-, w, hw, rfl⟩) | ⟨-, w, hw, rfl⟩) |
    ⟨h4, w, hw, rfl⟩)
  · obtain ⟨hl, hnd⟩ := betaB0Wit_spec _ _ hw
    exact betaB0_line_admit _ _ _ _ (by norm_num) hσ hnd
      (by rw [hl]; simp only [betaPos_unfold, betaB0Sig_dimension]; simp <;> omega)
  · obtain ⟨hl, hnd⟩ := betaB0Wit_spec _ _ hw
    exact betaB0_plane_admit _ _ _ _ (by norm_num) hσ hnd
      (by rw [hl]; simp only [betaNeg_unfold, betaB0Sig_dimension]; simp <;> omega)
  · obtain ⟨hl, hnd⟩ := betaB0Wit_spec _ _ hw
    exact betaB0_line_admit _ _ _ _ (by norm_num) hσ hnd
      (by rw [hl]; simp only [betaPos_unfold, betaB0Sig_dimension]; simp <;> omega)
  · obtain ⟨hl, hnd⟩ := betaB0Wit_spec _ _ hw
    exact betaB0_line_admit _ _ _ _ (by norm_num) hσ hnd
      (by rw [hl]; simp only [betaPos_unfold, betaB0Sig_dimension]; simp <;> omega)
  · obtain ⟨hl, hnd⟩ := betaB0Wit_spec _ _ hw
    exact betaB0_plane_admit _ _ _ _ (by norm_num) hσ hnd
      (by rw [hl]; simp only [betaNeg_unfold, betaB0Sig_dimension]; simp <;> omega)

theorem betaB0Idx_toIdx_mem_all (D : BetaB0Sig) (a : BetaB0Idx) :
    a.toIdx D.plusOrder ∈ betaAllIdx := by
  cases a with
  | full => simp [BetaB0Idx.toIdx, betaAllIdx]
  | f2 X i m => exact f2_mem_all _ _ _
  | line ε X m => exact line_mem_all _ _ _ _
  | plane ε X m => exact plane_mem_all _ _ _ _

/-- **B0 ⊆ family.** -/
theorem betaB0Idx_mem_family (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (hd2 : 2 ≤ d)
    (hd8 : d ≤ 8) (hσ : σ ∈ betaPlusOrders) :
    ∀ a ∈ betaB0Idx (betaB0Sig d π σ),
      a.toIdx σ ∈ betaFamilyIdx (⟨d, betaActiveAfter π, σ⟩ : BetaAtomSignature) := by
  intro a ha
  rw [← betaB0Sig_spec, mem_betaFamilyIdx]
  refine ⟨betaB0Idx_toIdx_mem_all (betaB0Sig d π σ) a, ?_⟩
  unfold betaB0Idx at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · trivial
  · rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact betaB0_pure_admit d π σ hd2 hσ a ha
      · exact betaB0_fibre_admit d π σ hd2 hd8 hσ a ha
    · exact betaB0_range_admit d π σ hd2 hd8 hσ a ha

end

end CatalanCore.Uniform.Content.Generic.UR
