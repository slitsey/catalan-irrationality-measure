module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaActualKernel
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolRegular

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric

section

variable {p : ℕ} [Fact p.Prime]

def betaPoolLocalZero (P : Parameters) (s : Fin p) (v : BetaPoolVector P p) : Prop :=
  ∀ j ∈ betaActualPoolActive P p s, betaActualPoolForm P p (.inl j) v = 0

theorem betaPoolLocalZero_common {P : Parameters} {s : Fin p} {v : BetaPoolVector P p}
    (h : betaPoolLocalZero P s v) (j : BetaCommonConstraint P p) : betaPoolCommon P p j v = 0 :=
  h (.inl j) ((betaActualPoolActive_mem P p s).1 j)

theorem betaPoolLocalZero_model {P : Parameters} {s : Fin p} {v : BetaPoolVector P p}
    (h : betaPoolLocalZero P s v) {j : BetaModelRow}
    (hj : j ∈ betaFiniteActiveAt P p s) : betaPoolModelRow P p j v = 0 :=
  h (.inr j) ((betaActualPoolActive_mem P p s).2 j |>.mpr hj)

theorem betaPoolLocalGamma_support {P : Parameters} {s : Fin p} {v : BetaPoolVector P p}
    (h : betaPoolLocalZero P s v) {u : ℕ}
    (hu : ¬ (P.A 1+1 ≤ u*p+s.val ∧ u*p+s.val < P.H 1)) :
    betaPoolGamma P p u v = 0 := by
  by_cases hpool : u ∈ betaPoolG P p
  · have hw := betaPoolG_window P (u:=u) s.isLt
    by_cases ha : s.val < (P.A 1+1)%p ∧ u = (P.A 1+1)/p
    · rcases ha with ⟨hcut,rfl⟩
      apply betaPoolLocalZero_model h (j := .a)
      have hm : BetaModelRow.a ∈ (if s.val < (P.A 1+1)%p then {.a} else ∅ : Finset BetaModelRow) := by
        simp [hcut]
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ hm))
    · have hh : P.H 1%p ≤ s.val ∧ u = P.H 1/p := by
        by_contra! hh
        exact hu (hw.mpr ⟨hpool,fun a b => ha ⟨a,b⟩,hh⟩)
      rcases hh with ⟨hcut,rfl⟩
      apply betaPoolLocalZero_model h (j := .h₁)
      exact mem_union_right _ (by simp [hcut])
  · simp [betaPoolGamma,hpool]

theorem betaPoolLocalPhi_contact {P : Parameters} {s : Fin p} {v : BetaPoolVector P p}
    (h : betaPoolLocalZero P s v) {u : ℕ} (hu : u*p+s.val < P.L 1) :
    betaPoolPhi P p u v = betaPoolPhiContact P p u v := by
  have hd := not_le_of_gt hu
  rw [← betaToothEndpoint_le_iff (P.L 1) p s u (by omega),betaToothEndpoint,betaCeil_tooth _ _ _ s.isLt] at hd
  by_cases hh : u < P.L 1/p
  · simp [betaPoolPhi,hh]
  · have hk : u = P.L 1/p ∧ s.val < P.L 1%p := by
      generalize (P.L 1/p) = l at *
      split_ifs at hd <;> omega
    obtain ⟨rfl,hk⟩ := hk
    have hmem : BetaModelRow.l₁ ∈ betaFiniteActiveAt P p s := by
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [hk])))
    have he := betaPoolLocalZero_model h hmem
    change betaPoolPhiFree P p (P.L 1/p) v - betaPoolPhiContact P p (P.L 1/p) v = 0 at he
    simpa [betaPoolPhi,sub_eq_zero.mp he]

theorem betaPoolLocalPhi_high {P : Parameters} {s : Fin p} {v : BetaPoolVector P p}
    (h : betaPoolLocalZero P s v) {u : ℕ} (hu : P.H 1+p ≤ u*p+s.val) :
    betaPoolPhi P p u v = 0 := by
  have hLH : P.L 1 ≤ P.H 1 := by unfold Parameters.H Parameters.C; omega
  have hl : P.L 1 ≤ u*p+s.val := by omega
  have he := betaPoolF_window P (u := u) s.isLt
  have huv : ¬u < P.L 1/p := by
    have hh := (betaToothEndpoint_le_iff (P.L 1) p s u (by omega)).mpr hl
    rw [betaToothEndpoint,betaCeil_tooth _ _ _ s.isLt] at hh
    generalize (P.L 1/p) = L at *
    split_ifs at hh <;> omega
  rw [betaPoolPhi,if_neg huv]
  by_cases hpool : u ∈ betaPoolF P p
  · have h₀ (hk : s.val < P.L 1%p) : u ≠ P.L 1/p := by
      have hh := (betaToothEndpoint_le_iff (P.L 1) p s u (by omega)).mpr hl
      rw [betaToothEndpoint,betaCeil_tooth _ _ _ s.isLt,if_pos hk] at hh
      omega
    have h₁ : P.H 1%p ≤ s.val ∧ u = P.H 1/p+1 := by
      by_contra! h₂
      exact (not_lt_of_ge hu) (he.mpr ⟨hpool,h₀,h₂⟩).2
    rcases h₁ with ⟨hcut,rfl⟩
    apply betaPoolLocalZero_model h (j := .h₂)
    exact mem_union_right _ (by simp [hcut])
  · simp [betaPoolPhiFree,hpool]

theorem betaPoolLocalColumn_eq {P : Parameters} {s : Fin p} {v : BetaPoolVector P p}
    (h : betaPoolLocalZero P s v) (hn : p ≤ P.n 1) {j : ℕ}
    (hb : P.b 1 ≤ j*p+s.val) (hL : (j+P.q 1/p)*p+s.val < P.L 1) :
    betaPoolColumn P p j v = 0 := by
  have h₁ := (betaToothEndpoint_le_iff (P.b 1) p s j (by omega)).mpr hb
  have h₂ := (betaToothEndpoint_le_iff (P.L 1) p s (j+P.q 1/p) (by omega)).not.mpr (not_le_of_gt hL)
  rw [not_le,Nat.cast_add] at h₂
  rcases (betaPoolJ_window P s.isLt hn).mp ⟨h₁,h₂⟩ with hJ|⟨hcut,rfl⟩|⟨hcut,rfl⟩
  · exact betaPoolLocalZero_common h (.inl ⟨j,hJ⟩)
  · apply betaPoolLocalZero_model h (j := .b)
    exact mem_union_left _ (mem_union_right _ (by simp [hcut]))
  · apply betaPoolLocalZero_model h (j := .l₂)
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [hcut])))

end

end CatalanCore.Uniform.Content.Generic.UR
