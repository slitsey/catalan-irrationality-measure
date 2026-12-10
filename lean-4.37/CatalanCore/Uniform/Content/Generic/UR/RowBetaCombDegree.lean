module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombIncidence
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Module

noncomputable section

variable {K : Type*} [Field K]

private def betaCombPlusCut (b : Fin 4 → ℕ) (d : ℕ) : Finset (Fin 3) :=
  univ.filter (fun j : Fin 3 => d < b j.castSucc)

private theorem betaCombLayer_dim {p : ℕ} (b : Fin 4 → ℕ) (d : Fin p) (ε : Bool)
    (U : Submodule K (Fin 3 → K)) :
    finrank K (betaCombDegreeLayer (betaCombSpace ε U) b d) =
      finrank K (U ⊓ betaCoordinateMask (betaCombPlusCut b d) : Submodule K (Fin 3 → K)) +
        if ε = true ∧ d.val < b 3 then 1 else 0 := by
  let V := betaCombSpace ε U
  let S := betaCoordinateMask (k := K) (univ.filter fun j : Fin 4 => d.val < b j)
  let R := U ⊓ betaCoordinateMask (betaCombPlusCut b d)
  let ε' := ε && decide (d.val < b 3)
  have hcomap : (V ⊓ S).comap V.subtype = betaCombDegreeLayer V b d := by
    simp [betaCombDegreeLayer,S,Submodule.comap_inf,Submodule.comap_subtype_self]
  have he := (Submodule.comapSubtypeEquivOfLe (inf_le_left : V ⊓ S ≤ V)).finrank_eq
  rw [hcomap] at he
  have hV : V ⊓ S = betaCombSpace ε' R := by
    ext x
    have hp : x ∈ S ↔ (betaPlusProjection x ∈ betaCoordinateMask (betaCombPlusCut b d)) ∧
        (b 3 ≤ d.val → x 3 = 0) := by
      constructor
      · intro h
        refine ⟨fun j hj => h j.castSucc (by simpa [betaCombPlusCut] using hj),
          fun h3 => h 3 (by simp [not_lt_of_ge h3])⟩
      · rintro ⟨hl,hm⟩ j
        revert j
        apply Fin.lastCases
        · change (Fin.last 3 ∉ univ.filter (fun j : Fin 4 => d.val < b j)) → x (Fin.last 3) = 0
          exact fun hj => hm (by simpa using hj)
        · intro j hj
          exact hl j (by simpa [betaCombPlusCut] using hj)
    rw [Submodule.mem_inf,hp]
    cases ε <;> by_cases hd : d.val < b 3 <;>
      simp [V,betaCombSpace,ε',R,hd,LinearMap.mem_ker,betaMinusProjection,
        le_of_not_gt,Submodule.mem_inf,and_assoc,and_left_comm,and_comm]
  rw [hV,betaCombSpace_dim] at he
  change finrank K (betaCombDegreeLayer V b d) =
      finrank K R + (if ε = true ∧ d.val < b 3 then 1 else 0)
  rw [he]
  cases ε <;> by_cases hd : d.val < b 3 <;> simp [ε',hd]

private theorem betaSum_degree_indicator {p a : ℕ} (ha : a ≤ p) :
    (∑ d : Fin p, if d.val < a then (1 : ℤ) else 0) = a := by
  rw [← Finset.sum_filter]
  by_cases h : a < p
  · have he : (univ.filter fun d : Fin p => d.val < a) = Iio ⟨a,h⟩ := by
      ext k
      simp [Fin.lt_def]
    simp [he,Fin.card_Iio]
  · have ha' : a = p := by omega
    subst a
    simp [Fin.isLt]

private theorem betaSum_plusCut_card {p : ℕ} (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p) :
    (∑ d : Fin p, ((betaCombPlusCut b d.val).card : ℤ)) = ∑ j : Fin 3, (b j.castSucc : ℤ) := by
  have he (d : Fin p) : ((betaCombPlusCut b d.val).card : ℤ) =
      ∑ j : Fin 3, if d.val < b j.castSucc then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    simp [betaCombPlusCut]
  simp only [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => betaSum_degree_indicator (hb j.castSucc)

private theorem betaSum_minus_indicator {p : ℕ} (b : Fin 4 → ℕ) (hb : b 3 ≤ p) (ε : Bool) :
    (∑ d : Fin p, if ε = true ∧ d.val < b 3 then (1 : ℤ) else 0) =
      if ε then (b 3 : ℤ) else 0 := by
  cases ε
  · simp
  · simpa only [Bool.true_eq, true_and,↓reduceIte] using betaSum_degree_indicator hb

/-- The unrestricted plus space and the minus-only space give the
two immediate GC10 degree contributions. -/
theorem betaCombDegree_full_sum {p : ℕ} (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p) (ε : Bool) :
    (∑ d : Fin p, (finrank K (betaCombDegreeLayer
      (betaCombSpace ε (⊤ : Submodule K (Fin 3 → K))) b d) : ℤ)) =
      (∑ j : Fin 3, (b j.castSucc : ℤ)) + if ε then (b 3 : ℤ) else 0 := by
  calc
    _ = ∑ d : Fin p, (((betaCombPlusCut b d).card : ℤ) +
        if ε = true ∧ d.val < b 3 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      have ht : ((⊤ : Submodule K (Fin 3 → K)) ⊓
          betaCoordinateMask (betaCombPlusCut b d)) = betaCoordinateMask (betaCombPlusCut b d) :=
        inf_eq_right.mpr le_top
      have h := congrArg (fun V : Submodule K (Fin 3 → K) => finrank K V) ht
      rw [betaCoordinateMask_finrank] at h
      rw [betaCombLayer_dim,h,Nat.cast_add]
      split <;> simp
    _ = _ := by rw [Finset.sum_add_distrib,betaSum_plusCut_card b hb,betaSum_minus_indicator b (hb 3)]

theorem betaCombDegree_minus_sum {p : ℕ} (b : Fin 4 → ℕ) (hb : b 3 ≤ p) :
    (∑ d : Fin p, (finrank K (betaCombDegreeLayer
      (betaCombSpace true (⊥ : Submodule K (Fin 3 → K))) b d) : ℤ)) = (b 3 : ℤ) := by
  calc
    _ = ∑ d : Fin p, (if d.val < b 3 then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      have ht : ((⊥ : Submodule K (Fin 3 → K)) ⊓
          betaCoordinateMask (betaCombPlusCut b d)) = ⊥ := inf_eq_left.mpr bot_le
      have h := congrArg (fun V : Submodule K (Fin 3 → K) => finrank K V) ht
      rw [finrank_bot] at h
      rw [betaCombLayer_dim,h]
      by_cases hd : d.val < b 3 <;> simp [hd]
    _ = _ := betaSum_degree_indicator hb

theorem betaCombDegree_line_sum {p : ℕ} (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p) (ε : Bool)
    (J : Finset (Fin 3)) (a : ℕ) (ha : a ≤ p) (hJ : ∀ j ∈ J, a ≤ b j.castSucc)
    (U : Submodule K (Fin 3 → K)) (hU : finrank K U = 1) (hs : U ≤ betaCoordinateMask J) :
    (a : ℤ) + (if ε then (b 3 : ℤ) else 0) ≤
      ∑ d : Fin p, (finrank K (betaCombDegreeLayer (betaCombSpace ε U) b d) : ℤ) := by
  rw [← betaSum_degree_indicator ha,← betaSum_minus_indicator b (hb 3) ε,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  rw [betaCombLayer_dim,Nat.cast_add]
  have hδ : ((if ε = true ∧ d.val < b 3 then 1 else 0 : ℕ) : ℤ) =
      (if ε = true ∧ d.val < b 3 then 1 else 0 : ℤ) := by split <;> simp
  rw [hδ]
  refine add_le_add ?_ le_rfl
  split_ifs with hd
  · have hle : U ≤ betaCoordinateMask (betaCombPlusCut b d) := by
      intro v hv j hj
      apply hs hv j
      intro hjJ
      exact hj (mem_filter.mpr ⟨mem_univ _,hd.trans_le (hJ j hjJ)⟩)
    rw [inf_eq_left.mpr hle,hU]
    rfl
  · exact Nat.cast_nonneg _

theorem betaCombDegree_plane_sum {p : ℕ} (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p) (ε : Bool)
    (J : Finset (Fin 3)) (a : ℕ) (ha : a ≤ p) (hJ : ∀ j ∈ J, b j.castSucc ≤ a)
    (y : (J → K) →ₗ[K] K) :
    (∑ j : Fin 3, (b j.castSucc : ℤ)) - a + (if ε then (b 3 : ℤ) else 0) ≤
      ∑ d : Fin p, (finrank K (betaCombDegreeLayer
        (betaCombSpace ε (y.comp (betaCoordinateRestriction J)).ker) b d) : ℤ) := by
  let F := y.comp (betaCoordinateRestriction J)
  rw [← betaSum_plusCut_card b hb,← betaSum_degree_indicator ha,← betaSum_minus_indicator b (hb 3) ε,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  rw [betaCombLayer_dim,Nat.cast_add]
  have hδ : ((if ε = true ∧ d.val < b 3 then 1 else 0 : ℕ) : ℤ) =
      (if ε = true ∧ d.val < b 3 then 1 else 0 : ℤ) := by split <;> simp
  rw [hδ]
  refine add_le_add ?_ le_rfl
  let V := betaCoordinateMask (k := K) (betaCombPlusCut b d)
  have hV : finrank K V = (betaCombPlusCut b d).card := betaCoordinateMask_finrank _
  by_cases hd : d.val < a
  · have h := betaCombPlane_inter F V
    have h' : (finrank K V : ℤ) - 1 ≤ (finrank K (V ⊓ F.ker : Submodule K (Fin 3 → K)) : ℤ) := by
      have hu : finrank K V ≤ finrank K (V ⊓ F.ker : Submodule K (Fin 3 → K)) + 1 := by omega
      have hu' : (finrank K V : ℤ) ≤ (finrank K (V ⊓ F.ker : Submodule K (Fin 3 → K)) : ℤ) + 1 := by
        exact_mod_cast hu
      omega
    rw [hV,inf_comm] at h'
    simpa only [if_pos hd,F,V] using h'
  · have hle : V ≤ F.ker := by
      intro v hv
      have hz : betaCoordinateRestriction J v = 0 := by
        funext j
        apply hv j.val
        simp [betaCombPlusCut,not_lt_of_ge ((hJ j.val j.property).trans (le_of_not_gt hd))]
      exact LinearMap.mem_ker.mpr (by simp [F,hz])
    change _ ≤ (finrank K (F.ker ⊓ V : Submodule K (Fin 3 → K)) : ℤ)
    rw [inf_eq_right.mpr hle,hV,if_neg hd,sub_zero]

end

end CatalanCore.Uniform.Content.Generic.UR
