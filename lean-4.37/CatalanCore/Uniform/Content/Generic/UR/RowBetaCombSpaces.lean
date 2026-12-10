module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombBase

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Module

noncomputable section

variable {K : Type*} [Field K]

def betaPlusProjection : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi fun j => LinearMap.proj j.castSucc

def betaMinusProjection : (Fin 4 → K) →ₗ[K] K := LinearMap.proj 3

def betaCombSpace (ε : Bool) (U : Submodule K (Fin 3 → K)) : Submodule K (Fin 4 → K) :=
  U.comap betaPlusProjection ⊓ if ε then ⊤ else (betaMinusProjection (K := K)).ker

def betaCombPlusFibre (ε : Bool) (W : Submodule K (Fin 4 → K)) : Submodule K (Fin 3 → K) :=
  (W ⊓ if ε then ⊤ else (betaMinusProjection (K := K)).ker).map betaPlusProjection

private theorem betaCombSpace_project (ε : Bool) (W : Submodule K (Fin 4 → K))
    (U : Submodule K (Fin 3 → K)) :
    ((W ⊓ betaCombSpace ε U).map betaPlusProjection) = betaCombPlusFibre ε W ⊓ U := by
  ext y
  change (∃ x, (x ∈ W ∧ betaPlusProjection x ∈ U ∧
    x ∈ (if ε then ⊤ else (betaMinusProjection (K := K)).ker : Submodule K (Fin 4 → K))) ∧
    betaPlusProjection x = y) ↔ _
  constructor
  · rintro ⟨x,⟨hW,hU,hM⟩,rfl⟩
    exact ⟨⟨x,⟨hW,hM⟩,rfl⟩,hU⟩
  · rintro ⟨⟨x,⟨hW,hM⟩,rfl⟩,hU⟩
    exact ⟨x,⟨hW,hU,hM⟩,rfl⟩

private theorem betaPlusMinus_disjoint :
    (betaPlusProjection (K := K)).ker ⊓ (betaMinusProjection (K := K)).ker = ⊥ := by
  ext x
  constructor
  · rintro ⟨hP,hM⟩
    apply (Submodule.mem_bot K).mpr
    funext j
    revert j
    apply Fin.lastCases
    · exact LinearMap.mem_ker.mp hM
    · intro j
      exact congrFun (LinearMap.mem_ker.mp hP) j
  · intro h
    rw [(Submodule.mem_bot K).mp h]
    exact Submodule.zero_mem _

theorem betaCombSpace_inter_dim (ε : Bool) (W : Submodule K (Fin 4 → K))
    (U : Submodule K (Fin 3 → K)) :
    finrank K (W ⊓ betaCombSpace ε U : Submodule K (Fin 4 → K)) =
      finrank K (betaCombPlusFibre ε W ⊓ U : Submodule K (Fin 3 → K)) +
      if ε then finrank K (W ⊓ betaPlusProjection.ker : Submodule K (Fin 4 → K)) else 0 := by
  have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker betaPlusProjection
    (W ⊓ betaCombSpace ε U)
  rw [betaCombSpace_project] at h
  have h₀ : U.comap betaPlusProjection ⊓ betaPlusProjection.ker = betaPlusProjection.ker := by
    apply inf_eq_right.mpr
    intro x hx
    change betaPlusProjection x ∈ U
    rw [LinearMap.mem_ker.mp hx]
    exact U.zero_mem
  cases ε
  · have hz : (W ⊓ betaCombSpace false U) ⊓ betaPlusProjection.ker = ⊥ := by
      apply le_antisymm _ bot_le
      rw [← betaPlusMinus_disjoint (K := K)]
      intro x hx
      exact ⟨hx.2,hx.1.2.2⟩
    change finrank K (W ⊓ betaCombSpace false U : Submodule K (Fin 4 → K)) =
      finrank K (betaCombPlusFibre false W ⊓ U : Submodule K (Fin 3 → K)) +
        finrank K ((W ⊓ betaCombSpace false U) ⊓ betaPlusProjection.ker :
          Submodule K (Fin 4 → K)) at h
    rw [hz,finrank_bot,add_zero] at h
    exact h
  · have hz : (W ⊓ betaCombSpace true U) ⊓ betaPlusProjection.ker = W ⊓ betaPlusProjection.ker := by
      simp only [betaCombSpace,↓reduceIte,inf_top_eq,inf_assoc,h₀]
    change finrank K (W ⊓ betaCombSpace true U : Submodule K (Fin 4 → K)) =
      finrank K (betaCombPlusFibre true W ⊓ U : Submodule K (Fin 3 → K)) +
        finrank K ((W ⊓ betaCombSpace true U) ⊓ betaPlusProjection.ker :
          Submodule K (Fin 4 → K)) at h
    rw [hz] at h
    exact h

theorem betaCombPlusFibre_top (ε : Bool) :
    betaCombPlusFibre ε (⊤ : Submodule K (Fin 4 → K)) = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  let x : Fin 4 → K := Fin.lastCases 0 y
  refine ⟨x,⟨Submodule.mem_top,?_⟩,?_⟩
  · cases ε
    · apply LinearMap.mem_ker.mpr
      change Fin.lastCases (motive := fun _ => K) 0 y (Fin.last 3) = (0 : K)
      exact Fin.lastCases_last
    · exact Submodule.mem_top
  · funext j
    simp [betaPlusProjection,x]

theorem betaCombPlus_ker_dim : finrank K (betaPlusProjection (K := K)).ker = 1 := by
  have h := (betaPlusProjection (K := K)).finrank_range_add_finrank_ker
  have hs : (betaPlusProjection (K := K)).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    exact ⟨Fin.lastCases 0 y,by funext j; simp [betaPlusProjection]⟩
  rw [hs,finrank_top,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at h
  omega

theorem betaCombSpace_dim (ε : Bool) (U : Submodule K (Fin 3 → K)) :
    finrank K (betaCombSpace ε U) = finrank K U + if ε then 1 else 0 := by
  have h := betaCombSpace_inter_dim ε (⊤ : Submodule K (Fin 4 → K)) U
  rw [top_inf_eq,betaCombPlusFibre_top,top_inf_eq,top_inf_eq,betaCombPlus_ker_dim] at h
  exact h

private theorem betaCombSpace_sign {p : ℕ} (s : Fin p) (ε : Bool)
    (U : Submodule K (Fin 3 → K)) (x : Fin 4 → K) (hx : x ∈ betaCombSpace ε U) :
    betaCombSign K s x ∈ betaCombSpace ε U := by
  refine ⟨?_,?_⟩
  · change betaPlusProjection (betaCombSign K s x) ∈ U
    have he : betaPlusProjection (betaCombSign K s x) = betaPlusProjection x := by
      funext j
      have hj : j.castSucc ≠ (3 : Fin 4) := by
        intro h
        have he := congrArg Fin.val h
        change j.val = 3 at he
        have ht := j.isLt
        omega
      change betaCombSign K s x j.castSucc = x j.castSucc
      simp [betaCombSign_apply,betaCombSignScalar,hj]
    rw [he]
    exact hx.1
  · cases ε
    · have h : x 3 = 0 := LinearMap.mem_ker.mp hx.2
      exact LinearMap.mem_ker.mpr (by change betaCombSign K s x 3 = 0; rw [betaCombSign_apply,h,mul_zero])
    · exact Submodule.mem_top

theorem betaCombAllow_space_dim {p : ℕ} (s : Fin p) (ε : Bool)
    (W : Submodule K (Fin 4 → K)) (U : Submodule K (Fin 3 → K)) :
    finrank K (betaCombAllow (betaCombSpace ε U) W s) =
      finrank K (W ⊓ betaCombSpace ε U : Submodule K (Fin 4 → K)) := by
  let V := betaCombSpace ε U
  let B := betaCombAllow V W s
  let T : B →ₗ[K] (W ⊓ V : Submodule K (Fin 4 → K)) :=
    ((betaCombSign K s).comp (V.subtype.comp B.subtype)).codRestrict _ fun x =>
      ⟨x.property,betaCombSpace_sign s ε U _ x.val.property⟩
  have hh : ∀ x : Fin 4 → K, betaCombSign K s (betaCombSign K s x) = x := by
    intro x
    funext j
    simp only [betaCombSign_apply,← mul_assoc,betaCombSignScalar_mul,one_mul]
  have hi : Function.Injective T := by
    intro x y he
    exact Subtype.ext (Subtype.ext (betaCombSign_injective s (congrArg Subtype.val he)))
  have hs : Function.Surjective T := by
    intro y
    let z : V := ⟨betaCombSign K s y,betaCombSpace_sign s ε U _ y.property.2⟩
    have hz : z ∈ B := by
      change betaCombSign K s (betaCombSign K s (y : Fin 4 → K)) ∈ W
      rw [hh]
      exact y.property.1
    refine ⟨⟨z,hz⟩,Subtype.ext ?_⟩
    exact hh y
  exact (LinearEquiv.ofBijective T ⟨hi,hs⟩).finrank_eq

end

end CatalanCore.Uniform.Content.Generic.UR
