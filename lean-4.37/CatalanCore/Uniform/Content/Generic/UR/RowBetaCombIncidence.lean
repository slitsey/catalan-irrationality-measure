module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombFibre

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Module Matrix

noncomputable section

variable {k C J : Type*} [Field k] [Fintype J] [DecidableEq C] [DecidableEq J]

theorem betaGenericCombPlus_support (A : Finset C) (T : Finset (Fin 3)) (ε : Bool) :
    let K := BetaJetField k C J
    let W := betaCombFibre (betaJetGenericPool k C J) A
    let r := Fintype.card J-(A.card + if ε then 0 else 1)
    finrank K (betaCombPlusFibre ε W ⊓ betaCoordinateMask T :
      Submodule K (Fin 3 → K)) = min 3 r-min (3-T.card) r := by
  let K := BetaJetField k C J
  let W := betaCombFibre (betaJetGenericPool k C J) A
  let S := betaCombPlusFibre ε W
  let r := Fintype.card J-(A.card + if ε then 0 else 1)
  have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker
    (betaCoordinateRestriction (k := K) Tᶜ) S
  rw [betaCoordinateRestriction_ker,compl_compl] at h
  have hd := betaGenericCombPlus_dim (k := k) (J := J) A ε
  have hp := betaGenericCombPlus_projection (k := k) (J := J) A Tᶜ ε
  change finrank K S = min 3 r at hd
  change finrank K (S.map (betaCoordinateRestriction Tᶜ)) = min Tᶜ.card r at hp
  have hc : Tᶜ.card = 3-T.card := by rw [card_compl,Fintype.card_fin]
  rw [hd,hp,hc] at h
  change finrank K (S ⊓ betaCoordinateMask T : Submodule K (Fin 3 → K)) = _
  exact (Nat.eq_sub_of_add_eq (by simpa only [add_comm] using h.symm))

/-- A positive supported projection gives a line with the chosen
support. Every larger plus fibre contains this same line. -/
theorem betaGenericCombLine_exists (A : Finset C) (T : Finset (Fin 3)) (ε : Bool)
    (h : let r := Fintype.card J-(A.card + if ε then 0 else 1)
      min (3-T.card) r < min 3 r) :
    let K := BetaJetField k C J
    let W := betaCombFibre (betaJetGenericPool k C J) A
    ∃ U : Submodule K (Fin 3 → K), finrank K U = 1 ∧
      U ≤ betaCombPlusFibre ε W ∧ U ≤ betaCoordinateMask T := by
  let K := BetaJetField k C J
  let W := betaCombFibre (betaJetGenericPool k C J) A
  let V : Submodule K (Fin 3 → K) := betaCombPlusFibre ε W ⊓ betaCoordinateMask T
  have hV : V ≠ ⊥ := by
    intro he
    have hd := betaGenericCombPlus_support (k := k) (J := J) A T ε
    change finrank K V = _ at hd
    rw [he,finrank_bot] at hd
    omega
  obtain ⟨v,hv,hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let U := Submodule.span K ({v} : Set (Fin 3 → K))
  have hU : U ≤ V := (Submodule.span_singleton_le_iff_mem _ _).mpr hv
  exact ⟨U,finrank_span_singleton hv₀,hU.trans inf_le_left,hU.trans inf_le_right⟩

private theorem betaCombRestriction_surj {K : Type*} [Field K] (T : Finset (Fin 3)) :
    Function.Surjective (betaCoordinateRestriction (k := K) T) := by
  classical
  intro x
  refine ⟨fun j => if h : j ∈ T then x ⟨j,h⟩ else 0,?_⟩
  funext j
  change (if h : j.val ∈ T then x ⟨j.val,h⟩ else 0) = x j
  simp [j.property]

theorem betaCombPlane_dim {K : Type*} [Field K] (F : (Fin 3 → K) →ₗ[K] K) (hF : F ≠ 0) :
    finrank K F.ker = 2 := by
  have hv : ∃ v, F v ≠ 0 := by
    by_contra! h
    apply hF
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.zero_apply] using h v
  obtain ⟨v,hv⟩ := hv
  have hs : Function.Surjective F := by
    intro a
    refine ⟨(a/F v) • v,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  have h := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at h
  omega

theorem betaCombPlane_inter {K : Type*} [Field K] (F : (Fin 3 → K) →ₗ[K] K)
    (V : Submodule K (Fin 3 → K)) :
    finrank K V-1 ≤ finrank K (V ⊓ F.ker : Submodule K (Fin 3 → K)) := by
  have h := CatalanCore.Uniform.Content.Generic.finrank_eq_map_add_inf_ker F V
  have hb := Submodule.finrank_le (V.map F)
  rw [Module.finrank_self] at hb
  omega

/-- A proper coordinate image gives a nonzero normal of the chosen
support. Its kernel contains the specified plus fibre. -/
theorem betaGenericCombPlane_exists (A : Finset C) (T : Finset (Fin 3)) (ε : Bool)
    (h : Fintype.card J-(A.card + if ε then 0 else 1) < T.card) :
    let K := BetaJetField k C J
    let W := betaCombFibre (betaJetGenericPool k C J) A
    ∃ y : (T → K) →ₗ[K] K, y ≠ 0 ∧
      betaCombPlusFibre ε W ≤ (y.comp (betaCoordinateRestriction T)).ker ∧
      finrank K (y.comp (betaCoordinateRestriction T)).ker = 2 := by
  let K := BetaJetField k C J
  let W := betaCombFibre (betaJetGenericPool k C J) A
  let V := betaCombPlusFibre ε W
  let R := betaCoordinateRestriction (k := K) T
  let Aproj := V.map R
  have hd := betaGenericCombPlus_projection (k := k) (J := J) A T ε
  change finrank K Aproj = _ at hd
  have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq Aproj
  rw [Module.finrank_pi,Fintype.card_coe] at ht
  have ht' : Aproj.dualAnnihilator ≠ ⊥ := by
    intro hz
    rw [hz,finrank_bot] at ht
    omega
  obtain ⟨y,hy,hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht'
  have hcomp : y.comp R ≠ 0 := by
    intro hz
    apply hy₀
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := betaCombRestriction_surj T z
    simpa only [LinearMap.comp_apply,LinearMap.zero_apply] using
      congrArg (fun l : (Fin 3 → K) →ₗ[K] K => l v) hz
  refine ⟨y,hy₀,?_,betaCombPlane_dim _ hcomp⟩
  intro v hv
  exact LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator y).mp hy (R v) ⟨v,hv,rfl⟩)

end

end CatalanCore.Uniform.Content.Generic.UR
