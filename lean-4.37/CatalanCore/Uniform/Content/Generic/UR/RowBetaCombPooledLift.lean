module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombEvaluation
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCombBase
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGenericFibre
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSectionOutput

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

def betaCombJetWeight (K : Type*) [Field K] [Algebra (ZMod p) K]
    (b : Fin 4 → ℕ) (j : Σ j, Fin (p-b j)) (s : Fin p) : K :=
  betaCombSignScalar K s j.1 * (betaCombResidue K s)^j.2.val

private theorem betaCombSignedMoment_eq_zero (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p)
    (u : Fin p → Fin 4 → K) (hu : ∀ i j, b j ≤ i.val → u i j = 0)
    (a : Σ j, Fin (p-b j)) :
    (∑ s : Fin p, betaCombJetWeight K b a s*(betaCombSignScalar K s a.1 *
      ∑ i : Fin p, u i a.1*(betaCombResidue K s)^i.val)) = 0 := by
  have hsign (s : Fin p) (c : K) :
      (betaCombSignScalar K s a.1*(betaCombResidue K s)^a.2.val)*(betaCombSignScalar K s a.1*c) =
        (betaCombResidue K s)^a.2.val*c := by
    rw [show (betaCombSignScalar K s a.1*(betaCombResidue K s)^a.2.val)*(betaCombSignScalar K s a.1*c) =
      (betaCombSignScalar K s a.1*betaCombSignScalar K s a.1)*((betaCombResidue K s)^a.2.val*c) by ring,
      betaCombSignScalar_mul,one_mul]
  simp only [betaCombJetWeight,hsign]
  exact betaCombDegree_moment (b a.1) (hb a.1) (fun i => u i a.1)
    (fun i hi => hu i a.1 hi) _ a.2.isLt

private theorem betaCombGlobalMoment_eq_zero {C J : Type*} [Fintype J]
    (M : Matrix (C ⊕ Fin 4) J K) (A : Fin p → Finset C)
    (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p)
    (v : ∀ s : Fin p, betaPooledLocalSpace M (A s)) (u : Fin p → Fin 4 → K)
    (hu : ∀ i j, b j ≤ i.val → u i j = 0)
    (h : ∀ s j, betaPooledCovector M j (v s : J → K) =
      betaCombSignScalar K s j * ∑ i : Fin p, u i j*(betaCombResidue K s)^i.val) :
    betaGlobalJetMap (fun s => betaPooledLocalSpace M (A s)) (betaPooledCovector M)
      (fun j => p-b j) (betaCombJetWeight K b) v = 0 := by
  funext a
  rw [betaGlobalJetMap_apply]
  change (∑ s : Fin p, betaCombJetWeight K b a s*betaPooledCovector M a.1 (v s : J → K)) = 0
  simp only [h]
  exact betaCombSignedMoment_eq_zero b hb u hu a

private theorem betaCombLayer_coeff_zero (U : Submodule K (Fin 4 → K))
    (b : Fin 4 → ℕ) {i : Fin p} (x : betaCombDegreeLayer U b i) (j : Fin 4)
    (h : b j ≤ i.val) : ((x.val : U) : Fin 4 → K) j = 0 := by
  have he := x.property
  change ((x.val : U) : Fin 4 → K) ∈ betaCoordinateMask
    (univ.filter fun j : Fin 4 => i.val < b j) at he
  exact he j (by simp [not_lt_of_ge h])

private theorem betaCombPooledOutput_coordinate
    (U : Submodule K (Fin 4 → K)) (D : Fin p → Submodule K U)
    (x : ∀ i, D i) (s : Fin p) (j : Fin 4) :
    (betaCombSign K s (betaCombEvaluate D (betaCombResidue K s) LinearMap.id x : Fin 4 → K)) j =
      betaCombSignScalar K s j * ∑ i : Fin p,
        ((x i : U) : Fin 4 → K) j*(betaCombResidue K s)^i.val := by
  rw [betaCombSign_apply]
  simp only [betaCombEvaluate_apply,LinearMap.id_apply,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

private theorem betaCombPooledMap_apply {C J : Type*} [Fintype J]
    (M : Matrix (C ⊕ Fin 4) J K) (F : Fin p → Submodule K (J → K))
    (v : ∀ s, F s) (s : Fin p) (j : Fin 4) :
    (betaFibreCovectorMap F (betaCombPooledOutput M) v s : Fin 4 → K) j =
      betaPooledCovector M j (v s : J → K) := rfl

attribute [local irreducible] betaPooledLocalSpace betaCombPooledOutput betaCombDegreeLayer
  betaFibreCovectorMap betaSectionOutput betaSectionConditions betaCombEvaluate betaGlobalJetMap

private theorem betaCombSection_coordinates
    (U : Submodule K (Fin 4 → K)) (D : Fin p → Submodule K U)
    (W : Fin p → Submodule K (Fin 4 → K)) :
    let E : Fin p → (∀ i : Fin p, D i) →ₗ[K] U :=
      fun s => betaCombEvaluate D (betaCombResidue K s) LinearMap.id
    let sign : Fin p → U →ₗ[K] (Fin 4 → K) :=
      fun s => (betaCombSign K s).comp U.subtype
    let T := betaSectionOutput (K := K) (I := Fin p) (X := (∀ i : Fin p, D i))
      (Y := U) (Z := (Fin 4 → K)) E sign W
    ∀ (x : (betaSectionConditions (V := (∀ i : Fin p, D i))
      E (fun s => (W s).comap (sign s))).ker) (s : Fin p) (j : Fin 4),
      (T x s : Fin 4 → K) j =
        betaCombSignScalar K s j * ∑ i : Fin p,
          ((x.val i : U) : Fin 4 → K) j*(betaCombResidue K s)^i.val := by
  intro E sign T x s j
  have h : (T x s : Fin 4 → K) = sign s (E s x.val) :=
    betaSectionOutput_apply (K := K) (I := Fin p) (X := (∀ i : Fin p, D i))
      (Y := U) (Z := (Fin 4 → K)) E sign W x s
  rw [h]
  change (betaCombSign K s (betaCombEvaluate D (betaCombResidue K s) LinearMap.id x.val :
    Fin 4 → K)) j = _
  exact betaCombPooledOutput_coordinate U D x.val s j

set_option maxHeartbeats 400000 in
set_option diagnostics true in
private theorem betaCombPooledLift_of_support {C J : Type*} [Fintype J]
    (M : Matrix (C ⊕ Fin 4) J K) (A : Fin p → Finset C)
    (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p) (U : Submodule K (Fin 4 → K))
    (D : Fin p → Submodule K U)
    (hD : ∀ i (x : D i) j, b j ≤ i.val → ((x.val : U) : Fin 4 → K) j = 0) :
    let L := betaCombPooledOutput M
    let F := fun s => betaPooledLocalSpace M (A s)
    let W := fun s => (F s).map L
    let E : Fin p → (∀ i : Fin p, D i) →ₗ[K] U :=
      fun s => betaCombEvaluate D (betaCombResidue K s) LinearMap.id
    let allow := fun s => betaCombAllow U (W s) s
    (∑ s : Fin p, (finrank K (F s)-finrank K (W s))) +
      finrank K (betaSectionConditions (V := (∀ i : Fin p, D i)) E allow).ker ≤
      finrank K (betaPooledJetMatrix M A (fun j => p-b j) (betaCombJetWeight K b)).mulVecLin.ker := by
  classical
  let L := betaCombPooledOutput M
  let F := fun s => betaPooledLocalSpace M (A s)
  let W := fun s => (F s).map L
  let E : Fin p → (∀ i : Fin p, D i) →ₗ[K] U :=
    fun s => betaCombEvaluate D (betaCombResidue K s) LinearMap.id
  let sign : Fin p → U →ₗ[K] (Fin 4 → K) := fun s => (betaCombSign K s).comp U.subtype
  let B : (∀ s, F s) →ₗ[K] (∀ s, W s) := betaFibreCovectorMap F L
  let G := betaGlobalJetMap F (betaPooledCovector M) (fun j => p-b j) (betaCombJetWeight K b)
  let T := betaSectionOutput (K := K) (I := Fin p) (X := (∀ i : Fin p, D i))
    (Y := U) (Z := (Fin 4 → K)) E sign W
  have hT : Function.Injective T := by
    apply betaSectionOutput_injective
    · exact betaCombEvaluate_injective U D U.subtype Subtype.val_injective
    · intro s x y h
      exact Subtype.ext (betaCombSign_injective s h)
  have hG (v : ∀ s, F s) (hv : B v ∈ T.range) : G v = 0 := by
    obtain ⟨x,hx⟩ := hv
    refine betaCombGlobalMoment_eq_zero M A b hb v (fun i => ((x.val i : U) : Fin 4 → K)) ?_ ?_
    · exact fun i j hi => hD i (x.val i) j hi
    · intro s j
      have he : (B v s : Fin 4 → K) j = (T x s : Fin 4 → K) j :=
        congrArg (fun t : ∀ s, W s => (t s : Fin 4 → K) j) hx.symm
      have hm : (B v s : Fin 4 → K) j = betaPooledCovector M j (v s : J → K) :=
        betaCombPooledMap_apply M F v s j
      rw [← hm,he]
      exact betaCombSection_coordinates U D W x s j
  have hlift := betaSectionOutput_lift_count (K := K) (I := Fin p) (X := (∀ i : Fin p, D i))
    (Y := U) (Z := (Fin 4 → K)) (V := ∀ s, F s) E sign W B G
    (betaFibreCovectorMap_surj F L) hT hG
  have hpt := betaFibreCovectorMap_ker_finrank F L
  have hout := betaPooledSection_kernel M A (fun j => p-b j) (betaCombJetWeight K b)
  rw [hpt] at hlift
  exact hlift.trans hout

/-- The section space maps into the kernel of the actual comb
moment equations. Pointwise nullities add under the lift. -/
theorem betaCombPooledLift_count {C J : Type*} [Fintype J]
    (M : Matrix (C ⊕ Fin 4) J K) (A : Fin p → Finset C)
    (b : Fin 4 → ℕ) (hb : ∀ j, b j ≤ p) (U : Submodule K (Fin 4 → K)) :
    let L := betaCombPooledOutput M
    let F := fun s => betaPooledLocalSpace M (A s)
    let W := fun s => (F s).map L
    let D := betaCombDegreeLayer (p:=p) U b
    let E : Fin p → (∀ i : Fin p, D i) →ₗ[K] U :=
      fun s => betaCombEvaluate D (betaCombResidue K s) LinearMap.id
    let allow := fun s => betaCombAllow U (W s) s
    (∑ s : Fin p, (finrank K (F s)-finrank K (W s))) +
      finrank K (betaSectionConditions (V := (∀ i : Fin p, D i)) E allow).ker ≤
      finrank K (betaPooledJetMatrix M A (fun j => p-b j) (betaCombJetWeight K b)).mulVecLin.ker :=
  betaCombPooledLift_of_support M A b hb U (betaCombDegreeLayer U b)
    (fun _ x j h => betaCombLayer_coeff_zero U b x j h)

end

end CatalanCore.Uniform.Content.Generic.UR
