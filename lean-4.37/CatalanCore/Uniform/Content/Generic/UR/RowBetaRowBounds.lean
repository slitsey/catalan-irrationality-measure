module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowCertificate

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix Module

noncomputable section

variable {k I C J : Type*} [Field k] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq C] [DecidableEq J]

local notation "K" => BetaJetField

/-- The generic R-side Euler count, written in terms of successive
intersection gains with the covector prefixes. -/
theorem betaGenericRowBound (A : I → Finset C) (m : Fin 4 → ℕ) (node : Fin 4 → Bool)
    (w : Bool → ℕ → I → k) (e : Fin 4 ≃ Fin 4)
    (Θ : Submodule (K k C J) (Dual (K k C J) (J → K k C J)))
    (hd : 4 ≤ Fintype.card J)
    (horder : ∀ i j : Fin 4, i.val < j.val → node (e i) = node (e j) → m (e j) ≤ m (e i))
    (R : Matrix (C ⊕ Fin 4) J k) :
    let P := betaJetGenericPool k C J
    let prev := betaPooledPriorLabels (C := C) e node
    (∑ i, ((Fintype.card J : ℤ) - finrank (K k C J)
      (betaPooledDualSpan P ((A i).image Sum.inl) ⊔ Θ : Submodule (K k C J) (Dual _ (J → K k C J))))) -
      (∑ j : Fin 4, (m (e j) : ℤ)) +
      (∑ j : Fin 4, (m (e j) : ℤ) *
        ((finrank (K k C J) (Θ ⊓ betaPooledDualSpan P (insert (.inr (e j)) (prev j)) :
          Submodule (K k C J) (Dual _ (J → K k C J))) : ℤ) -
          finrank (K k C J) (Θ ⊓ betaPooledDualSpan P (prev j) :
            Submodule (K k C J) (Dual _ (J → K k C J))))) ≤
      (finrank k (betaPooledJetMatrix R A m (fun a => w (node a.1) a.2.val)).mulVecLin.ker : ℤ) := by
  classical
  let T := K k C J
  let P := betaJetGenericPool k C J
  let pre := betaPooledPriorLabels (C := C) e node
  let kept := univ.filter fun j : Fin 4 =>
    betaPooledCovector P (e j) ∉ Θ ⊔ betaPooledDualSpan P (pre j)
  have hpivot j (h : j ∉ kept) :
      betaPooledCovector P (e j) ∈ Θ ⊔ betaPriorCovectors (betaPooledCovector P ∘ e) (node ∘ e) j := by
    rw [betaPooledPrior_span]
    simpa only [kept,mem_filter,mem_univ,true_and,not_not] using h
  have hcount := betaPooledOrderedRowAtom P A Θ node m
    (fun n t i => algebraMap k T (w n t i)) e kept horder hpivot
  have h := hcount.trans (betaJetGeneric_kernel_le R A m (fun a => w (node a.1) a.2.val))
  let q := finrank k (betaPooledJetMatrix R A m (fun a => w (node a.1) a.2.val)).mulVecLin.ker
  let b := fun i => finrank T (betaPooledDualSpan P ((A i).image Sum.inl) ⊔ Θ :
    Submodule T (Dual T (J → T)))
  have hle (i : I) : b i ≤ Fintype.card J := by
    have h := Submodule.finrank_le (betaPooledDualSpan P ((A i).image Sum.inl) ⊔ Θ)
    rw [Module.finrank_eq_card_basis ((Pi.basisFun T J).dualBasis)] at h
    exact h
  have hZ : (∑ i, ((Fintype.card J : ℤ)-b i)) - (∑ j ∈ kept, (m (e j) : ℤ)) ≤ (q : ℤ) := by
    change (∑ i, (Fintype.card J-b i)) - (∑ j ∈ kept, m (e j)) ≤ q at h
    have h' : (∑ i, (Fintype.card J-b i)) ≤ q + ∑ j ∈ kept, m (e j) := by omega
    have hz : ((∑ i, (Fintype.card J-b i) : ℕ) : ℤ) ≤ (q : ℤ) + (↑(∑ j ∈ kept, m (e j)) : ℤ) := by
      exact_mod_cast h'
    push_cast [Int.ofNat_sub (hle _)] at hz
    omega
  have hgain (j : Fin 4) :
      (finrank T (Θ ⊓ betaPooledDualSpan P (insert (.inr (e j)) (pre j)) : Submodule T (Dual T (J → T))) : ℤ) -
        finrank T (Θ ⊓ betaPooledDualSpan P (pre j) : Submodule T (Dual T (J → T))) =
          if j ∈ kept then 0 else 1 := by
    have he := betaGenericRowPivot_gain e node j hd Θ
    change finrank T (Θ ⊓ betaPooledDualSpan P (insert (.inr (e j)) (pre j)) : Submodule T (Dual T (J → T))) =
      finrank T (Θ ⊓ betaPooledDualSpan P (pre j) : Submodule T (Dual T (J → T))) +
        if betaPooledCovector P (e j) ∈ Θ ⊔ betaPooledDualSpan P (pre j) then 1 else 0 at he
    rw [he]
    by_cases hh : betaPooledCovector P (e j) ∈ Θ ⊔ betaPooledDualSpan P (pre j)
    · have hnot : j ∉ kept := by simp [kept,hh]
      simp [hh,hnot]
    · have hmem : j ∈ kept := by simp [kept,hh]
      simp [hh,hmem]
  have hsum :
      (∑ j : Fin 4, (m (e j) : ℤ)) -
        (∑ j : Fin 4, (m (e j) : ℤ)*(if j ∈ kept then 0 else 1)) =
        ∑ j ∈ kept, (m (e j) : ℤ) := by
    rw [← sum_sub_distrib]
    calc
      _ = ∑ j : Fin 4, if j ∈ kept then (m (e j) : ℤ) else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases h : j ∈ kept <;> simp [h]
      _ = _ := by rw [← Finset.sum_filter,Finset.filter_univ_mem]
  change (∑ i, ((Fintype.card J : ℤ)-b i)) - _ +
    (∑ j : Fin 4, (m (e j) : ℤ) *
      ((finrank T (Θ ⊓ betaPooledDualSpan P (insert (.inr (e j)) (pre j)) : Submodule T (Dual T (J → T))) : ℤ) -
        finrank T (Θ ⊓ betaPooledDualSpan P (pre j) : Submodule T (Dual T (J → T))))) ≤ (q : ℤ)
  simp only [hgain]
  linarith

end

end CatalanCore.Uniform.Content.Generic.UR
