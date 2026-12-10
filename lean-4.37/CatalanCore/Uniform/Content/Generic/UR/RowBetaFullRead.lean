module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFullAtom
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFinitePartition
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaCommonReduction
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaRowFormula

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Module CatalanMeasure.Parametric

theorem betaFiniteBounds_le (P : Parameters) {p : ℕ} (hp : 0 < p) (j : Fin 4) :
    betaFiniteBounds P p j ≤ p := by
  fin_cases j <;> simp [betaFiniteBounds, Nat.sub_le]
  exact (Nat.mod_lt _ hp).le

/-- The full R-side atom of GC4 is a finite lower bound within the
actual reduced coefficient pool. -/
theorem betaActualPool_fullAtom (P : Parameters) {p : ℕ} [hp : Fact p.Prime]
    (hn : p ≤ P.n 1) (hg : 2*P.g 1 < P.n 1) :
    (betaRowAtom (betaFiniteSignature P p) 0 (fun _ => 0) (fun _ => 0) 0).finiteValue P p ≤
      (finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker : ℤ) := by
  classical
  let D := betaFiniteSignature P p
  let m := betaActualJetOrder P p
  let A := fun s : Fin p => betaFiniteActiveAt P p s.val
  obtain ⟨R,hR⟩ := betaActualPool_reduce P p hn hg
  have h := (betaPooledFullAtom R A m (betaActualJetWeight P p)).trans hR
  simp only [Fintype.card_fin] at h
  let κ := finrank (ZMod p) (betaActualJetMatrix P p).mulVecLin.ker
  have hs : (∑ s : Fin p, (D.dimension-(A s).card)) ≤ κ+∑ j, m j := by
    change (∑ s : Fin p, (D.dimension-(A s).card))-(∑ j, m j) ≤ κ at h
    omega
  have hz : (∑ s : Fin p, ((D.dimension-(A s).card : ℕ) : ℤ)) -
      (∑ j, (m j : ℤ)) ≤ (κ : ℤ) := by
    have h' : ((∑ s : Fin p, (D.dimension-(A s).card) : ℕ) : ℤ) ≤
        (κ : ℤ)+((∑ j, m j : ℕ) : ℤ) := by exact_mod_cast hs
    push_cast at h'
    linarith
  have hgroup := betaFiniteGroupedSum P hp.out.pos (fun X => ((D.dimension-X.card : ℕ) : ℤ))
  change (∑ s : Fin p, ((D.dimension-(A s).card : ℕ) : ℤ)) = _ at hgroup
  rw [hgroup] at hz
  have hm : (∑ j, (m j : ℤ)) = ∑ j : Fin 4, ((p : ℤ)-betaFiniteBounds P p j) :=
    sum_congr rfl fun j _ => Int.ofNat_sub (betaFiniteBounds_le P hp.out.pos j)
  rw [hm] at hz
  rw [betaRowAtom_finite_expand]
  simpa [D,betaRowPrefixGain,nsmul_eq_mul] using hz

end CatalanCore.Uniform.Content.Generic.UR
