module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.CycleType
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Ideal.IntegersRat

@[expose] public section

namespace CatalanCore.Uniform

open Polynomial Ideal
open scoped NumberField

private theorem count_one_fullCycleType {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : σ.fullCycleType.count 1 = Fintype.card α - σ.support.card := by
  have h : σ.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr fun hm =>
    (Nat.lt_irrefl 1) (Equiv.Perm.one_lt_of_mem_cycleType hm)
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, Multiset.count_add, h, zero_add]
  simp

private theorem count_one_fullCycleType_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : σ.fullCycleType.count 1 = 0 ↔ ∀ x, σ x ≠ x := by
  rw [count_one_fullCycleType, Nat.sub_eq_zero_iff_le, ← Finset.card_univ (α := α),
    Finset.eq_iff_card_le_of_subset (Finset.subset_univ _), Finset.eq_univ_iff_forall]
  simp only [Equiv.Perm.mem_support]

/-- At a prime of squarefree reduction, a seed has no rational residue root
exactly when arithmetic Frobenius fixes none of its geometric roots. -/
theorem rootFree_iff_frobenius_fixedPointFree {L : Type*} [Field L] [NumberField L]
    {f : ℤ[X]} {p : ℕ} [Fact p.Prime] (hf : f.Monic)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod p))))
    (hsplit : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {σ : L ≃ₐ[ℚ] L} (hσ : IsArithFrobAt ℤ σ Q) :
    (∀ y, (f.map (Int.castRingHom (ZMod p))).eval y ≠ 0) ↔
      ∀ x : rootSet (f.map (Int.castRingHom ℚ)) L, σ (x : L) ≠ x := by
  classical
  letI : Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits) := ⟨hsplit⟩
  let ρ := Gal.galActionHom (f.map (Int.castRingHom ℚ)) L
    (Gal.restrict (f.map (Int.castRingHom ℚ)) L σ)
  have hcycles : ρ.fullCycleType = f.factorDegrees p :=
    TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees hf hsq Q hσ
  have hcount : ρ.fullCycleType.count 1 = (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
    rw [hcycles, factorDegrees_def, count_one_map_natDegree_normalizedFactors hsq]
  have hav : ∀ x : rootSet (f.map (Int.castRingHom ℚ)) L, (ρ x : L) = σ (x : L) :=
    Gal.galActionHom_restrict _ _ σ
  calc
    _ ↔ (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card = 0 := by
      simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Multiset.mem_toFinset,
        mem_roots hsq.ne_zero, IsRoot.def]
    _ ↔ ∀ x, ρ x ≠ x := hcount ▸ count_one_fullCycleType_eq_zero_iff ρ
    _ ↔ _ := forall_congr' fun x => not_congr (Subtype.ext_iff.trans (by rw [hav]))

#print axioms rootFree_iff_frobenius_fixedPointFree

end CatalanCore.Uniform
