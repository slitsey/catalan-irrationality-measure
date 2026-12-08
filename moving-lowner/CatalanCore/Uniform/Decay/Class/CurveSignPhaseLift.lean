module

public import CatalanCore.Uniform.Decay.Class.CurveSignPhaseCandidates
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Polynomial Set

/-- Distinct exact complex roots exhaust a nonzero polynomial when they use its
full degree budget. The root points may come from exact isolated solutions. -/
theorem complex_roots_eq_of_degree {p : Polynomial ℂ} (nonzero : p ≠ 0)
    {n : ℕ} (root : Fin n → ℂ) (distinct : Function.Injective root)
    (zeroAtRoot : ∀ i, p.eval (root i) = 0) (degree : p.natDegree ≤ n) :
    ∀ z : ℂ, p.eval z = 0 ↔ ∃ i, z = root i := by
  classical
  have hSubset : Finset.univ.image root ⊆ p.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr (zeroAtRoot i))
  have hCard : p.roots.toFinset.card ≤ (Finset.univ.image root).card := by
    rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans degree)
  have hComplete := Finset.eq_of_subset_of_card_le hSubset hCard
  intro z
  rw [← show z ∈ p.roots.toFinset ↔ p.eval z = 0 from
    Multiset.mem_toFinset.trans (Polynomial.mem_roots nonzero), ← hComplete]
  simp [eq_comm]

/-- Exhaust the phase zeros on one marked projection-injective bank. The
candidate list is interpreted on the full complex plane and each entry names
its actual lift, or proves absence of a lift on this bank. -/
theorem phaseZeros_of_projected_candidates {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) (bank : Set X) {n : ℕ}
    (projectionInjective : InjOn curve.projection bank)
    (p : Polynomial ℂ) (root : Fin n → ℂ)
    (candidates : ∀ z, p.eval z = 0 → ∃ i, z = root i)
    (zeroImpliesCandidate : ∀ x ∈ bank, curve.phase x = 0 → p.eval (curve.projection x) = 0)
    (lift : Fin n → Option X) (keep : Fin n → Bool)
    (liftBinding : ∀ i, match lift i with
      | none => ∀ x ∈ bank, curve.projection x ≠ root i
      | some x => x ∈ bank ∧ curve.projection x = root i)
    (phaseBinding : ∀ i x, lift i = some x → (keep i = true ↔ curve.phase x = 0)) :
    {x ∈ bank | curve.phase x = 0} = {x | ∃ i, lift i = some x ∧ keep i = true} := by
  ext x
  constructor
  · rintro ⟨hx, hxzero⟩
    obtain ⟨i, hi⟩ := candidates _ (zeroImpliesCandidate x hx hxzero)
    have hl := liftBinding i
    cases h : lift i with
    | none =>
        rw [h] at hl
        exact (hl x hx hi).elim
    | some y =>
        rw [h] at hl
        have equal : x = y := projectionInjective hx hl.1 (hi.trans hl.2.symm)
        subst y
        exact ⟨i, h, (phaseBinding i x h).mpr hxzero⟩
  · rintro ⟨i, hlift, hkeep⟩
    have hl := liftBinding i
    rw [hlift] at hl
    exact ⟨hl.1, (phaseBinding i x hlift).mp hkeep⟩

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.complex_roots_eq_of_degree
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.phaseZeros_of_projected_candidates

