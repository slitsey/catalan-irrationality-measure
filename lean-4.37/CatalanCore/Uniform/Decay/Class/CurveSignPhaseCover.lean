module

public import CatalanCore.Uniform.Decay.Class.CurveSignPhaseLift
public import CatalanCore.Uniform.Decay.Class.CurveSignRealRootCheck

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Set
open CatalanCore.Uniform.Decay.CurveSign

/-- A checked scalar sign for the exact squared norm of the phase gives its
zero flag, including exact zero receipts. -/
theorem phaseZero_of_checked_normSq {z : ℂ} {enclosure : RatInterval} {sgn : SignType}
    (checked : enclosure.signCheck sgn = true)
    (contains : enclosure.Contains (Complex.normSq z)) :
    sgn = 0 ↔ z = 0 := by
  rw [← RatInterval.signCheck_sound checked contains, sign_eq_zero_iff, Complex.normSq_eq_zero]

/-- The projection-injective bank lists and the explicitly marked exceptional
points exhaust the normalized interior phase zeros. -/
theorem phaseZeros_of_marked_cover {X : Type*} [TopologicalSpace X]
    (curve : SolvedMarkedCurve X) {nb ne : ℕ}
    (bank : Fin nb → Set X) (exceptional : Fin ne → X)
    (bankInterior : ∀ i, bank i ⊆ curve.interior)
    (exceptionalInterior : ∀ j, exceptional j ∈ curve.interior)
    (cover : ∀ x ∈ curve.interior, (∃ i, x ∈ bank i) ∨ ∃ j, x = exceptional j)
    (entries : Fin nb → Set X) (entriesFinite : ∀ i, (entries i).Finite)
    (bankReading : ∀ i, {x ∈ bank i | curve.phase x = 0} = entries i)
    (exceptionalKeep : Fin ne → Bool)
    (exceptionalReading : ∀ j, exceptionalKeep j = true ↔ curve.phase (exceptional j) = 0) :
    curve.phaseZeros =
      (⋃ i, entries i) ∪ {x | ∃ j, x = exceptional j ∧ exceptionalKeep j = true} ∧
      curve.phaseZeros.Finite := by
  have equality : curve.phaseZeros =
      (⋃ i, entries i) ∪ {x | ∃ j, x = exceptional j ∧ exceptionalKeep j = true} := by
    ext x
    constructor
    · rintro ⟨inside, phaseZero⟩
      rcases cover x inside with ⟨i, hi⟩ | ⟨j, rfl⟩
      · apply Or.inl
        refine mem_iUnion.mpr ⟨i, ?_⟩
        rw [← bankReading i]
        exact ⟨hi, phaseZero⟩
      · exact Or.inr ⟨j, rfl, (exceptionalReading j).mpr phaseZero⟩
    · rintro (h | ⟨j, rfl, hkeep⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        rw [← bankReading i] at hi
        exact ⟨bankInterior i hi.1, hi.2⟩
      · exact ⟨exceptionalInterior j, (exceptionalReading j).mp hkeep⟩
  have finiteExceptional :
      {x | ∃ j, x = exceptional j ∧ exceptionalKeep j = true}.Finite := by
    refine (finite_range exceptional).subset ?_
    rintro _ ⟨j, rfl, _⟩
    exact mem_range_self j
  refine ⟨equality, ?_⟩
  rw [equality]
  exact (finite_iUnion entriesFinite).union finiteExceptional

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.phaseZero_of_checked_normSq
#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.phaseZeros_of_marked_cover

