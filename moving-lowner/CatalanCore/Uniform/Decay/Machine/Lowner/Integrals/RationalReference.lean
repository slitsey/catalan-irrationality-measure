module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Complex

/-- A fixed rational marked reference always exists; choosing it is finite
auxiliary data, not a new curve restriction. -/
theorem exists_normalizer {v : ℂ} (hv : v≠0) :
    ∃M : ℚ×ℚ, normalizer M≠0 ∧ 0<(v/normalizer M).re := by
  rcases lt_trichotomy 0 v.re with hp|he|hn
  · refine ⟨(1,0),?_,?_⟩
    · norm_num [normalizer]
    · simpa [normalizer] using hp
  · have hi : v.im≠0 := by
      intro hz
      apply hv
      exact Complex.ext he.symm hz
    rcases lt_or_gt_of_ne hi with hi|hi
    · refine ⟨(0,-1),?_,?_⟩
      · norm_num [normalizer]
      · simpa [normalizer,div_neg,Complex.div_I] using neg_pos.mpr hi
    · refine ⟨(0,1),?_,?_⟩
      · norm_num [normalizer]
      · simpa [normalizer,Complex.div_I] using hi
  · refine ⟨(-1,0),?_,?_⟩
    · norm_num [normalizer]
    · simpa [normalizer,div_neg] using neg_pos.mpr hn

#print axioms exists_normalizer
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
