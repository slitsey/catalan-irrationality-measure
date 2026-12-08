module

public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmAffineDesign
public import CatalanCore.Uniform.Root.ClassD.Descriptors

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.ClassD

open CatalanCore.Uniform.Content.Generic.HOL

private def planeWeights (s : ℚ) : List (ℚ × ℕ × (ℚ × ℚ)) :=
  [(s, 1, (1, 0)), (1/2, 1, (0, 1)), (1, 1, (-1, -1))]

/-- The translated L(2,χ₋₃)–π² plane, with the recorded third phase. -/
def chiThreeAffinePlane (s : ℚ) : TranslatedArmAffineDesign :=
  let D := chiThreePi2PlaneArm s 0
  ⟨planeWeights s, D.modes, D.stride, D.depth⟩

/-- The translated trigamma fifths–π² plane at the recorded fifth phase. -/
def trigammaFifthsAffinePlane (a : ℕ) : TranslatedArmAffineDesign :=
  let D := trigammaFifthsPi2PlaneArm a 0
  ⟨planeWeights ((a : ℚ) / 5), D.modes, D.stride, D.depth⟩

theorem chiThreeAffinePlane_specialize (s T : ℚ) :
    (chiThreeAffinePlane s).specialize T = chiThreePi2PlaneArm s T := by
  have h : (-1 : ℚ) + (-1) * T = -1 - T := by ring
  simp only [chiThreeAffinePlane, TranslatedArmAffineDesign.specialize, planeWeights,
    List.map_cons, List.map_nil, zero_mul, one_mul, add_zero, zero_add, h]
  rfl

theorem trigammaFifthsAffinePlane_specialize (a : ℕ) (T : ℚ) :
    (trigammaFifthsAffinePlane a).specialize T = trigammaFifthsPi2PlaneArm a T := by
  have h : (-1 : ℚ) + (-1) * T = -1 - T := by ring
  simp only [trigammaFifthsAffinePlane, TranslatedArmAffineDesign.specialize, planeWeights,
    List.map_cons, List.map_nil, zero_mul, one_mul, add_zero, zero_add, h]
  rfl

theorem chiThreeAffinePlane_covers (s : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    (chiThreeAffinePlane s).SimpleCovers := by
  rcases hs with hs | hs <;> subst s <;> decide +kernel

theorem trigammaFifthsAffinePlane_covers (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4) :
    (trigammaFifthsAffinePlane a).SimpleCovers := by
  interval_cases a <;> decide +kernel

private theorem preserves_plane_support (A : TranslatedArmAffineDesign) (s T : ℚ)
    (h : A.collectedTerms = planeWeights s) :
    A.PreservesSupport T ↔ T ≠ 0 ∧ T ≠ -1 := by
  have hz : (-1 : ℚ) + -T = 0 ↔ T = -1 := by
    constructor <;> intro h <;> linarith
  unfold TranslatedArmAffineDesign.PreservesSupport
  rw [h]
  simp [planeWeights, hz]

theorem chiThreeAffinePlane_preservesSupport (s T : ℚ) (hs : s = 1/3 ∨ s = 2/3) :
    (chiThreeAffinePlane s).PreservesSupport T ↔ T ≠ 0 ∧ T ≠ -1 := by
  apply preserves_plane_support (s := s)
  rcases hs with hs | hs <;> subst s <;> decide +kernel

theorem trigammaFifthsAffinePlane_preservesSupport (a : ℕ) (T : ℚ)
    (ha : 1 ≤ a) (hb : a ≤ 4) :
    (trigammaFifthsAffinePlane a).PreservesSupport T ↔ T ≠ 0 ∧ T ≠ -1 := by
  apply preserves_plane_support (s := (a : ℚ) / 5)
  interval_cases a <;> decide +kernel

#print axioms chiThreeAffinePlane_specialize
#print axioms trigammaFifthsAffinePlane_specialize
#print axioms chiThreeAffinePlane_preservesSupport
#print axioms trigammaFifthsAffinePlane_preservesSupport

end CatalanCore.Uniform.ClassD
