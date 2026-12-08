module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientEncode
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBounded

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Complex Set Polynomial

noncomputable def directionNumerator (R B D dR dB dD : Polynomial ℂ) : Polynomial ℂ :=
  2*R*(dB*D-B*dD)-B*D*dR
noncomputable def directionDenominator (R D : Polynomial ℂ) : Polynomial ℂ := 2*D^2*R
noncomputable def directionLayout (R B D dR dB dD : Polynomial ℂ) : Layout :=
  ⟨R.natDegree+1,(directionNumerator R B D dR dB dD).natDegree+1,
    (directionDenominator R D).natDegree+1⟩
noncomputable def directionParameters (R B D dR dB dD : Polynomial ℂ) :
    Fin (directionLayout R B D dR dB dD).parameterCount→ℝ :=
  encode (directionLayout R B D dR dB dD) R (directionNumerator R B D dR dB dD) (directionDenominator R D)

/-- The coefficient-direction denominator is regular wherever the original
coefficient descriptor is regular. Arbitrary direction polynomials are allowed. -/
theorem Regular.direction_regular {L : Layout} {M : ℚ×ℚ} {R B D : Polynomial ℂ} {y : ℝ→ℂ}
    (hR : R.natDegree<L.radCount) (hD : D.natDegree<L.denCount)
    (h : Regular L M (encode L R B D) y) (dR dB dD : Polynomial ℂ) :
    Regular (directionLayout R B D dR dB dD) M (directionParameters R B D dR dB dD) y := by
  refine ⟨h.normalizer_ne,h.continuous,?_,h.nonzero,?_,h.sheet⟩
  · intro t ht
    have hs := h.square t ht
    rw [blockValue_encode L R B D .radicand hR] at hs
    rw [directionParameters,blockValue_encode _ _ _ _ .radicand (Nat.lt_succ_self _)]
    exact hs
  · intro t ht
    have hn := h.denominator_ne t ht
    rw [blockValue_encode L R B D .denominator hD] at hn
    change D.eval (t : ℂ)≠0 at hn
    have hr : R.eval (t : ℂ)≠0 := by
      have hs := h.square t ht
      rw [blockValue_encode L R B D .radicand hR] at hs
      exact hs ▸ mul_ne_zero (pow_ne_zero 2 h.normalizer_ne) (pow_ne_zero 2 (h.nonzero t ht))
    rw [directionParameters,blockValue_encode _ _ _ _ .denominator (Nat.lt_succ_self _)]
    change (directionDenominator R D).eval (t : ℂ)≠0
    simpa [directionDenominator] using mul_ne_zero (mul_ne_zero (show (2 : ℂ)≠0 by norm_num) (pow_ne_zero 2 hn)) hr

theorem Regular.direction_branch_bounded {L : Layout} {M : ℚ×ℚ} {R B D : Polynomial ℂ} {y : ℝ→ℂ}
    (hR : R.natDegree<L.radCount) (hD : D.natDegree<L.denCount)
    (h : Regular L M (encode L R B D) y) (dR dB dD : Polynomial ℂ) :
    ∃K : ℚ,0<K ∧
      (descriptor (directionLayout R B D dR dB dD) M K).IsBranch (directionParameters R B D dR dB dD) y ∧
      (descriptor (directionLayout R B D dR dB dD) M K).BoundedNear (directionParameters R B D dR dB dD) := by
  have hr := Regular.direction_regular hR hD h dR dB dD
  obtain ⟨K,hK,hb⟩ := hr.exists_scale_boundedNear
  exact ⟨K,hK,hr.isBranch K (ne_of_gt hK),hb⟩

#print axioms Regular.direction_branch_bounded
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
