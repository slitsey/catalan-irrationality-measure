module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientDirection
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBox

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Complex Set Polynomial

 theorem Regular.reencode {L : Layout} {M : ℚ×ℚ} {R B D : Polynomial ℂ} {y : ℝ→ℂ}
    (hR : R.natDegree<L.radCount) (hD : D.natDegree<L.denCount) (h : Regular L M (encode L R B D) y)
    (L' : Layout) (hr : R.natDegree<L'.radCount) (hd : D.natDegree<L'.denCount) :
    Regular L' M (encode L' R B D) y := by
  refine ⟨h.normalizer_ne,h.continuous,?_,h.nonzero,?_,h.sheet⟩
  · intro t ht
    rw [blockValue_encode L' R B D .radicand hr]
    have hs := h.square t ht
    rw [blockValue_encode L R B D .radicand hR] at hs
    exact hs
  · intro t ht
    rw [blockValue_encode L' R B D .denominator hd]
    have hs := h.denominator_ne t ht
    rw [blockValue_encode L R B D .denominator hD] at hs
    exact hs

def directionCheck (rmin dmin a d : ℚ) : Bool :=
  decide (0≤rmin ∧ 0≤dmin ∧ 4*a^2≤rmin ∧ 2*d≤2*dmin^2*rmin)

/-- Chosen-amplitude direction certificate. The finite/infinity factor bounds
supply rmin,dmin; U's coefficient box supplies its rational l1 upper bound. -/
theorem Regular.direction_chosenScale {L : Layout} {M : ℚ×ℚ} {R B D : Polynomial ℂ} {y : ℝ→ℂ}
    (hR : R.natDegree<L.radCount) (hD : D.natDegree<L.denCount) (h : Regular L M (encode L R B D) y)
    (dR dB dD : Polynomial ℂ) (L' : Layout)
    (hr : R.natDegree<L'.radCount) (hd : (directionDenominator R D).natDegree<L'.denCount)
    (rmin dmin a d K : ℚ) (lo hi : Fin L'.parameterCount→ℚ)
    (hx : ∀i,(lo i : ℝ)≤encode L' R (directionNumerator R B D dR dB dD) (directionDenominator R D) i ∧
      encode L' R (directionNumerator R B D dR dB dD) (directionDenominator R D) i≤(hi i : ℝ))
    (hc : chosenBoxCheck L' lo hi a d K=true) (hf : directionCheck rmin dmin a d=true)
    (hRl : ∀t∈Icc (0 : ℝ) 1,(rmin : ℝ)≤‖R.eval (t : ℂ)‖)
    (hDl : ∀t∈Icc (0 : ℝ) 1,(dmin : ℝ)≤‖D.eval (t : ℂ)‖) :
    let x' := encode L' R (directionNumerator R B D dR dB dD) (directionDenominator R D)
    (descriptor L' M K).IsBranch x' y ∧ (descriptor L' M K).Bounded x' y ∧ (descriptor L' M K).BoundedNear x' := by
  dsimp only
  have hdir := Regular.direction_regular hR hD h dR dB dD
  have hreg := Regular.reencode (Nat.lt_succ_self _) (Nat.lt_succ_self _) hdir L' hr hd
  have hf' : 0≤rmin ∧ 0≤dmin ∧ 4*a^2≤rmin ∧ 2*d≤2*dmin^2*rmin := by simpa [directionCheck] using hf
  obtain ⟨hr0,hd0,ha,hd'⟩ := hf'
  have hr0' : 0≤(rmin : ℝ) := by exact_mod_cast hr0
  have hd0' : 0≤(dmin : ℝ) := by exact_mod_cast hd0
  have hrl : ∀t∈Icc (0 : ℝ) 1,4*(a : ℝ)^2≤‖blockValue L' .radicand
      (encode L' R (directionNumerator R B D dR dB dD) (directionDenominator R D)) t‖ := by
    intro t ht
    rw [blockValue_encode L' R (directionNumerator R B D dR dB dD) (directionDenominator R D) .radicand hr]
    change _≤‖R.eval (t : ℂ)‖
    have he : 4*(a : ℝ)^2≤(rmin : ℝ) := by exact_mod_cast ha
    exact he.trans (hRl t ht)
  have hdl : ∀t∈Icc (0 : ℝ) 1,2*(d : ℝ)≤‖blockValue L' .denominator
      (encode L' R (directionNumerator R B D dR dB dD) (directionDenominator R D)) t‖ := by
    intro t ht
    rw [blockValue_encode L' R (directionNumerator R B D dR dB dD) (directionDenominator R D) .denominator hd]
    change _≤‖(directionDenominator R D).eval (t : ℂ)‖
    have he : 2*(d : ℝ)≤2*(dmin : ℝ)^2*(rmin : ℝ) := by exact_mod_cast hd'
    have hp : 2*(dmin : ℝ)^2*(rmin : ℝ)≤2*‖D.eval (t : ℂ)‖^2*‖R.eval (t : ℂ)‖ := by
      gcongr <;> first | exact hRl t ht | exact hDl t ht
    have hv : ‖(directionDenominator R D).eval (t : ℂ)‖=2*‖D.eval (t : ℂ)‖^2*‖R.eval (t : ℂ)‖ := by
      simp [directionDenominator,norm_mul,norm_pow]
    rw [hv]
    exact he.trans hp
  have hK : 0<K := (amplitudeCheck_sound _ _ _ _ hc).2.2.1
  exact ⟨hreg.isBranch K (ne_of_gt hK),hreg.bounded_chosenBox lo hi a d K hc hx hrl hdl⟩

#print axioms Regular.direction_chosenScale
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
