module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.ChosenReverse
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.ChosenDirection
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactorBounds

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set Polynomial

noncomputable def orientPolynomial (reversed : Bool) (p : Polynomial ℂ) : Polynomial ℂ :=
  if reversed then Coefficients.reversePolynomial p else p
 theorem orientPolynomial_degree_le (reversed : Bool) (p : Polynomial ℂ) :
    (orientPolynomial reversed p).natDegree≤p.natDegree := by
  cases reversed <;> simp [orientPolynomial,Coefficients.reversePolynomial_degree_le]

namespace FiniteFactors
noncomputable def orientedBranch (g : FiniteFactors) (m : ℕ) (reversed : Bool) (M : ℚ×ℚ) (t : ℝ) : ℂ :=
  g.radical m (if reversed then 1-t else t)/Coefficients.normalizer M

 theorem oriented_regular (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m) (reversed : Bool)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) (hB : B.natDegree<L.numCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re) :
    Coefficients.Regular L M (Coefficients.encode L (orientPolynomial reversed (g.radicandPolynomial m))
      (orientPolynomial reversed B) (orientPolynomial reversed (g.denominatorPolynomial m)))
      (g.orientedBranch m reversed M) := by
  have hreg := encoded_regular g h m hm L B M hR hD hM hs
  cases reversed
  · change Coefficients.Regular L M (Coefficients.encode L (g.radicandPolynomial m) B (g.denominatorPolynomial m))
      (fun t=>g.radical m t/Coefficients.normalizer M)
    exact hreg
  · change Coefficients.Regular L M (Coefficients.encode L (Coefficients.reversePolynomial (g.radicandPolynomial m))
      (Coefficients.reversePolynomial B) (Coefficients.reversePolynomial (g.denominatorPolynomial m)))
      (fun t=>g.radical m (1-t)/Coefficients.normalizer M)
    exact Coefficients.Regular.encoded_time_reverse hR hB hD hreg

 theorem oriented_factor_bounds (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m) (reversed : Bool)
    (Alo ηlo Qhi gap ρ : ℚ) (hA : 0<Alo) (hη : 0<ηlo) (hQ : 0<Qhi) (hρ : 0<ρ)
    (hc : ρ*Qhi≤ηlo*gap) (hb : g.FactorBox Alo ηlo Qhi gap)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    (g.radicandLower Alo ηlo ρ : ℝ)≤‖(orientPolynomial reversed (g.radicandPolynomial m)).eval (t : ℂ)‖ ∧
      (g.denominatorLower ηlo ρ : ℝ)≤‖(orientPolynomial reversed (g.denominatorPolynomial m)).eval (t : ℂ)‖ := by
  cases reversed
  · simpa only [orientPolynomial,Bool.false_eq_true,ite_false,radicandPolynomial_eval,denominatorPolynomial_eval] using
      rational_factor_bounds g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hc hb ht
  · exact rational_factor_bounds_reversed g h m hm Alo ηlo Qhi gap ρ hA hη hQ hρ hc hb ht

/-- Every direction is certified by finite factor/box checks, in either time
orientation. No whole-path bound is assumed in this theorem. -/
theorem chosen_direction_certificate (g : FiniteFactors) (h : g.Valid) (m : ℕ) (hm : 0<m) (reversed : Bool)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (dR dB dD : Polynomial ℂ) (L' : Coefficients.Layout)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) (hB : B.natDegree<L.numCount)
    (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hr : (orientPolynomial reversed (g.radicandPolynomial m)).natDegree<L'.radCount)
    (hd : (Coefficients.directionDenominator (orientPolynomial reversed (g.radicandPolynomial m))
      (orientPolynomial reversed (g.denominatorPolynomial m))).natDegree<L'.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (K Alo ηlo Qhi gap ρ a d : ℚ) (lo hi : Fin L'.parameterCount→ℚ)
    (hx : ∀i,(lo i : ℝ)≤Coefficients.encode L' (orientPolynomial reversed (g.radicandPolynomial m))
      (Coefficients.directionNumerator (orientPolynomial reversed (g.radicandPolynomial m))
        (orientPolynomial reversed B) (orientPolynomial reversed (g.denominatorPolynomial m)) dR dB dD)
      (Coefficients.directionDenominator (orientPolynomial reversed (g.radicandPolynomial m))
        (orientPolynomial reversed (g.denominatorPolynomial m))) i ∧
      Coefficients.encode L' (orientPolynomial reversed (g.radicandPolynomial m))
      (Coefficients.directionNumerator (orientPolynomial reversed (g.radicandPolynomial m))
        (orientPolynomial reversed B) (orientPolynomial reversed (g.denominatorPolynomial m)) dR dB dD)
      (Coefficients.directionDenominator (orientPolynomial reversed (g.radicandPolynomial m))
        (orientPolynomial reversed (g.denominatorPolynomial m))) i≤(hi i : ℝ))
    (hf : g.factorCheck Alo ηlo Qhi gap ρ 0 0=true) (hb : g.FactorBox Alo ηlo Qhi gap)
    (hc : Coefficients.chosenBoxCheck L' lo hi a d K=true)
    (hv : Coefficients.directionCheck (g.radicandLower Alo ηlo ρ) (g.denominatorLower ηlo ρ) a d=true) :
    let R := orientPolynomial reversed (g.radicandPolynomial m)
    let B' := orientPolynomial reversed B
    let D := orientPolynomial reversed (g.denominatorPolynomial m)
    let x := Coefficients.encode L' R (Coefficients.directionNumerator R B' D dR dB dD) (Coefficients.directionDenominator R D)
    (Coefficients.descriptor L' M K).IsBranch x (g.orientedBranch m reversed M) ∧
      (Coefficients.descriptor L' M K).Bounded x (g.orientedBranch m reversed M) ∧
      (Coefficients.descriptor L' M K).BoundedNear x := by
  have hf' : 0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<gap ∧ 0<ρ ∧ ρ*Qhi≤ηlo*gap ∧
      4*(0 : ℚ)^2≤g.radicandLower Alo ηlo ρ ∧ 2*(0 : ℚ)≤g.denominatorLower ηlo ρ := by simpa [factorCheck] using hf
  obtain ⟨hA,hη,hQ,hgap,hρ,hprod,_,_⟩ := hf'
  have hreg := oriented_regular g h m hm reversed L B M hR hB hD hM hs
  exact Coefficients.Regular.direction_chosenScale ((orientPolynomial_degree_le _ _).trans_lt hR)
    ((orientPolynomial_degree_le _ _).trans_lt hD) hreg dR dB dD L' hr hd
    (g.radicandLower Alo ηlo ρ) (g.denominatorLower ηlo ρ) a d K lo hi hx hc hv
    (fun t ht=>(oriented_factor_bounds g h m hm reversed Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).1)
    (fun t ht=>(oriented_factor_bounds g h m hm reversed Alo ηlo Qhi gap ρ hA hη hQ hρ hprod hb ht).2)
end FiniteFactors

namespace InfinityFactors
 theorem chosen_direction_certificate (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (L : Coefficients.Layout) (B : Polynomial ℂ) (M : ℚ×ℚ) (dR dB dD : Polynomial ℂ) (L' : Coefficients.Layout)
    (hR : (g.radicandPolynomial m).natDegree<L.radCount) (hD : (g.denominatorPolynomial m).natDegree<L.denCount)
    (hr : (g.radicandPolynomial m).natDegree<L'.radCount)
    (hd : (Coefficients.directionDenominator (g.radicandPolynomial m) (g.denominatorPolynomial m)).natDegree<L'.denCount)
    (hM : Coefficients.normalizer M≠0) (hs : 0<(g.radical m (1/2)/Coefficients.normalizer M).re)
    (K Alo ηlo Qhi ρ a d : ℚ) (lo hi : Fin L'.parameterCount→ℚ)
    (hx : ∀i,(lo i : ℝ)≤Coefficients.encode L' (g.radicandPolynomial m)
      (Coefficients.directionNumerator (g.radicandPolynomial m) B (g.denominatorPolynomial m) dR dB dD)
      (Coefficients.directionDenominator (g.radicandPolynomial m) (g.denominatorPolynomial m)) i ∧
      Coefficients.encode L' (g.radicandPolynomial m)
      (Coefficients.directionNumerator (g.radicandPolynomial m) B (g.denominatorPolynomial m) dR dB dD)
      (Coefficients.directionDenominator (g.radicandPolynomial m) (g.denominatorPolynomial m)) i≤(hi i : ℝ))
    (hf : g.factorCheck Alo ηlo Qhi ρ 0 0=true) (hb : g.FactorBox Alo ηlo Qhi)
    (hc : Coefficients.chosenBoxCheck L' lo hi a d K=true)
    (hv : Coefficients.directionCheck (g.radicandLower Alo ρ) (g.denominatorLower ρ) a d=true) :
    let x := Coefficients.encode L' (g.radicandPolynomial m)
      (Coefficients.directionNumerator (g.radicandPolynomial m) B (g.denominatorPolynomial m) dR dB dD)
      (Coefficients.directionDenominator (g.radicandPolynomial m) (g.denominatorPolynomial m))
    (Coefficients.descriptor L' M K).IsBranch x (fun t=>g.radical m t/Coefficients.normalizer M) ∧
      (Coefficients.descriptor L' M K).Bounded x (fun t=>g.radical m t/Coefficients.normalizer M) ∧
      (Coefficients.descriptor L' M K).BoundedNear x := by
  have hf' : 0<Alo ∧ 0<ηlo ∧ 0<Qhi ∧ 0<ρ ∧ ρ*Qhi≤ηlo ∧
      4*(0 : ℚ)^2≤g.radicandLower Alo ρ ∧ 2*(0 : ℚ)≤g.denominatorLower ρ := by simpa [factorCheck] using hf
  obtain ⟨hA,hη,hQ,hρ,hprod,_,_⟩ := hf'
  have hreg := encoded_regular_layout g h m hm L B M hR hD hM hs
  apply Coefficients.Regular.direction_chosenScale hR hD hreg dR dB dD L' hr hd
    (g.radicandLower Alo ρ) (g.denominatorLower ρ) a d K lo hi hx hc hv
  · intro t ht
    rw [radicandPolynomial_eval]
    exact (rational_factor_bounds g h m hm Alo ηlo Qhi ρ hA hη hQ hρ hprod hb ht).1
  · intro t ht
    rw [denominatorPolynomial_eval]
    exact (rational_factor_bounds g h m hm Alo ηlo Qhi ρ hA hη hQ hρ hprod hb ht).2
end InfinityFactors

#print axioms FiniteFactors.chosen_direction_certificate
#print axioms InfinityFactors.chosen_direction_certificate
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
