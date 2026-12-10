module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.PowerBernstein

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem bernsteinCheck_power_lower (scale N : ℕ) (p : Kernel.Poly) (lower : ℕ)
    (h : bernsteinCheck scale N p lower=true) :
    ∀ s∈Set.Icc (0:ℝ) 1, ((lower*2*scale:ℕ):ℝ)≤
      (realPowerPolynomial (chebyshevPower (positiveChebyshev p))).eval s := by
  let cs := chebyshevPower (positiveChebyshev p)
  let ds := binomialRow N cs.length 0 1
  let D := commonDenominator N ds
  have hh := h
  dsimp only [bernsteinCheck] at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨_,hS,hN,hD⟩,hden⟩,hrows⟩ := hh
  apply realPowerPolynomial_lower cs N D (lower*2*scale) hN hD
  · intro j hj
    have hjlt : j<cs.length := Finset.mem_range.mp hj
    have hmem : Nat.choose N j∈ds := by
      change Nat.choose N j∈binomialRow N cs.length 0 1
      rw [binomialRow_zero]
      exact List.mem_ofFn.mpr ⟨⟨j,hjlt⟩,rfl⟩
    have hd : 0<Nat.choose N j ∧ D%Nat.choose N j=0 :=
      of_decide_eq_true (List.all_eq_true.mp hden _ hmem)
    exact Nat.dvd_of_mod_eq_zero hd.2
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hrows k
      (List.mem_range.mpr (Finset.mem_range.mp hk)))

#print axioms bernsteinCheck_power_lower
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
