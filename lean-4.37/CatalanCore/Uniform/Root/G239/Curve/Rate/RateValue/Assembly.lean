module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.Values

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

/-- The seven independent regularized integral coordinates in the rate. -/
theorem rate_from_integral_coordinates {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (hP : Admissible P) :
    C.rate = (P.n0 : ℝ)/2 * (
      P.n0*((C.l 0-C.l 2)+(C.l 2-C.l 3)) +
      P.g0*(C.l 1-C.l 0) - (P.n0-P.g0 : ℕ)*Real.log 2 -
      (P.n0+P.b0+P.q0+P.g0+P.h0 : ℕ)*((C.g 2 0).re-C.l 2) -
      (P.n0+P.q0+P.g0+P.h0 : ℕ)*((C.g 3 0).re-C.l 3) +
      (P.q0+P.h0 : ℕ)*((C.g 3 1).re-C.l 3) +
      P.h0*((C.g 2 1).re-C.l 2)) := by
  have hgn : P.g0 ≤ P.n0 := by have := hP.2.2.2.2; omega
  rw [CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.rate_from_values]
  rw [Nat.cast_sub hgn]
  push_cast
  ring

/-- Nine physical path integrals, after cancelling all normalization terms. -/
theorem g239_rate_of_path_values
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve CatalanCore.GNV.g239)
    (Jm0 Jm2 Jh0 Jh1 Jh2 Jz2 Jz3 Jo2 Jo3 : ℝ)
    (hA : C.l 0-C.l 2=89/464*Real.log 5+21/232*Real.log 2-Jm0+Jm2)
    (hB : C.l 2-C.l 3=279/232*Real.log 2+184/232*Real.log 5-Jh0-Jh1-2*Jh2)
    (hD : C.l 1-C.l 0=95/232*Real.log 5-Real.log 2-Jh1+Jh0)
    (hE0 : (C.g 2 0).re-C.l 2=Jz2)
    (hF0 : (C.g 3 0).re-C.l 3=Jz3)
    (hE1 : (C.g 2 1).re-C.l 2=Jo2)
    (hF1 : (C.g 3 1).re-C.l 3=Jo3-1/2*Real.log 2) :
    C.rate=6322*Real.log 2+55007/2*Real.log 5+
      116*(-232*Jm0+232*Jm2-211*Jh0-253*Jh1-464*Jh2-
        315*Jz2-280*Jz3+15*Jo2+27*Jo3) := by
  rw [rate_from_integral_coordinates C CatalanCore.GNV.g239_admissible,
    hA,hB,hD,hE0,hF0,hE1,hF1]
  norm_num [CatalanCore.GNV.g239]
  <;> ring

#print axioms g239_rate_of_path_values
#print axioms rate_from_integral_coordinates
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

