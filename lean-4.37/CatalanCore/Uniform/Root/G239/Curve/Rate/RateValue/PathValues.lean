module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Assembly
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Assembly
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Transport
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PhysicalWeight

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory

noncomputable def ratePathAnchor : Fin 9 → ℝ := ![-2,-2,1/2,1/2,1/2,0,0,1,1]
def ratePathPower : Fin 9 → ℕ := ![1,1,1,1,1,2,2,4,4]
def ratePathSheet : Fin 9 → Fin 4 := ![0,2,0,1,2,2,3,2,3]

noncomputable def ratePathIntegral (u : Fin 9 → ℝ → ℂ) (i : Fin 9) : ℝ :=
  ∫ s in (0:ℝ)..1, (physicalWeight (5/4) (ratePathPower i) s*u i s).re

/-- Rate expressed using the nine physical compact path integrals. -/
theorem rate_eq_nine_integrals
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve CatalanCore.GNV.g239)
    (u : Fin 9 → ℝ → ℂ)
    (hu : ∀ i, ContinuousOn (u i) (Icc (0:ℝ) 1))
    (hr : (-2:ℝ)∈C.interval 1) (hc : (1/2:ℝ)∈C.interval 4) (hb : C.cb≤(1/2:ℝ))
    (hy : ∀ i s, s∈Ioo (0:ℝ) 1 →
      C.y (ratePathSheet i) (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)=
        Source.physicalReference (ratePathSheet i)
          (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)+
        (s:ℂ)^(2*ratePathPower i)*u i s) :
    C.rate=6322*Real.log 2+55007/2*Real.log 5+
      116*(-232*ratePathIntegral u 0+232*ratePathIntegral u 1-
        211*ratePathIntegral u 2-253*ratePathIntegral u 3-464*ratePathIntegral u 4-
        315*ratePathIntegral u 5-280*ratePathIntegral u 6+
        15*ratePathIntegral u 7+27*ratePathIntegral u 8) := by
  have hpower (i : Fin 9) : 0<ratePathPower i := by
    fin_cases i <;> decide
  have hanchor (i : Fin 9) : ratePathSheet i=0 ∨ ratePathSheet i=1 →
      ratePathAnchor i≠0 ∧ ratePathAnchor i≠1 := by
    fin_cases i <;> norm_num [ratePathSheet,ratePathAnchor]
  have hpath (i : Fin 9) : ratePathIntegral u i=
      referencePotential C (ratePathSheet i) (ratePathAnchor i:ℂ)-
        (C.l (ratePathSheet i)+referenceInfinityOffset (ratePathSheet i)) := by
    exact reference_path_integral C (ratePathSheet i) (ratePathAnchor i) (ratePathPower i)
      (hpower i) (hanchor i) (u i) (hu i) (hy i)
  exact rate_of_reference_values C (ratePathIntegral u) hr hc hb
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 0)
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 1)
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 2)
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 3)
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 4)
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 5)
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 6)
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 7)
    (by simpa [ratePathSheet,ratePathAnchor] using hpath 8)

#print axioms rate_eq_nine_integrals
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

