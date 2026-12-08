module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.InfinityLimits.Potential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleRepresentation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Balance
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Filter Topology
open CatalanCore.Uniform.Decay.Machine.Lowner

 theorem simpleField_tendsto_zero (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) :
    Tendsto (simpleField p v H) (cocompact ℂ) (𝓝 0) :=
  reflected_physicalField_tendsto_zero H.geometry.leg v.xi j p.charges H.eta_pos

 theorem simpleField_scaled_tendsto_zero (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j)
    (hR : Primitive.radicalMoment v.xi v.eta p.charges=0) :
    Tendsto (fun z=>z*simpleField p v H z) (cocompact ℂ) (𝓝 0) :=
  scaled_reflected_physicalField_tendsto_zero H.geometry.leg v.xi j p.charges H.eta_pos hR

 theorem simplePotential_vertical_limit (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j)
    (hR : Primitive.radicalMoment v.xi v.eta p.charges=0) (x : ℝ) :
    Tendsto (fun y=>reflectedPotential H.geometry.leg v.xi v.eta j
      (Trace.potential v.xi v.eta p.charges) (LownerField.vertical x y)-2*Real.pi*y)
      atTop (𝓝 (-2*Primitive.L v.xi v.eta p.charges)) :=
  reflectedPotential_vertical_limit H.geometry.leg v.xi j p.charges H.eta_pos H.geometry.tip H.junction hR x

 theorem simple_infinity_limits (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j)
    (hR : Primitive.radicalMoment v.xi v.eta p.charges=0) :
    Tendsto (simpleField p v H) (cocompact ℂ) (𝓝 0) ∧
    Tendsto (fun z=>z*simpleField p v H z) (cocompact ℂ) (𝓝 0) ∧
    ∀ x : ℝ,Tendsto (fun y=>reflectedPotential H.geometry.leg v.xi v.eta j
      (Trace.potential v.xi v.eta p.charges) (LownerField.vertical x y)-2*Real.pi*y)
      atTop (𝓝 (-2*Primitive.L v.xi v.eta p.charges)) :=
  ⟨simpleField_tendsto_zero p v H,simpleField_scaled_tendsto_zero p v H hR,simplePotential_vertical_limit p v H hR⟩

 theorem simple_infinity_limits_of_shape (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) (hv : Simple.Shape p v)
    (hRight : ∀ t : ℝ,1≤t → p.N v.v t<0) :
    Tendsto (simpleField p v H) (cocompact ℂ) (𝓝 0) ∧
    Tendsto (fun z=>z*simpleField p v H z) (cocompact ℂ) (𝓝 0) ∧
    ∀ x : ℝ,Tendsto (fun y=>reflectedPotential H.geometry.leg v.xi v.eta j
      (Trace.potential v.xi v.eta p.charges) (LownerField.vertical x y)-2*Real.pi*y)
      atTop (𝓝 (-2*Primitive.L v.xi v.eta p.charges)) :=
  simple_infinity_limits p v H (Trace.ClosedProbe.radical_balance p v hv hRight)

#print axioms simpleField_tendsto_zero
#print axioms simpleField_scaled_tendsto_zero
#print axioms simplePotential_vertical_limit
#print axioms simple_infinity_limits_of_shape
end CatalanCore.Uniform.Decay.Machine.LownerSheet

