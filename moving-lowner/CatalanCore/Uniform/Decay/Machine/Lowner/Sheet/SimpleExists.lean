module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.InfinityLimits
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimplePhysical

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

/-- The actual positive charge and physical gap for one generic Simple shape.
All field, mass, potential and free-boundary identities are proved by the construction. -/
noncomputable def simple_physical_of_shape (p : Simple.Parameters) (D : ClassDRationalDesign) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) (hd : Simple.DesignData p D)
    (hv : Simple.Shape p v) (hRight : ∀ t : ℝ, 1 ≤ t → p.N v.v t < 0)
    (hj : j < -(p.g : ℝ)) (hzero : Primitive.U v.xi v.eta p.charges j = 0)
    (hheight : 0 < j+Trace.firstMoment p.charges/2) : Simple.PhysicalData p D v j :=
  simple_physical_of_infinity p D v H hd hv hRight hj hzero hheight
    (simpleField_tendsto_zero p v H)
    (simpleField_scaled_tendsto_zero p v H (Trace.ClosedProbe.radical_balance p v hv hRight))
    (simplePotential_vertical_limit p v H (Trace.ClosedProbe.radical_balance p v hv hRight))

/-- Generic Simple physical data need only the certified scalar shape, junction
and positive end height. No charge, sheet, or potential identity is assumed. -/
theorem exists_simple_physical (p : Simple.Parameters) (D : ClassDRationalDesign) (v : Simple.Coordinates) {j : ℝ}
    (hd : Simple.DesignData p D) (hv : Simple.Shape p v)
    (hRight : ∀ t : ℝ, 1 ≤ t → p.N v.v t < 0) (hj : j < -(p.g : ℝ))
    (hzero : Primitive.U v.xi v.eta p.charges j = 0)
    (hheight : 0 < j+Trace.firstMoment p.charges/2) : Nonempty (Simple.PhysicalData p D v j) := by
  obtain ⟨C⟩ := Trace.ClosedProbe.LevelArc.exists_data p v hv hRight hj hzero hheight
  obtain ⟨H⟩ := C.exists_heightClockPair hv hRight hj hzero hheight
  exact ⟨simple_physical_of_shape p D v H hd hv hRight hj hzero hheight⟩

#print axioms simple_physical_of_shape
#print axioms exists_simple_physical
end CatalanCore.Uniform.Decay.Machine.LownerSheet
