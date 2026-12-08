module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Values
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.ValueInstances
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Set

/-- Numerical conclusions used by the single common curve construction. -/
structure CertifiedValues (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (d : ValueData) (t : ValueTargets) (v : Coordinates) (j : ℝ) : Prop where
  shape : Shape p v
  boxes : CoordinateBounds r v
  s_box : (b.lo:ℝ) ≤ v.s ∧ v.s ≤ b.hi
  negative : ∀ z : ℝ, 1 ≤ z → p.N v.v z < 0
  junction_box : j ∈ Ioo (d.left:ℝ) d.right
  junction_left : j < -(p.g:ℝ)
  junction_zero : Primitive.U v.xi v.eta p.charges j=0
  height : 0 < j+(p.charges.map fun q => q.2*q.1).sum/2
  D0_lower : (t.lowerD0:ℝ) ≤ simpleD0 p v
  probe_upper : 2*Primitive.U v.xi v.eta p.charges v.s ≤ t.rho
  rate_lower : (t.rate:ℝ) ≤ simpleD0 p v-(p.a:ℝ)*t.loss

 theorem exists_certified_values (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (d : ValueData) (t : ValueTargets) (hc : CoordinateCertificate p b r)
    (hr : RightCertificate p r) (hn : NumericCertificate p b r d t) :
    ∃ (v : Coordinates) (j : ℝ), CertifiedValues p b r d t v j := by
  obtain ⟨s,hs,hshape⟩ := certified_shape p b r hc
  let v := coordinates p s
  have hb := coordinate_bounds p b r hc hs
  have hs' : (b.lo:ℝ) ≤ v.s ∧ v.s ≤ b.hi := hs
  obtain ⟨hd,hp,_,_⟩ := certified_endpoints p b r d t hn v hb hs'
  obtain ⟨j,hj,hjl,hjz,hh⟩ := certified_junction p b r d t hn v hshape hb hs'
  refine ⟨v,j,⟨hshape,hb,hs',certified_negative p r v hb hr,hj,hjl,hjz,hh,hd,hp,?_⟩⟩
  have hrate : (t.rate:ℝ) ≤ (t.lowerD0:ℝ)-(p.a:ℝ)*t.loss := by exact_mod_cast hn.rate_check
  linarith

namespace Rows

def row11Targets : ValueTargets := ⟨37957518/10000000,37957517/10000000,3877707/500000,1/10^8⟩
def row15Targets : ValueTargets := ⟨3905651/1000000,78113/20000,784579/100000,1/10^8⟩

theorem row11Numeric : NumericCertificate row11 row11Bracket row11Ranges row11ValueData row11Targets := by
  refine ⟨row11D0_valid,row11U4_valid,row11U5_valid,row11U6_valid,
    (by convert row11D0_check using 1 <;> norm_num [row11Targets]),row11U4_check,row11U5_check,row11U6_check,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem row15Numeric : NumericCertificate row15 row15Bracket row15Ranges row15ValueData row15Targets := by
  refine ⟨row15D0_valid,row15U4_valid,row15U5_valid,row15U6_valid,
    row15D0_check,row15U4_check,row15U5_check,row15U6_check,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem exists_row11_values : ∃ (v : Coordinates) (j : ℝ),
    CertifiedValues row11 row11Bracket row11Ranges row11ValueData row11Targets v j :=
  exists_certified_values row11 row11Bracket row11Ranges row11ValueData row11Targets
    row11Certificate row11Right row11Numeric

theorem exists_row15_values : ∃ (v : Coordinates) (j : ℝ),
    CertifiedValues row15 row15Bracket row15Ranges row15ValueData row15Targets v j :=
  exists_certified_values row15 row15Bracket row15Ranges row15ValueData row15Targets
    row15Certificate row15Right row15Numeric

#print axioms exists_row11_values
#print axioms exists_row15_values
end Rows
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple

