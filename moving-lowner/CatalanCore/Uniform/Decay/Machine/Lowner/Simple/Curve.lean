module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Deficit
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Carrier
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root.Bridge
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class

structure Pilot (D : ClassDRationalDesign) (t : ValueTargets) where
  curve : Curve (ep D)
  crossing : ℝ
  frame : curve.pt=resolve D crossing
  allowed : AllowedContour D curve.pt (curve.Γ 0)
  solves : curve.Solves t.rho 1 (countError D)
  rate : (t.rate:ℝ) ≤ curve.D

/-- The single numerical-to-physical link for every simple-shape row. -/
 theorem curve_of_physical {p : Parameters} {D : ClassDRationalDesign} {b : RootBracket p}
    {r : CoordinateRanges} {d : ValueData} {t : ValueTargets} {v : Coordinates} {j : ℝ}
    (hd : DesignData p D) (hv : CertifiedValues p b r d t v j)
    (P : PhysicalData p D v j) (hloss : 0 < t.loss) : Nonempty (Pilot D t) := by
  have hg : (0:ℝ)<p.g := by exact_mod_cast p.g_pos
  have hj0 : j < 0 := by linarith [hv.junction_left]
  have hp : ∀ k : Fin D.blocks.common.n, ∀ x ∈ Icc
      ((D.blocks.common.block k).u:ℝ) ((D.blocks.common.block k).v:ℝ),
      -(t.rho:ℝ) ≤ idealGap D P.charge (level p v) x := by
    intro k x hx
    obtain ⟨hlo,hhi⟩ := hd.common_interval k
    have hx' : x ∈ Icc (0:ℝ) 1 := by simpa only [hlo,hhi,Rat.cast_zero,Rat.cast_one] using hx
    rw [P.real_trace x (by linarith [hx'.1])]
    have hm := P.probe_max x hx'
    have hu := hv.probe_upper
    change 2*potential p v v.s ≤ (t.rho:ℝ) at hu
    linarith
  have hdd : helperDeficit D (fun x : ℝ => idealGap D P.charge (level p v) x) j ≤ deficit p v j :=
    (helper_deficit p D hd v hv.shape j hv.junction_left _ P.boundary P.real_trace).le
  have hl : (0:ℝ)<t.loss := by exact_mod_cast hloss
  obtain ⟨x,C,_,_,_,_,hpt,hΓ,hS,hD⟩ := exists_solving_charge_of_support
    D P.charge P.ball P.mass (level p v) j (deficit p v j) t.rho
    hj0 P.symmetric P.boundary P.freeArc P.support P.zero hp hdd t.loss hl
  refine ⟨⟨C,x,hpt,hΓ,hS,?_⟩⟩
  rw [hD,P.ideal_rate hd hv.shape hv.junction_left hv.junction_zero,hd.mass]
  exact hv.rate_lower

/-- Construction interface: all energy and numeric conclusions are derived above. -/
def PhysicalBuilder (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (d : ValueData) (t : ValueTargets) (D : ClassDRationalDesign) : Prop :=
  ∀ (v : Coordinates) (j : ℝ), CertifiedValues p b r d t v j → Nonempty (PhysicalData p D v j)

 theorem pilot_from_builder (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (d : ValueData) (t : ValueTargets) (D : ClassDRationalDesign)
    (hc : CoordinateCertificate p b r) (hr : RightCertificate p r)
    (hn : NumericCertificate p b r d t) (hd : DesignData p D)
    (hphysical : PhysicalBuilder p b r d t D) : Nonempty (Pilot D t) := by
  obtain ⟨v,j,hv⟩ := exists_certified_values p b r d t hc hr hn
  obtain ⟨P⟩ := hphysical v j hv
  exact curve_of_physical hd hv P hn.loss_pos

 theorem Pilot.scaledDecay {D : ClassDRationalDesign} {t : ValueTargets} (P : Pilot D t) :
    HasScaledDecayD D.familyOf D.toClassDDesign.nativeScale 2 t.rate t.rho :=
  Row2.Root.curve_scaledDecay D P.curve P.crossing t.rho t.rate P.frame P.allowed P.solves P.rate

namespace Rows
 theorem row11_pilot (a : ℕ) (ha : 1≤a) (hb : a≤6)
    (hphysical : PhysicalBuilder row11 row11Bracket row11Ranges row11ValueData row11Targets (row11Design a ha hb)) :
    Nonempty (Pilot (row11Design a ha hb) row11Targets) :=
  pilot_from_builder row11 row11Bracket row11Ranges row11ValueData row11Targets _
    row11Certificate row11Right row11Numeric (row11_design a ha hb) hphysical

 theorem row15_pilot (s : ℚ) (hs : s=1/4 ∨ s=3/4)
    (hphysical : PhysicalBuilder row15 row15Bracket row15Ranges row15ValueData row15Targets (row15Design s hs)) :
    Nonempty (Pilot (row15Design s hs) row15Targets) :=
  pilot_from_builder row15 row15Bracket row15Ranges row15ValueData row15Targets _
    row15Certificate row15Right row15Numeric (row15_design s hs) hphysical
end Rows
#print axioms curve_of_physical
#print axioms Rows.row11_pilot
#print axioms Rows.row15_pilot
#print axioms Pilot.scaledDecay
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple
