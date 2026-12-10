module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightTwoNodeCentre
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PhysicalSheetSum
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SemanticInputs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem family_height_two_node_label (t : NodeParameter)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve g239)
    (hCy : C.y = (familyPrepared t).y) :
    ‖C.y 2 (familyData t).w-inputFunction heightTwoU (1/2)‖ < 1/100 := by
  let w := (familyData t).w
  let y := (familyData t).yw
  let tr : ℂ → ℂ := fun z => (18:ℂ)/232/(z-1)-(665:ℂ)/232/z
  have hsum := physical_sheet_sum C (show 0 < w.im by
    dsimp [w]; linarith [familyData_im t])
  have hs : C.y 0 w+C.y 1 w+C.y 2 w+C.y 3 w=tr w := by
    convert hsum using 1 <;> norm_num [tr,g239]
  have hn := (familyPrepared t).sheets.node
  rw [familyPrepared_data] at hn
  have h0 : C.y 0 w=y := by rw [hCy]; exact hn.1
  have h3 : C.y 3 w=y := by rw [hCy]; exact hn.2
  obtain ⟨u0,u3,_,_,hencl,_⟩ := family_sheet_enclosures t
  have hold : ‖C.y 1 w-inputFunction oneU (1/2)‖ ≤ 1/10000 := by
    have hh := (hencl (1/2) (by constructor <;> norm_num)).2.1
    simpa only [cubicPath_half,oneApprox,← hCy] using hh
  have htrace : ‖tr w-tr heightNodeCentre‖ ≤ 8/1000000 := by
    simpa only [tr, mul_one_div] using height_two_trace_change w heightNodeCentre (1/1000000)
      height_two_centre_label.1 height_two_centre_label.2.1
      (family_height_node_centre_small t) (by norm_num)
  have hy : ‖2*(y-nodeYwCentre)‖ ≤ 2/1000000 := by
    rw [norm_mul,Complex.norm_two]
    have hh : ‖y-nodeYwCentre‖ ≤ 1/1000000 := family_yw_centre_small t
    linarith
  have he : C.y 2 w-inputFunction heightTwoU (1/2) =
      (tr w-tr heightNodeCentre)-(C.y 1 w-inputFunction oneU (1/2))-
        2*(y-nodeYwCentre)-
        (inputFunction oneU (1/2)+inputFunction heightTwoU (1/2)+2*nodeYwCentre-
          tr heightNodeCentre) := by
    rw [h0,h3] at hs
    linear_combination hs
  rw [he]
  have hnorm := norm_sub_le
    ((tr w-tr heightNodeCentre)-(C.y 1 w-inputFunction oneU (1/2))-2*(y-nodeYwCentre))
    (inputFunction oneU (1/2)+inputFunction heightTwoU (1/2)+2*nodeYwCentre-tr heightNodeCentre)
  have hnorm2 := norm_sub_le
    ((tr w-tr heightNodeCentre)-(C.y 1 w-inputFunction oneU (1/2))) (2*(y-nodeYwCentre))
  have hnorm3 := norm_sub_le (tr w-tr heightNodeCentre) (C.y 1 w-inputFunction oneU (1/2))
  have hc := height_two_centre_label.2.2
  change ‖inputFunction oneU (1/2)+inputFunction heightTwoU (1/2)+2*nodeYwCentre-
    tr heightNodeCentre‖ ≤ 1/200 at hc
  linarith

#print axioms family_height_two_node_label
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
