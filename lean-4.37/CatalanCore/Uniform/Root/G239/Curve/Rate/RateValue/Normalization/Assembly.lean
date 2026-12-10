module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Phases
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityConstants
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Assembly
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Complex
open CatalanCore.Uniform.Decay.Machine.RH

theorem rate_of_reference_values (C : Curve CatalanCore.GNV.g239) (J : Fin 9 → ℝ)
    (hr : (-2:ℝ)∈C.interval 1) (hc : (1/2:ℝ)∈C.interval 4) (hb : C.cb≤(1/2:ℝ))
    (hm0 : J 0=referencePotential C 0 (-2)-(C.l 0+referenceInfinityOffset 0))
    (hm2 : J 1=referencePotential C 2 (-2)-(C.l 2+referenceInfinityOffset 2))
    (hh0 : J 2=referencePotential C 0 (1/2)-(C.l 0+referenceInfinityOffset 0))
    (hh1 : J 3=referencePotential C 1 (1/2)-(C.l 1+referenceInfinityOffset 1))
    (hh2 : J 4=referencePotential C 2 (1/2)-(C.l 2+referenceInfinityOffset 2))
    (hz2 : J 5=referencePotential C 2 0-(C.l 2+referenceInfinityOffset 2))
    (hz3 : J 6=referencePotential C 3 0-(C.l 3+referenceInfinityOffset 3))
    (ho2 : J 7=referencePotential C 2 1-(C.l 2+referenceInfinityOffset 2))
    (ho3 : J 8=referencePotential C 3 1-(C.l 3+referenceInfinityOffset 3)) :
    C.rate=6322*Real.log 2+55007/2*Real.log 5+
      116*(-232*J 0+232*J 1-211*J 2-253*J 3-464*J 4-
        315*J 5-280*J 6+15*J 7+27*J 8) := by
  have hrow:=reference_row_value C hr
  have hcol:=reference_column_value C hc
  have hlens:=reference_lens_value C hb
  have hsum:=sum_infinity_constants C
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hsum
  change C.l 0+(C.l 1+(C.l 2+C.l 3))=0 at hsum
  norm_num [referenceInfinityOffset] at hm0 hh0 hh1
  norm_num at hrow hcol hlens
  simp [referencePotential,referenceInfinityOffset] at hm2 hh2 hz2 hz3 ho2
  simp [referencePotential,referenceInfinityOffset,reference_log_one_I] at ho3
  have hlog:=reference_log_one_I
  norm_num at hlog
  rw [hlog] at ho3
  norm_num at hh2
  apply g239_rate_of_path_values C (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) (J 6) (J 7) (J 8)
  · linarith
  · linarith
  · linarith
  · exact hz2.symm
  · exact hz3.symm
  · exact ho2.symm
  · linarith

#print axioms rate_of_reference_values
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

