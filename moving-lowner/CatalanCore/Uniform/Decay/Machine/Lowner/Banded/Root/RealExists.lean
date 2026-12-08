module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists.System
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root
open Set Complex Filter Topology MeasureTheory
open CatalanCore.Uniform.Decay.Class
open LownerSheet
noncomputable def realData {D : ClassDRationalDesign} (n : Numbers D) (P : PairData n) : RealData n P := by
  let b := Classical.choose (numbersRealCharge_ball n)
  let A := Classical.choose (Classical.choose_spec (numbersRealCharge_ball n))
  have hball := Classical.choose_spec (Classical.choose_spec (numbersRealCharge_ball n))
  refine {
    measure := numbersRealCharge n
    b := b
    A := A
    ball := hball
    real := numbersRealCharge_real n
    system := realSystem n
    system_real := ?_
    junction := ?_
    carrier := realSystem_charge_carrier n
    nodes_carrier := realSystem_nodes_carrier n
    transform := fun z hz => realSystem_transform n hz
    jump := ?_
    axis := ?_
    decomposition := numbersRealCharge_decomposition n }
  · intro z hz
    exact numbersIntervalSystem_supp_real n _ _ _ _ _ _ _ hz
  · exact numbersIntervalSystem_J n _ _ _ _ _ _ _
  · intro i t ht
    exact intervalLeg_jump n P i ht
  · intro x hx
    apply numbersIntervalSystem_axis n P.leg P.tip P.junction P.upper
      (intervalLeg n) (intervalDensity n) (intervalDensity_hol n) (intervalLeg_start n) (intervalLeg_finish n)
      (fun i z hz => intervalLeg_range_real n i hz) (fun i z hz => intervalLeg_arc n i hz) (intervalLeg_range n) hx
 theorem exists_realData {D : ClassDRationalDesign} (n : Numbers D) (P : PairData n) : Nonempty (RealData n P) :=
  ⟨realData n P⟩
#print axioms realData
#print axioms exists_realData
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root

