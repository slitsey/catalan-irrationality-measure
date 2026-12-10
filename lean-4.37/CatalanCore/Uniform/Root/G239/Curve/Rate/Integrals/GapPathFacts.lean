module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathPhysical
public import CatalanCore.Uniform.Root.G239.Curve.NodeBox
public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightCheck

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

 theorem familyData_w_norm_le_two (t : NodeParameter) : ‖(familyData t).w‖≤2 := by
  have hx : nodeFamily t∈nodeIntegerCertificate.carrier :=
    ((Classical.choose_spec exists_node_family).2 t).1
  have hbd := nodePoint_bound (Fin.cons t.val (nodeFamily t))
    (nodePacked_deviation t.val (nodeFamily t) t.property hx)
  have hr := hbd 6
  have hi := hbd 7
  norm_num [nodeRadiusBound] at hr hi
  change ‖(familyData t).w.re‖≤1 at hr
  change ‖(familyData t).w.im‖≤1 at hi
  have hh := Complex.norm_le_abs_re_add_abs_im (familyData t).w
  rw [Real.norm_eq_abs] at hr hi
  linarith

 theorem pathRoot_of_physical_zero (t : NodeParameter) (input : RootInput) (s : ℝ)
    (hs : s≠1/2) (y : ℂ)
    (hzero : (familyData t).G
      (if input.transformed then (familyData t).yw+((s-1/2:ℝ):ℂ)*y else y)
      (cubicPath (familyData t).w s)=0) :
    Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) y
      (pathRootCoefficients input (familyData t) s)=0 := by
  have hh := pathRoot_physical_identity input (familyData t) (familyData_nodes t) s y
  rw [hzero] at hh
  have hx : ((s-1/2:ℝ):ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr hs
  have hm : (if input.transformed then ((s-1/2:ℝ):ℂ)^2 else 1)≠0 := by
    split_ifs
    · exact pow_ne_zero 2 hx
    · exact one_ne_zero
  exact (mul_eq_zero.mp hh.symm).resolve_left hm

 theorem scalar_cubicDerivative_path (w : ℂ) (s : ℝ) :
    Program.cubicDerivative (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) w=cubicDerivative w s := by
  norm_num [Program.cubicDerivative,scalarOperations,Operations.integer,Operations.pow,
    Powers.value,unitBases,GaussianInt.toComplex_def',cubicDerivative]
  push_cast
  ring

#print axioms familyData_w_norm_le_two
#print axioms pathRoot_of_physical_zero
#print axioms scalar_cubicDerivative_path
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


