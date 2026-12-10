module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.DataBindings
public import CatalanCore.Uniform.Root.G239.Curve.Loop.AffineCoordinates

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve

noncomputable def loopIndex (i : Fin 8) : Fin 10 := (![0,1,2,3,6,7,8,9] : Fin 8 → Fin 10) i
noncomputable def boxCentre (i : Fin 8) : ℝ := (unitCentre[(loopIndex i).val]!:ℝ)/(unitScale:ℝ)
noncomputable def boxRadius (i : Fin 8) : ℝ :=
  (if i=0 then 1 else 5)*(familyDelta:ℝ)/(unitScale:ℝ)
noncomputable def familyCoordinate (t : NodeParameter) (i : Fin 8) : ℝ :=
  (Fin.cons t.val (nodeFamily t) : Fin 10 → ℝ) (loopIndex i)

theorem familyCoordinate_bound (t : NodeParameter) (i : Fin 8) :
    |familyCoordinate t i-boxCentre i|≤boxRadius i := by
  have hx : nodeFamily t∈nodeIntegerCertificate.carrier :=
    ((Classical.choose_spec exists_node_family).2 t).1
  have hh := nodePacked_deviation t.val (nodeFamily t) t.property hx (loopIndex i)
  have hw : nodeWeight (loopIndex i)=(if i=0 then 1 else 5) := by fin_cases i <;> rfl
  rw [hw,Real.norm_eq_abs] at hh
  simpa only [familyCoordinate,boxCentre,boxRadius,nodeCentreCoordinate,
    ← unitCentre_node,← unitScale_node,← familyDelta_node,Int.cast_natCast,Nat.cast_ite,
    Nat.cast_one,Nat.cast_ofNat,mul_div_assoc] using hh

theorem exists_family_box_coordinates (t : NodeParameter) :
    ∃ η : Fin 8 → ℝ, (∀ i, |η i|≤1) ∧
      ∀ i, familyCoordinate t i=boxCentre i+η i*boxRadius i := by
  apply exists_unit_box_coordinates (familyCoordinate t) boxCentre boxRadius
  · intro i
    have hs : (0:ℝ)<unitScale := by exact_mod_cast unitScale_pos
    have hd : (0:ℝ)<familyDelta := by exact_mod_cast familyDelta_pos
    unfold boxRadius
    split_ifs <;> positivity
  · exact familyCoordinate_bound t

#print axioms exists_family_box_coordinates
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
