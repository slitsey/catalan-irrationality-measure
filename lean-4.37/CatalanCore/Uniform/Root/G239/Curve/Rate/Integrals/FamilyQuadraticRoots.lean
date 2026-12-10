module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FamilyQuadraticSheets
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootCoordinate
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.InteriorZero
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarShift
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Complex
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def familyHeightRootValue (active : Bool) (t : NodeParameter) (k : Fin 4) (s : ℝ) : ℂ :=
  if active then nodeSheetQuotient ((familyPrepared t).y k) (-2) (1/2) (familyData t).w s
  else (familyPrepared t).y k (nodePath (-2) (1/2) (familyData t).w s)

theorem familyHeightRootValue_continuous (active : Bool) (t : NodeParameter) (k : Fin 4) :
    ContinuousOn (familyHeightRootValue active t k) (Icc (0 : ℝ) 1) := by
  cases active
  · exact family_quadratic_sheet_continuous t k
  · exact family_node_quotient_continuous t k

theorem heightPathCoefficients_length (active : Bool) (t : NodeParameter) (s : ℝ) :
    (heightPathCoefficients active (familyData t) s).length=5 := by
  cases active <;>
    simp only [heightPathCoefficients,quadraticRegular,quadraticTransformed,Program.sourceCoefficients,
      List.length_map,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]

theorem familyHeightRootValue_root_off_node (active : Bool) (t : NodeParameter) (k : Fin 4)
    (hk : active=true → k=0 ∨ k=3) (s : ℝ) (hs : s∈Icc (0 : ℝ) 1) (hsn : s≠1/2) :
    Program.horner (scalarOperations unitBases ((s-1/2 : ℝ) : ℂ)) (familyHeightRootValue active t k s)
      (heightPathCoefficients active (familyData t) s)=0 := by
  have hG := family_quadratic_sheet_root t k s hs
  cases active
  · have hp := physical_quadratic_regular_identity (familyData t) unitBases rfl (-2) (1/2) s
      ((familyPrepared t).y k (nodePath (-2) (1/2) (familyData t).w s))
    dsimp only at hp
    rw [hG] at hp
    simpa only [familyHeightRootValue,heightPathCoefficients,Bool.false_eq_true,ite_false,
      Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_div] using hp
  · have hkt := hk rfl
    have hp := physical_quadratic_path_identity (familyData t) (familyData_nodes t)
      unitBases rfl (-2) (1/2) s
      (nodeSheetQuotient ((familyPrepared t).y k) (-2) (1/2) (familyData t).w s)
    dsimp only at hp
    rw [←family_quadratic_active_reconstruct t k hkt s,hG] at hp
    have hn : ((s-1/2 : ℝ) : ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr hsn
    have hz := (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero 2 hn)
    simpa only [familyHeightRootValue,heightPathCoefficients,ite_true,
      Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_div] using hz

theorem familyHeightRootValue_shifted_root (active : Bool) (input : RootInput)
    (t : NodeParameter) (k : Fin 4) (hk : active=true → k=0 ∨ k=3) :
    ∀ s∈Icc (0 : ℝ) 1,
    let T := heightPathRootTaylor active input (familyData t) s
    let u := familyHeightRootValue active t k s-inputFunction input.approximation s
    T 0+T 1*u+T 2*u^2+T 3*u^3+T 4*u^4=0 := by
  have hU := (familyHeightRootValue_continuous active t k).sub
    (inputFunction_continuous input.approximation).continuousOn
  have hT (i : ℕ) : ContinuousOn (fun s => heightPathRootTaylor active input (familyData t) s i)
      (Icc (0 : ℝ) 1) := (heightPathRootTaylor_continuous active input (familyData t) i).continuousOn
  apply continuousOn_zero_of_except_interior (c := (1/2 : ℝ))
    (((((hT 0).add ((hT 1).mul hU)).add ((hT 2).mul (hU.pow 2))).add
      ((hT 3).mul (hU.pow 3))).add ((hT 4).mul (hU.pow 4))) (by norm_num) (by norm_num)
  intro s hs hsn
  have hh := scalar_shifted_horner unitBases ((s-1/2 : ℝ) : ℂ)
    (inputFunction input.approximation s)
    (familyHeightRootValue active t k s-inputFunction input.approximation s)
    (heightPathCoefficients active (familyData t) s) (heightPathCoefficients_length active t s)
  dsimp only at hh
  rw [show inputFunction input.approximation s+
    (familyHeightRootValue active t k s-inputFunction input.approximation s)=familyHeightRootValue active t k s by ring,
    familyHeightRootValue_root_off_node active t k hk s hs hsn] at hh
  exact hh.symm

#print axioms familyHeightRootValue_shifted_root
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
