module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootError
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FamilyActiveNodeLabels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightTwoNode
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set
open CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem family_height_root_errors (t : NodeParameter)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve g239) (hCy : C.y=(familyPrepared t).y) :
    ∀ s∈Icc (0 : ℝ) 1,
    ‖nodeSheetQuotient ((familyPrepared t).y 0) (-2) (1/2) (familyData t).w s-
      heightCorrectedValue true heightZeroInput t s‖≤1/10000000000 ∧
    ‖(familyPrepared t).y 2 (nodePath (-2) (1/2) (familyData t).w s)-
      heightCorrectedValue false heightTwoInput t s‖≤1/10000000000 ∧
    ‖nodeSheetQuotient ((familyPrepared t).y 3) (-2) (1/2) (familyData t).w s-
      heightCorrectedValue true heightThreeInput t s‖≤1/10000000000 := by
  have hcheck0 : (quadraticRootPrepare unitBases 2048 unitScale 32
      (heightRootJetCoefficients true) heightZeroInput 1000000 10000000000).checked=true :=
    height_joint_facts.1
  have hcheck2 : (quadraticRootPrepare unitBases 2048 unitScale 32
      (heightRootJetCoefficients false) heightTwoInput 1000000 10000000000).checked=true :=
    height_joint_facts.2.1
  have hcheck3 : (quadraticRootPrepare unitBases 2048 unitScale 32
      (heightRootJetCoefficients true) heightThreeInput 1000000 10000000000).checked=true :=
    height_joint_facts.2.2.1
  have hstart0 : ‖familyHeightRootValue true t 0 (1/2)-inputFunction heightZeroInput.approximation (1/2)‖≤
      1/(heightZeroInput.radiusDenominator : ℝ) := by
    simpa only [familyHeightRootValue,ite_true,heightZeroInput,Nat.cast_ofNat] using
      (family_active_node_labels t).1.le
  have hstart3 : ‖familyHeightRootValue true t 3 (1/2)-inputFunction heightThreeInput.approximation (1/2)‖≤
      1/(heightThreeInput.radiusDenominator : ℝ) := by
    simpa only [familyHeightRootValue,ite_true,heightThreeInput,Nat.cast_ofNat] using
      (family_active_node_labels t).2.le
  have hstart2 : ‖familyHeightRootValue false t 2 (1/2)-inputFunction heightTwoInput.approximation (1/2)‖≤
      1/(heightTwoInput.radiusDenominator : ℝ) := by
    simpa only [familyHeightRootValue,Bool.false_eq_true,ite_false,heightTwoInput,Nat.cast_ofNat,nodePath_half,hCy] using
      (family_height_two_node_label t C hCy).le
  have h0 := family_height_root_error true heightZeroInput t 0 (by intro _; exact Or.inl rfl) hcheck0 hstart0
  have h2 := family_height_root_error false heightTwoInput t 2 (by simp) hcheck2 hstart2
  have h3 := family_height_root_error true heightThreeInput t 3 (by intro _; exact Or.inr rfl) hcheck3 hstart3
  intro s hs
  exact ⟨h0 s hs,h2 s hs,h3 s hs⟩

#print axioms family_height_root_errors
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
