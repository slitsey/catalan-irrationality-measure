module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRootContinuity
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootFamily
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarShift

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.GNV
open Set

theorem pathRootCoefficients_length (input : RootInput) (d : AlgebraicData g239) (s : ℝ) :
    (pathRootCoefficients input d s).length=5 := by
  unfold pathRootCoefficients
  split_ifs
  · simp only [Program.transformedCoefficients,List.length_map,List.length_cons,List.length_nil]
  · simp only [Program.regularCoefficients,List.length_map,Program.sourceCoefficients,List.length_cons,List.length_nil]

theorem pathRoot_correction_strict (input : RootInput)
    (hcheck : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets input=true)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0) (t : NodeParameter) :
    ∃ e : Icc (0:ℝ) 1 → ℂ, Continuous e ∧
      (∀ s, ‖e s‖<1/(input.radiusDenominator:ℝ)) ∧
      ∀ s : Icc (0:ℝ) 1,
        Program.horner (scalarOperations unitBases ((s.val-1/2:ℝ):ℂ))
          (inputFunction input.approximation s.val+e s) (pathRootCoefficients input (familyData t) s.val)=0 ∧
        ∀ y : ℂ, ‖y-inputFunction input.approximation s.val‖≤1/(input.radiusDenominator:ℝ) →
          Program.horner (scalarOperations unitBases ((s.val-1/2:ℝ):ℂ)) y
            (pathRootCoefficients input (familyData t) s.val)=0 →
          y=inputFunction input.approximation s.val+e s := by
  have hr : (0:ℝ)≤1/(input.radiusDenominator:ℝ) := by positivity
  let A := fun s : Icc (0:ℝ) 1 => pathRootTaylor input (familyData t) s.val 0
  let B := fun s : Icc (0:ℝ) 1 => pathRootTaylor input (familyData t) s.val 1
  let C := fun s : Icc (0:ℝ) 1 => pathRootTaylor input (familyData t) s.val 2
  let D := fun s : Icc (0:ℝ) 1 => pathRootTaylor input (familyData t) s.val 3
  let E := fun s : Icc (0:ℝ) 1 => pathRootTaylor input (familyData t) s.val 4
  have hb (s : Icc (0:ℝ) 1) := pathRoot_newton_strict input hcheck hbitsU hbitsJ t s.val s.property
  have hc (i : ℕ) : Continuous (fun s : Icc (0:ℝ) 1 => pathRootTaylor input (familyData t) s.val i) :=
    (pathRootTaylor_continuous input (familyData t) i).comp continuous_subtype_val
  have hbound : ∀ s, 2*‖C s‖*(1/(input.radiusDenominator:ℝ))+
      3*‖D s‖*(1/(input.radiusDenominator:ℝ))^2+4*‖E s‖*(1/(input.radiusDenominator:ℝ))^3≤
        ((1/2:NNReal):ℝ)*‖B s‖ := by
    intro s
    simpa [B,C,D,E] using (hb s).2.2
  have hres : ∀ s, ‖A s/B s‖≤(1-((1/2:NNReal):ℝ))*(1/(input.radiusDenominator:ℝ)) := by
    intro s
    norm_num
    simpa [A,B,norm_div] using (hb s).2.1.le
  obtain ⟨e,he,hsize,hzero,herror,hunique⟩ := continuous_quartic_correction A B C D E
    (1/(input.radiusDenominator:ℝ)) (1/2:NNReal) (hc 0) (hc 1) (hc 2) (hc 3) (hc 4)
      hr (fun s => (hb s).1) (by norm_num) hbound hres
  have hsizeStrict (s : Icc (0:ℝ) 1) : ‖e s‖<1/(input.radiusDenominator:ℝ) := by
    have herr := herror s
    have hreslt := (hb s).2.1
    norm_num [A,B,norm_div] at herr hreslt
    have hscaled := (le_div_iff₀ (by norm_num : (0:ℝ)<1/2)).mp herr
    rw [one_div]
    linarith
  refine ⟨e,he,hsizeStrict,?_⟩
  intro s
  constructor
  · rw [scalar_shifted_horner unitBases ((s.val-1/2:ℝ):ℂ) (inputFunction input.approximation s.val)
      (e s) (pathRootCoefficients input (familyData t) s.val) (pathRootCoefficients_length input (familyData t) s.val)]
    exact hzero s
  · intro y hy hyr
    have hshift := scalar_shifted_horner unitBases ((s.val-1/2:ℝ):ℂ) (inputFunction input.approximation s.val)
      (y-inputFunction input.approximation s.val) (pathRootCoefficients input (familyData t) s.val)
      (pathRootCoefficients_length input (familyData t) s.val)
    dsimp only at hshift
    rw [show inputFunction input.approximation s.val+(y-inputFunction input.approximation s.val)=y by ring,hyr] at hshift
    have hsame := hunique s (y-inputFunction input.approximation s.val) hy hshift.symm
    linear_combination hsame

theorem pathRoot_correction (input : RootInput)
    (hcheck : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets input=true)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0) (t : NodeParameter) :
    ∃ e : Icc (0:ℝ) 1 → ℂ, Continuous e ∧
      (∀ s, ‖e s‖≤1/(input.radiusDenominator:ℝ)) ∧
      ∀ s : Icc (0:ℝ) 1,
        Program.horner (scalarOperations unitBases ((s.val-1/2:ℝ):ℂ))
          (inputFunction input.approximation s.val+e s) (pathRootCoefficients input (familyData t) s.val)=0 := by
  obtain ⟨e,he,hsize,hroot⟩ := pathRoot_correction_strict input hcheck hbitsU hbitsJ t
  exact ⟨e,he,fun s => (hsize s).le,fun s => (hroot s).1⟩

#print axioms pathRoot_correction_strict

#print axioms pathRoot_correction
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
