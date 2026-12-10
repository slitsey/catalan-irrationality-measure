module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightCorrectedValues
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FamilyQuadraticRoots
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.IdentifiedRootError
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239


theorem family_height_root_error (active : Bool) (input : RootInput) (t : NodeParameter) (k : Fin 4)
    (hk : active=true → k=0 ∨ k=3)
    (hcheck : (quadraticRootPrepare unitBases 2048 unitScale 32
      (heightRootJetCoefficients active) input 1000000 10000000000).checked=true)
    (hstart : ‖familyHeightRootValue active t k (1/2)-inputFunction input.approximation (1/2)‖≤
      1/(input.radiusDenominator : ℝ)) :
    ∀ s∈Icc (0 : ℝ) 1,
      ‖familyHeightRootValue active t k s-heightCorrectedValue active input t s‖≤1/10000000000 := by
  let X := Icc (0 : ℝ) 1
  letI : PreconnectedSpace X := Subtype.preconnectedSpace isPreconnected_Icc
  let T := fun (i : ℕ) (s : X) => heightPathRootTaylor active input (familyData t) s.val i
  let U := fun s : X => inputFunction input.approximation s.val
  let J := fun s : X => inputFunction input.inverse s.val
  let f := fun s : X => familyHeightRootValue active t k s.val
  have hT (i : ℕ) : Continuous (T i) :=
    (heightPathRootTaylor_continuous active input (familyData t) i).comp continuous_subtype_val
  have hU : Continuous U := (inputFunction_continuous input.approximation).comp continuous_subtype_val
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp
    (familyHeightRootValue_continuous active t k)
  have hb (s : X) := height_root_newton_bounds active input hcheck t s.val s.property
  have hresult := identified_quartic_corrected_error (T 0) (T 1) (T 2) (T 3) (T 4) U J f
    (1/(input.radiusDenominator : ℝ)) (1/1000000) (1/10000000000)
    (hT 0) (hT 1) (hT 2) (hT 3) (hT 4) hU hf (by positivity)
    (fun s => (hb s).1) (fun s => (hb s).2.2.1) (fun s => (hb s).2.1)
    (fun s => (hb s).2.2.2.1) (fun s u hu hz => (hb s).2.2.2.2 u hu hz)
    (fun s => familyHeightRootValue_shifted_root active input t k hk s.val s.property)
    (⟨1/2,by norm_num [X]⟩ : X) hstart
  intro s hs
  exact hresult ⟨s,hs⟩

#print axioms family_height_root_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
