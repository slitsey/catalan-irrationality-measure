module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ParameterFamily
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.FamilyNewton
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.FamilyModels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.Coefficients
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.RootCheckSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputMeaning

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Set Continuation

 theorem family_rate_scaled_bounds (t : NodeParameter) (k : Fin 4)
    (a h : Poly) (ar hr : ℝ)
    (ham : Realizes unitBases 2048 a (fun _ => (ar:ℂ)))
    (hhm : Realizes unitBases 2048 h (fun _ => (hr:ℂ)))
    (power : ℕ) (U J : Kernel.Poly) (hUb : U.bits=0) (hJb : J.bits=0)
    (bs : Arithmetic.Thresholds)
    (hcheck : Arithmetic.unitCheck 4 unitBases 2048 unitScale Arithmetic.Representative.normalized
      Arithmetic.Representative.parameters k a h power U J bs=true)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ‖inputFunction J s*chartTaylor (familyData t) k ar hr power U s 0‖≤thresholdSum bs.residual ∧
    ‖1-inputFunction J s*chartTaylor (familyData t) k ar hr power U s 1‖≤thresholdSum bs.inverseDefect ∧
    ‖inputFunction J s*chartTaylor (familyData t) k ar hr power U s 2‖≤thresholdSum bs.quadratic ∧
    ‖inputFunction J s*chartTaylor (familyData t) k ar hr power U s 3‖≤thresholdSum bs.cubic ∧
    ‖inputFunction J s*chartTaylor (familyData t) k ar hr power U s 4‖≤thresholdSum bs.quartic := by
  obtain ⟨hU,hJ⟩ := unitCheck_valid hcheck
  obtain ⟨z,hz,hcoord⟩ := exists_path_coordinate s hs
  let η := rateFamilyCoordinates t
  have H := parameterOperations_evaluate 4 unitBases η z
  rw [hcoord] at H
  have hv : List.Forall₂ (fun f c => f η z=c) rateParameterFunctions
      [((familyData t).v 0:ℂ),((familyData t).v 1:ℂ),((familyData t).v 2:ℂ),((familyData t).v 3:ℂ)] := by
    change List.Forall₂ _ [rateParameterFunction 0,rateParameterFunction 1,rateParameterFunction 2,rateParameterFunction 3] _
    exact .cons (rateParameterFunction_family t 0 z) (.cons (rateParameterFunction_family t 1 z)
      (.cons (rateParameterFunction_family t 2 z) (.cons (rateParameterFunction_family t 3 z) .nil)))
  let fs := Source.chartTerms (parameterOperations 4 unitBases) rateNormalizedFunctions rateParameterFunctions
    k (fun _ _ => (ar:ℂ)) (fun _ _ => (hr:ℂ)) power (fun _ => chartInput unitBases U) (fun _ => chartInput unitBases J)
  have hm := family_chart_models k a h _ _ ham hhm power U J hU hJ
  have he := Source.chartTerms_rel H (d:=rateNormalizedFunctions)
    (e:=algebraicNormalized CatalanCore.GNV.g239)
    (anchor:=fun _ _ => (ar:ℂ)) (height:=fun _ _ => (hr:ℂ))
    (anchor':=(ar:ℂ)) (height':=(hr:ℂ))
    (U:=fun _ => chartInput unitBases U) (J:=fun _ => chartInput unitBases J)
    (U':=inputFunction U s) (J':=inputFunction J s) rfl rfl rfl rfl rfl hv
    (show (ar:ℂ)=(ar:ℂ) from rfl) (show (hr:ℂ)=(hr:ℂ) from rfl)
    (chartInput_coordinate U hU hUb s z hz hcoord) (chartInput_coordinate J hJ hJb s z hz hcoord) k power
  have heq : fs.map (fun f => f η z)=
      Source.chartTerms (scalarOperations unitBases ((s-1/2:ℝ):ℂ))
        (algebraicNormalized CatalanCore.GNV.g239)
        [((familyData t).v 0:ℂ),((familyData t).v 1:ℂ),((familyData t).v 2:ℂ),((familyData t).v 3:ℂ)]
        k (ar:ℂ) (hr:ℂ) power (inputFunction U s) (inputFunction J s) := by
    have hh := List.forall₂_map_left_iff.mpr he
    rw [List.forall₂_eq_eq_eq] at hh
    exact hh
  have hterms : fs.map (fun f => f η z)=
      [inputFunction J s*chartTaylor (familyData t) k ar hr power U s 0,
       1-inputFunction J s*chartTaylor (familyData t) k ar hr power U s 1,
       inputFunction J s*chartTaylor (familyData t) k ar hr power U s 2,
       inputFunction J s*chartTaylor (familyData t) k ar hr power U s 3,
       inputFunction J s*chartTaylor (familyData t) k ar hr power U s 4] := by
    rw [heq]
    let o := scalarOperations unitBases ((s-1/2:ℝ):ℂ)
    have ho0 : o.integer 0=(0:ℂ) := by simpa only [Int.cast_zero] using scalar_integer unitBases ((s-1/2:ℝ):ℂ) 0
    have ho1 : o.integer 1=(1:ℂ) := by simpa only [Int.cast_one] using scalar_integer unitBases ((s-1/2:ℝ):ℂ) 1
    have hmul (x y : ℂ) : o.mul x y=x*y := rfl
    have hadd (x y : ℂ) : o.add x y=x+y := rfl
    have hneg (x : ℂ) : o.neg x= -x := rfl
    let sh := Program.shiftedQuartic o (chartCoefficients (familyData t) k ar hr power s) (inputFunction U s)
    change [o.mul (inputFunction J s) (sh.getD 0 (o.integer 0)),
      o.add (o.integer 1) (o.neg (o.mul (inputFunction J s) (sh.getD 1 (o.integer 0)))),
      o.mul (inputFunction J s) (sh.getD 2 (o.integer 0)),
      o.mul (inputFunction J s) (sh.getD 3 (o.integer 0)),
      o.mul (inputFunction J s) (sh.getD 4 (o.integer 0))]=
      [inputFunction J s*sh.getD 0 0,1-inputFunction J s*sh.getD 1 0,
       inputFunction J s*sh.getD 2 0,inputFunction J s*sh.getD 3 0,inputFunction J s*sh.getD 4 0]
    rw [ho0,ho1]
    simp only [hmul,hadd,hneg,sub_eq_add_neg]
  have hb := unitCheck_root_bounds (by decide) (by decide) (by decide) unitScale_pos hcheck fs hm η
    (rateFamilyCoordinates_bound t) z hz _ _ _ _ _ (inputFunction J s) hterms
  exact hb

#print axioms family_rate_scaled_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

