module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.RootForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Primitive
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Propagation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex CatalanMeasure.Parametric
open scoped ComplexConjugate
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def Ends.exteriorRadius (e : Ends) : ℝ := |e.uL|+|e.m₂|+2

 theorem Ends.exterior_interval (e : Ends) {x : ℝ} (hx : Ends.exteriorRadius e < ‖(x : ℂ)‖) :
    ∃ I : Fin 9, (I=0 ∨ I=8) ∧ x ∈ e.interval I ∧ x ≠ 0 ∧ x ≠ -1 ∧ x ≠ 1 ∧ (x < -1 ∨ 1 < x) := by
  have habs : 2 < |x| := by
    simp only [Complex.norm_real,Real.norm_eq_abs,Ends.exteriorRadius] at hx
    linarith [abs_nonneg e.uL,abs_nonneg e.m₂]
  have hx0 : x ≠ 0 := by intro he; subst x; norm_num at habs
  have hxneg : x ≠ -1 := by intro he; subst x; norm_num at habs
  have hxone : x ≠ 1 := by intro he; subst x; norm_num at habs
  by_cases hxn : x<0
  · refine ⟨0,Or.inl rfl,?_,hx0,hxneg,hxone,Or.inl ?_⟩
    · change x<e.uL
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_neg hxn,Ends.exteriorRadius] at hx
      linarith [neg_abs_le e.uL,abs_nonneg e.m₂]
    · rw [abs_of_neg hxn] at habs; linarith
  · refine ⟨8,Or.inr rfl,?_,hx0,hxneg,hxone,Or.inr ?_⟩
    · change e.m₂<x
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (not_lt.mp hxn),Ends.exteriorRadius] at hx
      linarith [le_abs_self e.m₂,abs_nonneg e.uL]
    · rw [abs_of_nonneg (not_lt.mp hxn)] at habs; linarith

 theorem sq_im_zero_exterior {x : ℝ} (hx : x < -1 ∨ 1 < x) : (Beta.sq (x : ℂ)).im=0 := by
  have hm : (x : ℂ)-1=((x-1 : ℝ) : ℂ) := by push_cast; rfl
  have hp : (x : ℂ)+1=((x+1 : ℝ) : ℂ) := by push_cast; rfl
  rw [Beta.sq,hm,hp,Complex.mul_im]
  rcases hx with hx | hx
  · have ha := halfPower_negative (by linarith : x-1<0)
    have hb := halfPower_negative (by linarith : x+1<0)
    rw [ha.1,hb.1,zero_mul,mul_zero,zero_add]
  · have ha := halfPower_positive (by linarith : 0<x-1)
    have hb := halfPower_positive (by linarith : 0<x+1)
    rw [ha.1,hb.1,zero_mul,mul_zero,zero_add]

 theorem SheetFields.corrected_real_exterior {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k : Fin 4) {x : ℝ}
    (hx : Ends.exteriorRadius e < ‖(x : ℂ)‖) : conj (correctedSheet P y k x)=correctedSheet P y k x := by
  obtain ⟨I,hI,hxI,hx0,hxm,hxp,hout⟩ := Ends.exterior_interval e hx
  have hfix : Ends.sheet I k=k := by rcases hI with rfl | rfl <;> simp [Ends.sheet]
  have hyc := (hy.y_real I x hxI hx0 k).2
  rw [hfix] at hyc
  have hsqc : conj (Beta.sq (x : ℂ))=Beta.sq (x : ℂ) := by
    apply Complex.ext <;> simp [sq_im_zero_exterior hout]
  unfold correctedSheet
  rw [map_add,hyc]
  congr 1
  fin_cases k <;> simp [map_add,map_sub,map_div,map_neg,hsqc]

 theorem SheetFields.corrected_germ {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y) (k : Fin 4) (I : Fin 9) {x : ℝ}
    (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxm : x ≠ -1) (hxp : x ≠ 1) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 ≤ z.im → correctedSheet P y k z=G z := by
  obtain ⟨F,hF,hFg⟩ := (hy.y_real I x hx hx0 k).1
  let G : ℂ → ℂ := fun z => F z+(![
    (P.g0/P.n0 : ℝ)/Beta.sqUpper z-(P.h0/P.n0 : ℝ)/(z-1)+((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ)/z,
    -((P.g0/P.n0 : ℝ)/Beta.sqUpper z)-(P.h0/P.n0 : ℝ)/(z-1)+((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ)/z,
    0,(P.b0/P.n0 : ℝ)/z+(P.q0/P.n0 : ℝ)/(z-1)] : Fin 4 → ℂ) k
  have h0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have h1c : (x : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxp)
  have hmc : (x : ℂ) ≠ -1 := by exact_mod_cast hxm
  have hpc : (x : ℂ) ≠ 1 := by exact_mod_cast hxp
  have hd0 (a : ℂ) : AnalyticAt ℂ (fun z : ℂ => a/z) (x : ℂ) := analyticAt_const.div analyticAt_id h0c
  have hd1 (a : ℂ) : AnalyticAt ℂ (fun z : ℂ => a/(z-1)) (x : ℂ) :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) h1c
  have hds (a : ℂ) : AnalyticAt ℂ (fun z : ℂ => a/Beta.sqUpper z) (x : ℂ) :=
    analyticAt_const.div (analytic_sqUpper_real hxm hxp) (Beta.sqUpper_ne_zero hmc hpc)
  have hGa : AnalyticAt ℂ G (x : ℂ) := by
    fin_cases k
    · convert hF.add (((hds (P.g0/P.n0 : ℝ)).sub (hd1 (P.h0/P.n0 : ℝ))).add
        (hd0 ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ))) using 1
      funext z; simp [G]
    · convert hF.add ((((hds (P.g0/P.n0 : ℝ)).neg).sub (hd1 (P.h0/P.n0 : ℝ))).add
        (hd0 ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ))) using 1
      funext z; simp [G]
    · convert hF using 1
      funext z; simp [G]
    · convert hF.add ((hd0 (P.b0/P.n0 : ℝ)).add (hd1 (P.q0/P.n0 : ℝ))) using 1
      funext z; simp [G]
  refine ⟨G,hGa,?_⟩
  filter_upwards [hFg] with z hz hi
  unfold correctedSheet
  dsimp [G]
  rw [hz hi,Beta.sqUpper_eq_sq hi]

#print axioms SheetFields.corrected_germ
end CatalanCore.Uniform.Root.G239.Curve
