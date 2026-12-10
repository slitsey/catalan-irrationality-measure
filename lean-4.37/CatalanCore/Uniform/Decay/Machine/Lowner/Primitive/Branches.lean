module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Representations
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

open MeasureTheory Set

 theorem logarithmIntegral_IsBranch (C : ℚ) (p : Fin 1 → ℝ) (hp : 0 < p 0) :
    (logarithmIntegral C).IsBranch p (fun _ => 0) := by
  refine ⟨continuous_const.continuousOn,?_,?_⟩
  · intro t ht
    have hfun : polyVal (logarithmIntegral C).P p t = fun z => z := by
      funext z
      exact logarithmIntegral_poly C p t z
    have hden : 0 < 1+(p 0-1)*t := by
      nlinarith [ht.2,mul_pos hp ht.1]
    rw [hfun,logarithmIntegral_den]
    refine ⟨rfl,?_,?_⟩
    · simp
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hden)
  · intro y hy hne
    rw [logarithmIntegral_poly] at hy
    exact (hne hy).elim

 theorem logarithmIntegral_integrand (C : ℚ) (p : Fin 1 → ℝ) (t : ℝ) :
    (logarithmIntegral C).integrand p (fun _ => 0) t =
      (((p 0-1)/(1+(p 0-1)*t) : ℝ) : ℂ) := by
  unfold CurveIntegral.integrand
  rw [logarithmIntegral_num,logarithmIntegral_den]
  push_cast
  rfl

 theorem positiveRadical_nearest (r : ℝ) (hr : 0 < r) :
    dist (r : ℂ) 1 < dist (-r : ℂ) 1 := by
  have ha : (r : ℂ)-1 = ((r-1 : ℝ) : ℂ) := by push_cast; rfl
  have hb : (-r : ℂ)-1 = ((-r-1 : ℝ) : ℂ) := by push_cast; rfl
  rw [dist_eq_norm,dist_eq_norm,ha,hb]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_neg (by linarith : -r-1<0)]
  apply abs_lt.mpr
  constructor <;> linarith

 theorem algebraicIntegral_IsBranch (C : ℚ) (p : Fin 5 → ℝ) (hp : 0 < p 1) :
    (algebraicIntegral C).IsBranch p (algebraicBranch p) := by
  have hAffine : Continuous (fun t : ℝ => p 3+(p 4-p 3)*t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hcont : Continuous (algebraicBranch p) :=
    Complex.continuous_ofReal.comp ((R_continuous (p 0) (p 1)).comp hAffine)
  refine ⟨hcont.continuousOn,?_,?_⟩
  · intro t ht
    let u := p 3+(p 4-p 3)*t
    let r := R (p 0) (p 1) u
    have hr : 0 < r := R_positive (p 0) (p 1) u hp
    have hsq : (r : ℂ)^2 = (((u-p 0)^2+(p 1)^2 : ℝ) : ℂ) := by
      exact_mod_cast R_square (p 0) (p 1) u
    have hfun : polyVal (algebraicIntegral C).P p t =
        fun z : ℂ => z^2-(((u-p 0)^2+(p 1)^2 : ℝ) : ℂ) := by
      funext z
      exact algebraicIntegral_poly C p t z
    have hd : HasDerivAt (fun z : ℂ => z^2-(((u-p 0)^2+(p 1)^2 : ℝ) : ℂ)) (2*(r : ℂ)) (r : ℂ) := by
      simpa using ((hasDerivAt_id (r : ℂ)).pow 2).sub_const (((u-p 0)^2+(p 1)^2 : ℝ) : ℂ)
    rw [hfun,algebraicIntegral_den]
    change (r : ℂ)^2-(((u-p 0)^2+(p 1)^2 : ℝ) : ℂ)=0 ∧
      deriv (fun z : ℂ => z^2-(((u-p 0)^2+(p 1)^2 : ℝ) : ℂ)) (r : ℂ) ≠ 0 ∧ (r : ℂ) ≠ 0
    rw [hsq,sub_self,hd.deriv]
    exact ⟨rfl,mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hr.ne'),Complex.ofReal_ne_zero.mpr hr.ne'⟩
  · intro y hy hne
    let u := p 3+(p 4-p 3)*(1/2)
    let r := R (p 0) (p 1) u
    have hr : 0 < r := R_positive (p 0) (p 1) u hp
    have hsq : (r : ℂ)^2 = (((u-p 0)^2+(p 1)^2 : ℝ) : ℂ) := by
      exact_mod_cast R_square (p 0) (p 1) u
    rw [algebraicIntegral_poly] at hy
    change y^2-(((u-p 0)^2+(p 1)^2 : ℝ) : ℂ)=0 at hy
    have hfactor : (y-(r : ℂ))*(y+(r : ℂ))=0 := by
      calc
        _ = y^2-(r : ℂ)^2 := by ring
        _ = 0 := by rw [hsq]; exact hy
    rcases mul_eq_zero.mp hfactor with h | h
    · exact (hne (sub_eq_zero.mp h)).elim
    · have he : y=-(r : ℂ) := eq_neg_of_add_eq_zero_left h
      have href : (⟨((algebraicIntegral C).y₀.1 : ℝ),((algebraicIntegral C).y₀.2 : ℝ)⟩ : ℂ) = 1 := by
        apply Complex.ext <;> norm_num [algebraicIntegral]
      rw [href]
      change dist (r : ℂ) 1 < dist y 1
      rw [he]
      exact positiveRadical_nearest r hr

 theorem algebraicIntegral_integrand (C : ℚ) (p : Fin 5 → ℝ) (t : ℝ) :
    (algebraicIntegral C).integrand p (algebraicBranch p) t =
      (((p 4-p 3)*(p 3+(p 4-p 3)*t-p 2)/R (p 0) (p 1) (p 3+(p 4-p 3)*t) : ℝ) : ℂ) := by
  unfold CurveIntegral.integrand
  rw [algebraicIntegral_num,algebraicIntegral_den]
  unfold algebraicBranch
  push_cast
  rfl

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

