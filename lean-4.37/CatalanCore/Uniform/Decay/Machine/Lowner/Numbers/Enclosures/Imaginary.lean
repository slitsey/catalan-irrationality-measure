module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Core
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open MeasureTheory Set Complex
open CatalanCore.Uniform.Decay.CurveSign

def rotateTerm {n : ℕ} (m : Term n) : Term n := {m with a := m.b,b := -m.a}

def imagDescriptor {n : ℕ} (A : CurveIntegral n) : CurveIntegral n :=
  {A with num := A.num.map rotateTerm}

theorem polyVal_rotate {n : ℕ} (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) :
    polyVal (p.map rotateTerm) x t y = -I*polyVal p x t y := by
  induction p with
  | nil => simp [polyVal]
  | cons m p ih =>
    simp only [polyVal,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [rotateTerm,Rat.cast_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring

theorem imagDescriptor_integrand {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ)
    (y : ℝ → ℂ) (t : ℝ) : (imagDescriptor A).integrand x y t = -I*A.integrand x y t := by
  change polyVal (A.num.map rotateTerm) x t (y t)/polyVal A.den x t (y t)= _
  rw [polyVal_rotate]
  unfold CurveIntegral.integrand
  ring

theorem imagDescriptor_branch {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ)
    (y : ℝ → ℂ) (hy : A.IsBranch x y) : (imagDescriptor A).IsBranch x y := hy

theorem imagDescriptor_bounded {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ)
    (y : ℝ → ℂ) (hb : A.Bounded x y) : (imagDescriptor A).Bounded x y := by
  refine ⟨hb.1,?_⟩
  intro t ht
  rw [imagDescriptor_integrand,norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact hb.2 t ht

theorem imagDescriptor_boundedNear {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ)
    (hb : A.BoundedNear x) : (imagDescriptor A).BoundedNear x := by
  filter_upwards [hb] with u hu
  obtain ⟨y,hy,hby⟩ := hu
  exact ⟨y,imagDescriptor_branch A u y hy,imagDescriptor_bounded A u y hby⟩

theorem imagDescriptor_integral_re {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ) (y : ℝ → ℂ) :
    (∫ t in Ioo (0:ℝ) 1,(imagDescriptor A).integrand x y t).re=
      (∫ t in Ioo (0:ℝ) 1,A.integrand x y t).im := by
  simp_rw [imagDescriptor_integrand]
  rw [integral_const_mul]
  simp [Complex.mul_re]

theorem imag_integral_enclosed {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (p : Params) (J : ℚ×ℚ) (h : evaluate (imagDescriptor A) lo hi p=some J)
    (x : Fin n → ℝ) (hx : InBox lo hi x) (y : ℝ → ℂ)
    (hy : A.IsBranch x y) (hb : A.Bounded x y) :
    (pairInterval J).Contains (∫ t in Ioo (0:ℝ) 1,A.integrand x y t).im := by
  have hh := integral_enclosed (imagDescriptor A) lo hi p J h x hx y
    (imagDescriptor_branch A x y hy) (imagDescriptor_bounded A x y hb)
  rwa [imagDescriptor_integral_re] at hh

theorem value_imag_enclosed {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (p : Params) (J : ℚ×ℚ) (h : evaluate (imagDescriptor A) lo hi p=some J)
    (x : Fin n → ℝ) (hx : InBox lo hi x) (y : ℝ → ℂ)
    (hy : A.IsBranch x y) (hb : A.Bounded x y) (K : ℚ) {v : ℂ}
    (hv : (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,A.integrand x y t)=v) :
    ((pairInterval J).scale K).Contains v.im := by
  have hh := RatInterval.contains_scale (imag_integral_enclosed A lo hi p J h x hx y hy hb) K
  rw [←hv]
  simpa [Complex.mul_im] using hh

#print axioms imagDescriptor_integrand
#print axioms imagDescriptor_boundedNear
#print axioms value_imag_enclosed
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
