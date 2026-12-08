module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralChebyshev
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Polynomial intervalIntegral
noncomputable def chebyshevOn (a h : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Chebyshev.T ℝ (n:ℤ)).eval (2*(t-a)/h-1)
theorem integral_chebyshevOn (a h : ℝ) (hh : h≠0) (n : ℕ) :
    (∫t in a..a+h,chebyshevOn a h n t)=
      h/2*((1+(-1:ℝ)^n)/(1-(n:ℝ)^2)) := by
  have hc : (2:ℝ)/h≠0 := div_ne_zero (by norm_num) hh
  have hleft : (2:ℝ)/h*a+(-2*a/h-1)= -1 := by ring
  have hright : (2:ℝ)/h*(a+h)+(-2*a/h-1)=1 := by field_simp [hh]; ring
  have hp := integral_comp_mul_add (f:=fun x=>(Chebyshev.T ℝ (n:ℤ)).eval x)
    (a:=a) (b:=a+h) hc (-2*a/h-1)
  rw [hleft,hright,integral_chebyshev] at hp
  have he : (fun t=>chebyshevOn a h n t)=
      (fun t=>(Chebyshev.T ℝ (n:ℤ)).eval ((2:ℝ)/h*t+(-2*a/h-1))) := by
    funext t
    congr 1
    dsimp [chebyshevOn]
    congr 1
    ring
  rw [he,hp]
  simp only [smul_eq_mul,inv_div]
 theorem integral_chebyshevOn_complex (a h : ℝ) (hh : h≠0) (n : ℕ) :
    (∫t in a..a+h,(chebyshevOn a h n t:ℂ))=
      (h/2*((1+(-1:ℝ)^n)/(1-(n:ℝ)^2)):ℂ) := by
  rw [integral_ofReal,integral_chebyshevOn a h hh n]
  push_cast
  rfl
/-- Exact integral of a finite Chebyshev expansion, including the signed Laurent weights. -/
theorem integral_chebyshev_sum {ι : Type*} (s : Finset ι) (c : ι→ℂ) (k : ι→ℕ)
    (a h : ℝ) (hh : h≠0) :
    (∫t in a..a+h,∑i∈s,c i*(chebyshevOn a h (k i) t:ℂ))=
      ∑i∈s,c i*((h/2*((1+(-1:ℝ)^(k i))/(1-(k i:ℝ)^2)):ℝ):ℂ) := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul,integral_chebyshevOn_complex a h hh]
    push_cast
    rfl
  · intro i hi
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((Chebyshev.T ℝ (k i:ℤ)).continuous.comp ((continuous_id.sub continuous_const).const_mul 2 |>.div_const h |>.sub continuous_const)))
#print axioms integral_chebyshevOn
#print axioms integral_chebyshevOn_complex
#print axioms integral_chebyshev_sum
end CatalanCore.Uniform.Decay.Machine.Direct
