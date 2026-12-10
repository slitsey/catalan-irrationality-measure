module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralLaurent
public import Mathlib.Data.Fin.Rev
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Polynomial
 theorem chebyshev_laurent_int (u : ℂ) (hu : u≠0) (k : ℤ) :
    (Chebyshev.T ℂ (k.natAbs:ℤ)).eval ((u+u⁻¹)/2)=(u^k+u^(-k))/2 := by
  rw [chebyshev_laurent u hu]
  cases k with
  | ofNat n => simp [inv_pow]
  | negSucc n => simp [inv_pow,add_comm] <;> norm_cast
/-- Symmetry converts a signed Laurent sum into a polynomial in the real piece coordinate. -/
theorem symmetric_laurent_sum (p : ℕ) (c : Fin (2*p+1)→ℂ)
    (hc : ∀i,c i.rev=c i) (u : ℂ) (hu : u≠0) :
    (∑i,c i*u^((i.val:ℤ)-(p:ℤ)))=
      ∑i,c i*(Chebyshev.T ℂ (((i.val:ℤ)-(p:ℤ)).natAbs:ℤ)).eval ((u+u⁻¹)/2) := by
  have hk : ∀i:Fin (2*p+1),((i.rev.val:ℤ)-(p:ℤ))= -((i.val:ℤ)-(p:ℤ)) := by
    intro i
    simp only [Fin.val_rev]
    omega
  have he : (∑i:Fin (2*p+1),c i*u^(-((i.val:ℤ)-(p:ℤ))))=
      ∑i:Fin (2*p+1),c i*u^((i.val:ℤ)-(p:ℤ)) := by
    calc _ = ∑i:Fin (2*p+1),c i.rev*u^((i.rev.val:ℤ)-(p:ℤ)) := by
           apply Finset.sum_congr rfl
           intro i hi
           rw [hc,hk]
         _ = _ := Equiv.sum_comp (Fin.revPerm : Fin (2*p+1)≃Fin (2*p+1)) (fun i=>c i*u^((i.val:ℤ)-(p:ℤ)))
  simp only [chebyshev_laurent_int u hu,←mul_div_assoc,mul_add]
  rw [←Finset.sum_div,Finset.sum_add_distrib,he]
  ring
/-- Physical polynomial represented by a symmetric signed Laurent coefficient vector. -/
noncomputable def symmetricCurve (p : ℕ) (c : Fin (2*p+1)→ℂ) (a h t : ℝ) : ℂ :=
  ∑i,c i*(chebyshevOn a h (((i.val:ℤ)-(p:ℤ)).natAbs) t:ℂ)
 theorem symmetricCurve_coordinate (p : ℕ) (c : Fin (2*p+1)→ℂ)
    (hc : ∀i,c i.rev=c i) (a h t : ℝ) (hh : h≠0) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    symmetricCurve p c a h t=∑i,c i*u^((i.val:ℤ)-(p:ℤ)) := by
  rw [symmetric_laurent_sum p c hc u hu]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  rw [chebyshevOn_coordinate a h t hh u hu he,chebyshev_laurent u hu]
 theorem integral_symmetricCurve (p : ℕ) (c : Fin (2*p+1)→ℂ) (a h : ℝ) (hh : h≠0) :
    (∫t in a..a+h,symmetricCurve p c a h t)=
      ∑i,c i*((h/2*((1+(-1:ℝ)^(((i.val:ℤ)-(p:ℤ)).natAbs))/
        (1-(((i.val:ℤ)-(p:ℤ)).natAbs:ℝ)^2)):ℝ):ℂ) :=
  integral_chebyshev_sum Finset.univ c (fun i=>((i.val:ℤ)-(p:ℤ)).natAbs) a h hh
#print axioms chebyshev_laurent_int
#print axioms symmetric_laurent_sum
#print axioms symmetricCurve_coordinate
#print axioms integral_symmetricCurve
end CatalanCore.Uniform.Decay.Machine.Direct
