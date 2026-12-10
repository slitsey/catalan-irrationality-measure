module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OrderedLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Polynomial

theorem zeroMatching_maximum_double_pair {p : ℂ[X]} {L : ℂ} (hL : L≠0)
    (v : Fin 4 → ℂ) (hf : p=C L*∏ i : Fin 4,(X-C (v i)))
    (hreal : ∀ i,(v i).im=0) (h23 : (v 2).re≤(v 3).re)
    (h31 : (v 3).re≤(v 1).re) (h10 : (v 1).re≤(v 0).re)
    (y : ℝ) (hy : ∀ i,(v i).re≤y) (hc : p.IsRoot (y:ℂ))
    (hd : p.derivative.IsRoot (y:ℂ)) (hdd : p.derivative.derivative.eval (y:ℂ)≠0) :
    ∀ i,v i=(y:ℂ) ↔ i=0 ∨ i=1 := by
  classical
  let σ := Equiv.swap (2:Fin 4) 3
  have he (i : Fin 4) : -(v i).re = -y ↔ v i=(y:ℂ) := by
    constructor
    · intro hh
      apply Complex.ext
      · simp only [Complex.ofReal_re]; linarith
      · simp only [hreal,Complex.ofReal_im]
    · intro hh; rw [hh,Complex.ofReal_re]
  have hcard : (Finset.univ.filter (fun i : Fin 4 => -(v (σ i)).re = -y)).card=2 := by
    simp_rw [he]
    have hh := Finset.card_equiv σ (s:=Finset.univ.filter (fun i => v (σ i)=(y:ℂ)))
      (t:=Finset.univ.filter (fun i => v i=(y:ℂ))) (by intro i; simp)
    exact hh.trans (double_root_fiber_card hL v hf hc hd hdd)
  have hm : Monotone (fun i : Fin 4 => -(v (σ i)).re) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [σ,Equiv.swap_apply_def] at hij <;> norm_num [σ,Equiv.swap_apply_def] <;> linarith
  have hh := minimum_double_fiber (fun i : Fin 4 => -(v (σ i)).re) hm (-y)
    (fun i => neg_le_neg (hy (σ i))) hcard
  intro i
  have hi := hh (σ i)
  simpa only [σ,Equiv.swap_apply_self,Equiv.swap_apply_eq_iff,show (Equiv.swap (2:Fin 4) 3) 0=0 by decide,
    show (Equiv.swap (2:Fin 4) 3) 1=1 by decide,he] using hi

#print axioms zeroMatching_maximum_double_pair
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

