module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Defs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open Complex Polynomial CoverAux Band Integrals

/-- A factored real H covers H=1 and a closed contact X-s in one definition,
and also permits any finite list of additional known real factors. -/
theorem complex_branches_zero_mem {rs : List ℝ} {z : ℂ}
    (h : CoverAux.eval (branches rs) z=0) : ∃ r∈rs,z=(r : ℂ) := by
  rw [eval_branches] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h)
  exact ⟨r,hr,sub_eq_zero.mp he⟩

 theorem HRootsReal_factored (d : Data) (rs : List ℝ) (hH : d.H=branches rs) : HRootsReal d := by
  intro z hz
  have he : CoverAux.eval (branches rs) z=0 := by
    simpa only [CoverAux.eval,←hH,Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hz
  obtain ⟨r,_,rfl⟩ := complex_branches_zero_mem he
  simp

 theorem H_tip_factored (d : Data) (rs : List ℝ) (hH : d.H=branches rs) (heta : 0<d.η) :
    CoverAux.eval d.H ((d.ξ : ℂ)+(d.η : ℂ)*I)≠0 := by
  intro hz
  rw [hH] at hz
  obtain ⟨r,_,he⟩ := complex_branches_zero_mem hz
  have hi := congrArg Complex.im he
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero] at hi
  linarith

 theorem factored_H_real_root {rs : List ℝ} {x : ℝ} (hx : x∈(branches rs).roots) : x∈rs := by
  have he : (branches rs).eval x=0 := Polynomial.isRoot_of_mem_roots hx
  have hec : CoverAux.eval (branches rs) (x : ℂ)=0 := by
    rw [eval_real,he,Complex.ofReal_zero]
  obtain ⟨r,hr,heq⟩ := complex_branches_zero_mem hec
  have hh : x=r := by exact_mod_cast heq
  exact hh ▸ hr

 theorem factored_H_outside (d : Data) (rs : List ℝ) (hH : d.H=branches rs)
    (bs : List (ℝ×ℝ)) (h : ∀ iv∈bs,∀r∈rs,r ≤ iv.1 ∨ iv.2≤r) :
    ∀ iv∈bs,∀r∈d.H.roots,r ≤ iv.1 ∨ iv.2≤r := by
  intro iv hi r hr
  rw [hH] at hr
  exact h iv hi r (factored_H_real_root hr)

 theorem factored_H_endpoint_nonzero (d : Data) (rs : List ℝ) (hH : d.H=branches rs)
    {x : ℝ} (hx : ∀ r∈rs,x≠r) : d.H.eval x≠0 := by
  intro hz
  have hc : CoverAux.eval (branches rs) (x : ℂ)=0 := by
    rw [←hH,eval_real,hz,Complex.ofReal_zero]
  obtain ⟨r,hr,heq⟩ := complex_branches_zero_mem hc
  apply hx r hr
  exact_mod_cast heq

 theorem discriminant_degree_of_factored_H (d : Data) (ha : d.Admissible)
    (rs : List ℝ) (hH : d.H=branches rs)
    (hc : 2*rs.length+2+d.roots.length≤2*d.P.natDegree-2) :
    (d.N^2-d.E).natDegree≤2*d.P.natDegree-2 := by
  rw [characteristic_natDegree d ha,hH,branches_natDegree]
  exact hc

#print axioms HRootsReal_factored
#print axioms H_tip_factored
#print axioms factored_H_outside
#print axioms factored_H_endpoint_nonzero
#print axioms discriminant_degree_of_factored_H
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

