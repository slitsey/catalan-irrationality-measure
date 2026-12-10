module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Set Complex Polynomial

theorem all_roots_real_of_real_count (p : ℂ[X]) (hp : p ≠ 0)
    (hc : Set.ncard {x : ℝ | p.IsRoot (x : ℂ)}=p.natDegree) {z : ℂ} (hz : p.IsRoot z) : z.im=0 := by
  let A : Set ℝ := {x | p.IsRoot (x : ℂ)}
  have hsub : Complex.ofReal '' A ⊆ p.rootSet ℂ := by
    rintro w ⟨x,hx,rfl⟩
    change p.IsRoot (x : ℂ) at hx
    apply (Polynomial.mem_rootSet_of_ne hp).mpr
    simpa only [Polynomial.coe_aeval_eq_eval,Polynomial.IsRoot.def] using hx
  have hcard : (Complex.ofReal '' A).ncard=p.natDegree := by
    rw [Set.ncard_image_of_injective A Complex.ofReal_injective]
    exact hc
  have he : Complex.ofReal '' A=p.rootSet ℂ :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; exact Polynomial.ncard_rootSet_le p ℂ) (Polynomial.rootSet_finite p ℂ)
  have hz' : z ∈ p.rootSet ℂ := (Polynomial.mem_rootSet_of_ne hp).mpr
    (by simpa only [Polynomial.coe_aeval_eq_eval,Polynomial.IsRoot.def] using hz)
  obtain ⟨x,hx,heq⟩ := he.symm ▸ hz'
  rw [← heq]
  simp

#print axioms all_roots_real_of_real_count
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
