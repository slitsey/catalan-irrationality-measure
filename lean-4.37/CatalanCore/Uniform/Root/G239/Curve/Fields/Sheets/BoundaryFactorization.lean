module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryEndLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.DiscriminantNonzero

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric

theorem quartic_factorization (p : ℂ[X]) (r : Fin 4 → ℂ) (hd : p.natDegree=4)
    (hi : Function.Injective r) (hr : ∀ i, p.eval (r i)=0) :
    p=C p.leadingCoeff*∏ i, (X-C (r i)) := by
  classical
  have hp : p ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  let S : Finset ℂ := Finset.univ.image r
  have hS : S.card=4 := by rw [Finset.card_image_of_injective _ hi]; simp
  have hSn : ∀ y ∈ S, p.eval y=0 := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hr i
  have heq := roots_eq_of_natDegree_le_card_of_ne_zero hSn (by rw [hd,hS]) hp
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  rw [heq] at hf
  change C p.leadingCoeff*S.prod (fun v => X-C v)=p at hf
  rw [Finset.prod_image (fun i _ j _ hij => hi hij)] at hf
  exact hf.symm

theorem quartic_eval_factorization {P : Parameters} (d : AlgebraicData P) (z : ℂ) (r : Fin 4 → ℂ)
    (hd : (d.GPolynomial z).natDegree=4) (hi : Function.Injective r) (hr : ∀ i, d.G (r i) z=0)
    (y : ℂ) : d.G y z=(z^3*(z-1)^3*(z+1))*∏ i, (y-r i) := by
  have hp := quartic_factorization (d.GPolynomial z) r hd hi hr
  have he := congrArg (fun p : ℂ[X] => p.eval y) hp
  have hl : (d.GPolynomial z).leadingCoeff=z^3*(z-1)^3*(z+1) := by
    rw [Polynomial.leadingCoeff,hd,physical_coefficient_four]
  simpa only [AlgebraicData.G,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
    Polynomial.eval_sub,Polynomial.eval_X,hl] using he

#print axioms quartic_eval_factorization

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
