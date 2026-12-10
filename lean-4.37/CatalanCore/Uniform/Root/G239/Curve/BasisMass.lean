module

public import CatalanCore.Uniform.Root.G239.Curve.BasisTable

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

theorem basisTable_mass (basis : List (List ℕ)) (lower masses : List ℤ)
    (n D d : ℕ) (C R : List ℤ) (weights : List ℕ) (S : ℤ)
    (hS : 0<S) (hD : 1≤D) (hC : C.length=n) (hR : R.length=n)
    (hlen : lower.length=masses.length)
    (checked : List.Forall₂ (fun es lm =>
      basisCheck es lm.1 lm.2 n D d (powerTable C d) (powerTable R d)
        ((List.range (D+1)).map (fun k => S^k)) weights=true)
      basis (List.zip lower masses)) :
    List.Forall₂ (fun es m => es.length=n ∧
      m=(weightedDegree es weights : ℤ)*integerMonomial es R) basis masses := by
  induction lower generalizing basis masses with
  | nil =>
    have hm : masses=[] := List.eq_nil_of_length_eq_zero hlen.symm
    subst masses
    cases checked
    exact List.Forall₂.nil
  | cons lo lower ih =>
    cases masses with
    | nil => simp at hlen
    | cons m masses =>
      cases checked with
      | cons h ht =>
        apply List.Forall₂.cons _ (ih _ _ (Nat.succ.inj hlen) ht)
        refine ⟨?_,(basisCheck_sound _ lo m n D d C R weights S hS hD hC hR h).2⟩
        simp only [basisCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at h
        exact h.1

#print axioms basisTable_mass

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
