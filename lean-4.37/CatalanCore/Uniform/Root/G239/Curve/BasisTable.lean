module

public import CatalanCore.Uniform.Root.G239.Curve.ListBasis

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

theorem basisTable_centre (basis : List (List ℕ)) (lower masses : List ℤ)
    (n D d : ℕ) (C R : List ℤ) (weights : List ℕ) (S : ℤ)
    (hS : 0<S) (hD : 1≤D) (hC : C.length=n) (hR : R.length=n)
    (hlen : lower.length=masses.length)
    (checked : List.Forall₂ (fun es lm =>
      basisCheck es lm.1 lm.2 n D d (powerTable C d) (powerTable R d)
        ((List.range (D+1)).map (fun k => S^k)) weights=true)
      basis (List.zip lower masses)) :
    List.Forall₂ (fun (b : ℤ) (x : ℝ) => (b : ℝ)≤x ∧ x≤(b : ℝ)+1)
      lower ((basis.map (fun es => monomial es (C.map (fun (c : ℤ) => (c : ℝ)/(S : ℝ))))).map
        (fun (x : ℝ) => (S : ℝ)*x)) := by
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
        have hb := (basisCheck_sound _ lo m n D d C R weights S hS hD hC hR h).1
        have hs : (0 : ℝ)<(S : ℝ) := by exact_mod_cast hS
        constructor
        · have hh := (div_le_iff₀ hs).mp hb.1
          nlinarith
        · have hh := (le_div_iff₀ hs).mp hb.2
          nlinarith

#print axioms basisTable_centre

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
