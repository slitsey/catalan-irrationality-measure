module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LimitFactorization
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Polynomial Finset

theorem linear_product_root_count {ι : Type*} [DecidableEq ι] (v : ι → ℂ) (S : Finset ι) (c : ℂ) :
    ((∏ i ∈ S, (X-C (v i)) : ℂ[X]).roots).count c = (S.filter (fun i => v i=c)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hp : (∏ j ∈ S, (X-C (v j)) : ℂ[X]) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j hj => X_sub_C_ne_zero (v j))
    rw [Finset.prod_insert hi,roots_mul (mul_ne_zero (X_sub_C_ne_zero (v i)) hp),
      Multiset.count_add,roots_X_sub_C,ih]
    by_cases hc : c=v i
    · subst c
      simp [Finset.filter_insert,hi,add_comm]
    · have hc' : v i ≠ c := Ne.symm hc
      simp [Finset.filter_insert,hi,hc,hc',Multiset.count_singleton]

theorem rootMultiplicity_eq_two_of_double {p : ℂ[X]} (hp : p ≠ 0) {c : ℂ}
    (hc : p.IsRoot c) (hd : p.derivative.IsRoot c) (hdd : p.derivative.derivative.eval c ≠ 0) :
    p.rootMultiplicity c = 2 := by
  have htwo : 1 < p.rootMultiplicity c := (one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hc,hd⟩
  have hle : p.rootMultiplicity c ≤ 2 := by
    by_contra hn
    have hgt : 2 < p.rootMultiplicity c := by omega
    have hh := isRoot_iterate_derivative_of_lt_rootMultiplicity hgt
    apply hdd
    simpa only [Function.iterate_succ_apply,Function.iterate_zero,Polynomial.IsRoot.def,id_eq] using hh
  omega

theorem double_root_fiber_card {p : ℂ[X]} {L : ℂ} (hL : L ≠ 0) (v : Fin 4 → ℂ)
    (hfactor : p=C L*∏ i : Fin 4, (X-C (v i))) {c : ℂ}
    (hc : p.IsRoot c) (hd : p.derivative.IsRoot c) (hdd : p.derivative.derivative.eval c ≠ 0) :
    ((Finset.univ : Finset (Fin 4)).filter (fun i => v i=c)).card = 2 := by
  classical
  have hp : p ≠ 0 := by
    rw [hfactor]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hL)
      (Finset.prod_ne_zero_iff.mpr (fun i hi => X_sub_C_ne_zero (v i)))
  have hm := rootMultiplicity_eq_two_of_double hp hc hd hdd
  rw [← linear_product_root_count v Finset.univ c,← hm,← count_roots]
  rw [hfactor,roots_C_mul _ hL]

theorem double_root_fiber {p : ℂ[X]} {L : ℂ} (hL : L ≠ 0) (v : Fin 4 → ℂ)
    (hfactor : p=C L*∏ i : Fin 4, (X-C (v i))) {c : ℂ}
    (hc : p.IsRoot c) (hd : p.derivative.IsRoot c) (hdd : p.derivative.derivative.eval c ≠ 0) :
    ∃ a b : Fin 4, a ≠ b ∧ ∀ i, v i=c ↔ i=a ∨ i=b := by
  classical
  have hp : p ≠ 0 := by
    rw [hfactor]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hL)
      (Finset.prod_ne_zero_iff.mpr (fun i hi => X_sub_C_ne_zero (v i)))
  have hm := rootMultiplicity_eq_two_of_double hp hc hd hdd
  have hcount : ((Finset.univ : Finset (Fin 4)).filter (fun i => v i=c)).card = 2 := by
    rw [← linear_product_root_count v Finset.univ c,← hm,← count_roots]
    rw [hfactor,roots_C_mul _ hL]
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hcount
  refine ⟨a,b,hab,?_⟩
  intro i
  have hh := congrArg (fun S : Finset (Fin 4) => i ∈ S) he
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using Iff.of_eq hh
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

