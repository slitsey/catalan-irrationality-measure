module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimitFactor
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.SimpleEndDiscriminant

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem equal_factors_power_dvd {ι : Type*} [Fintype ι] (L : ι → ℂ) (b : ℂ) :
    (X-C b) ^ (Finset.univ.filter (fun i => L i=b)).card ∣ ∏ i, (X-C (L i)) := by
  classical
  let S := Finset.univ.filter (fun i => L i=b)
  have he : ∏ i ∈ S, (X-C (L i)) = (X-C b)^S.card := by
    calc
      ∏ i ∈ S, (X-C (L i)) = ∏ _i ∈ S, (X-C b) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp
  rw [← he]
  exact Finset.prod_dvd_prod_of_subset S Finset.univ _ (Finset.filter_subset _ _)

theorem factor_count_le_two {ι : Type*} [Fintype ι] (p : ℂ[X]) (A b : ℂ) (L : ι → ℂ)
    (hf : p=C A*∏ i, (X-C (L i))) (hs : p.derivative.derivative.eval b ≠ 0) :
    (Finset.univ.filter (fun i => L i=b)).card ≤ 2 := by
  classical
  by_contra hn
  have hc : 3 ≤ (Finset.univ.filter (fun i => L i=b)).card := by omega
  have hd : (X-C b)^3 ∣ p := by
    rw [hf]
    exact ((pow_dvd_pow _ hc).trans (equal_factors_power_dvd L b)).mul_left _
  have hd' := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd 2 hd
  have hd'' : X-C b ∣ p.derivative.derivative := by simpa using hd'
  exact hs ((dvd_iff_isRoot).mp hd'')

theorem repeated_zero_one_factor_derivative (p : ℂ[X]) (A : ℂ) (L : Fin 4 → ℂ)
    (hf : p=C A*∏ i, (X-C (L i))) (he : L 0=L 1) : p.derivative.eval (L 0)=0 := by
  have hd : (X-C (L 0))^2 ∣ p := by
    rw [hf,Fin.prod_univ_four,← he]
    refine ⟨C A*(X-C (L 2))*(X-C (L 3)),?_⟩
    ring
  have hd' := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd 1 hd
  have hd'' : X-C (L 0) ∣ p.derivative := by simpa using hd'
  exact (dvd_iff_isRoot).mp hd''

#print axioms factor_count_le_two

theorem remaining_factors_ne_of_double (p : ℂ[X]) (A : ℂ) (L : Fin 4 → ℂ)
    (hf : p=C A*∏ i, (X-C (L i))) (he : L 0=L 1)
    (hs : p.derivative.derivative.eval (L 0) ≠ 0)
    (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : L k ≠ L 0 := by
  classical
  intro hk
  have hsub : ({0,1,k} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun i => L i=L 0) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [he,hk]
  have hc := Finset.card_le_card hsub
  have hb := factor_count_le_two p A (L 0) L hf hs
  have ht : ({0,1,k} : Finset (Fin 4)).card=3 := by
    simp [hk0,hk1,Ne.symm hk0,Ne.symm hk1]
  rw [ht] at hc
  omega

theorem simple_end_remaining_limits_simple {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂])
    (L : Fin 4 → ℂ) (hroot : ∀ k, d.G (L k) a=0)
    (hf : d.GPolynomial a=C ((a : ℂ)^3*((a : ℂ)-1)^3*((a : ℂ)+1))*∏ i, (X-C (L i)))
    (he : L 0=L 1) (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : d.Gy (L k) a ≠ 0 := by
  obtain ⟨b,hb,hby,hbyy,hbt⟩ := h.simple_ends a ha
  have hy : d.Gy (L 0) a=0 := repeated_zero_one_factor_derivative _ _ L hf he
  have hLb : L 0=b := by
    by_contra hn
    exact simple_end_other_roots_simple h a ha b hb hby hn (hroot 0) hy
  have hsecond : (d.GPolynomial a).derivative.derivative.eval (L 0) ≠ 0 := by
    rw [hLb]
    exact hbyy
  have hne := remaining_factors_ne_of_double _ _ L hf he hsecond k hk0 hk1
  exact simple_end_other_roots_simple h a ha (L 0) (hroot 0) hy hne (hroot k)

#print axioms simple_end_remaining_limits_simple

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
