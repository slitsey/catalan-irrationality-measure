module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.Multiply

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial

noncomputable def ordinaryPolynomial (c : ℕ → ℂ[X]) (m : ℂ) (j : ℕ) : ℂ[X] :=
  ((List.range (5-j)).map (fun r =>
    C ((Nat.choose (j+r) j : ℂ)*m^r)*c (j+r)*(X+C Complex.I)^(8-(j+r)-j))).sum

theorem list_sum_degree_bound (ps : List ℂ[X]) (n : ℕ)
    (hp : ∀ p ∈ ps, p.natDegree ≤ n) : ps.sum.natDegree ≤ n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact (natDegree_add_le p ps.sum).trans
      (max_le (hp p (by simp)) (ih (fun q hq => hp q (by simp [hq]))))

theorem ordinaryPolynomial_degree (c : ℕ → ℂ[X]) (m : ℂ) (j : ℕ) (hj : j<5)
    (hc : ∀ i, i<5 → (c i).natDegree ≤ i+3) :
    (ordinaryPolynomial c m j).natDegree ≤ 11-j := by
  apply list_sum_degree_bound
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have hrr : r<5-j := List.mem_range.mp hr
  have hell : j+r<5 := by omega
  have hpow : ((X+C Complex.I)^(8-(j+r)-j)).natDegree ≤ 8-(j+r)-j :=
    (linear_power_degree _ _).le
  exact (natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_C_mul_le _ _).trans (hc (j+r) hell)) hpow)).trans (by omega)

theorem ordinaryPolynomial_leading (c : ℕ → ℂ[X]) (m : ℂ) (j : ℕ) (hj : j<5)
    (hc : ∀ i, i<5 → (c i).natDegree ≤ i+3) :
    (ordinaryPolynomial c m j).coeff (11-j)=
      ((List.range (5-j)).map (fun r =>
        ((Nat.choose (j+r) j : ℂ)*m^r)*(c (j+r)).coeff (j+r+3))).sum := by
  rw [ordinaryPolynomial,coeff_list_sum_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrr : r<5-j := List.mem_range.mp hr
  have hell : j+r<5 := by omega
  have hidx : 11-j=(j+r+3)+(8-(j+r)-j) := by omega
  rw [mul_assoc,coeff_C_mul,hidx,coeff_mul_add_eq_of_natDegree_le
    (hc (j+r) hell) ((linear_power_degree _ _).le),linear_power_top,mul_one]

theorem ordinaryPolynomial_next (c : ℕ → ℂ[X]) (m : ℂ)
    (hc : ∀ i, i<5 → (c i).natDegree ≤ i+3) :
    (ordinaryPolynomial c m 0).coeff 10=
      ((List.range 5).map (fun r => m^r*((c r).coeff (r+3)*((8-r : ℕ) : ℂ)*Complex.I+
        (c r).coeff (r+2)))).sum := by
  rw [ordinaryPolynomial,coeff_list_sum_map]
  simp only [Nat.zero_add,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,one_mul]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hr5 : r<5 := List.mem_range.mp hr
  have hidx : 10=(r+2)+(7-r)+1 := by omega
  have hpow : ((X+C Complex.I)^(8-r)).natDegree ≤ (7-r)+1 := by
    rw [linear_power_degree]
    omega
  have hn : 8-r=(7-r)+1 := by omega
  rw [mul_assoc,coeff_C_mul,hidx,coeff_mul_below_top (by simpa [Nat.add_assoc] using hc r hr5) hpow]
  rw [← hn,linear_power_top]
  have hpred : 7-r=(8-r)-1 := by omega
  rw [hpred,linear_power_next _ _ (by omega)]
  ring

#print axioms ordinaryPolynomial_next

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
