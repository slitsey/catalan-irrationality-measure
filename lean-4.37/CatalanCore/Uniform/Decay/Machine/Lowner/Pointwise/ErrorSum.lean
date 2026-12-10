module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.MixedField
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Polynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Budget

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Filter
open NodeEnergy
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators Classical

/-- The only position-dependent loss is a fixed polynomial in each particle's
modulus; all other logarithmic errors fit the quadratic epsilon budget. -/
theorem summed_error_eventually (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x K H : ℝ)
    (hK : 0≤K) (hH : 0≤H) {ε : ℝ} (hε : 0<ε) :
    ∃ p : ℕ,∀ᶠ n : ℕ in atTop,∀ k m : ℕ,∀ q : Fin k → ArcLabel D,
      Function.Injective (scaledConfig D γ x n ∘ q) → (k:ℝ)+m≤H*n →
      Real.exp (K*n*(1+Real.log (n+1:ℝ))+
        (∑ j,(K*potentialWindow n (scaledConfig D γ x n (q j))+
          if NearLabel D x n (q j) then K*n*(1+Real.log (n+1:ℝ)) else 0))+
        m*(K*(1+Real.log (n+1:ℝ)))) ≤
      Real.exp (ε*(n:ℝ)^2)*∏ j,(1+‖scaledConfig D γ x n (q j)‖)^p := by
  obtain ⟨p,hp⟩ := potential_error_polynomial K hK
  let N : ℝ := 5*Fintype.card (Helper D)
  let C : ℝ := K*(1+H+N)
  have hN : 0≤N := by dsimp [N];positivity
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨p,?_⟩
  filter_upwards [quadratic_error_eventually C hC hε,eventually_gt_atTop 0] with n hn hn0 k m q hq hkm
  let L : ℝ := 1+Real.log (n+1:ℝ)
  let B := Finset.univ.filter (fun j => NearLabel D x n (q j))
  have hL : 0≤L := by dsimp [L];have := Real.log_nonneg (show (1:ℝ)≤n+1 by have := Nat.cast_nonneg (α:=ℝ) n;linarith);linarith
  have hb : (B.card:ℝ)≤N := by dsimp only [B,N];exact_mod_cast near_labels_count D γ x n k q hq
  have hnear : (∑ j,if NearLabel D x n (q j) then K*n*L else 0)=B.card*(K*n*L) := by
    rw [← Finset.sum_filter]
    simp [B]
  have hpoly := Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun j _ => (Real.exp_pos (K*potentialWindow n (scaledConfig D γ x n (q j)))).le)
    (fun j _ => hp n (scaledConfig D γ x n (q j)))
  rw [← Real.exp_sum,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hpoly
  have hscale : K*n*L+B.card*(K*n*L)+(k:ℝ)*(K*L)+m*(K*L)≤ε*(n:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_right hkm (mul_nonneg hK hL)
    have hh' := mul_le_mul_of_nonneg_right hb (show (0:ℝ)≤K*n*L by positivity)
    dsimp [C] at hn
    change K*n*L+B.card*(K*n*L)+(k:ℝ)*(K*L)+m*(K*L)≤_
    change K*(1+H+N)*n*L≤_ at hn
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hpoly (Real.exp_pos (K*n*L+B.card*(K*n*L)+m*(K*L))).le
  have hex : Real.exp (K*n*L+B.card*(K*n*L)+m*(K*L))*Real.exp (K*L)^k≤Real.exp (ε*(n:ℝ)^2) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hscale])
  have ht := mul_le_mul_of_nonneg_right hex (show (0:ℝ)≤∏ j,(1+‖scaledConfig D γ x n (q j)‖)^p by positivity)
  apply le_trans ?_ ht
  convert hm using 1
  · rw [Finset.sum_add_distrib,hnear,← Real.exp_add]
    congr 1
    ring
  · dsimp only [L]
    ring

#print axioms summed_error_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise



