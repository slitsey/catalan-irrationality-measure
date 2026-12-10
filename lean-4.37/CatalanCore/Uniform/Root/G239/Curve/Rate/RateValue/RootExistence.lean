module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootFamily

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

 theorem continuous_rate_quartic_correction {T : Type*} [TopologicalSpace T]
    (A B C D E J : T → ℂ) (a : ℝ)
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (hE : Continuous E) (hJ : Continuous J)
    (ha : a≤1/100000)
    (hbA : ∀ t, ‖J t*A t‖≤a) (hbB : ∀ t, ‖1-J t*B t‖≤1/100)
    (hbC : ∀ t, ‖J t*C t‖≤12) (hbD : ∀ t, ‖J t*D t‖≤17)
    (hbE : ∀ t, ‖J t*E t‖≤15) :
    ∃ u : T → ℂ, Continuous u ∧ (∀ t, ‖u t‖≤2*a) ∧
      (∀ t, A t+B t*u t+C t*u t^2+D t*u t^3+E t*u t^4=0) ∧
      (∀ t z, ‖z‖≤1/1000 → A t+B t*z+C t*z^2+D t*z^3+E t*z^4=0 → z=u t) := by
  have hlower (t : T) : (3/4:ℝ)≤‖J t*B t‖ := by
    have h := norm_add_le (1-J t*B t) (J t*B t)
    rw [show (1-J t*B t)+(J t*B t)=(1:ℂ) by ring,norm_one] at h
    linarith [hbB t]
  have hBn (t : T) : J t*B t≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hlower t))
  have har (t : T) : 0≤a := (norm_nonneg _).trans (hbA t)
  have hratio (t : T) : ‖(J t*A t)/(J t*B t)‖≤(4/3:ℝ)*a := by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (hBn t))).2
    nlinarith [hlower t,hbA t,har t]
  obtain ⟨u,hu,hsize,hzero,hsmall,hunique⟩ := continuous_quartic_correction
    (fun t => J t*A t) (fun t => J t*B t) (fun t => J t*C t)
    (fun t => J t*D t) (fun t => J t*E t) (1/1000) (1/4)
    (hJ.mul hA) (hJ.mul hB) (hJ.mul hC) (hJ.mul hD) (hJ.mul hE)
    (by norm_num) hBn (by norm_num)
    (by
      intro t
      have hc := hbC t
      have hd := hbD t
      have he := hbE t
      have hl := hlower t
      norm_num at hc hd he hl ⊢
      nlinarith)
    (by
      intro t
      have hh := hratio t
      norm_num at hh ⊢
      nlinarith [ha])
  refine ⟨u,hu,?_,?_,?_⟩
  · intro t
    have hh := hsmall t
    have hq := hratio t
    norm_num at hh hq
    nlinarith [har t]
  · intro t
    have hj : J t≠0 := (mul_ne_zero_iff.mp (hBn t)).1
    apply (mul_eq_zero.mp (show J t*(A t+B t*u t+C t*u t^2+D t*u t^3+E t*u t^4)=0 by
      linear_combination hzero t)).resolve_left hj
  · intro t z hz hroot
    apply hunique t z hz
    linear_combination J t*hroot

#print axioms continuous_rate_quartic_correction
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
