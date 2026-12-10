module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

/-- Positive-denominator integer division is an outward fixed-point interval. -/
theorem floor_bounds (x : ℤ) (d S : ℕ) (hd : 0<d) (hS : 0<S) :
    (((x/(d:ℤ):ℤ):ℝ)/(S:ℝ) ≤ (x:ℝ)/(d:ℝ)/(S:ℝ)) ∧
    ((x:ℝ)/(d:ℝ)/(S:ℝ) ≤ (((x/(d:ℤ):ℤ):ℝ)+1)/(S:ℝ)) := by
  have hdZ : (0:ℤ)<d := by exact_mod_cast hd
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hSR : (0:ℝ)<S := by exact_mod_cast hS
  have hkey : (x:ℝ)=(d:ℝ)*((x/(d:ℤ):ℤ):ℝ)+((x%(d:ℤ):ℤ):ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod x (d:ℤ)).symm
  have hmod0 : (0:ℝ)≤((x%(d:ℤ):ℤ):ℝ) := by
    exact_mod_cast Int.emod_nonneg x (ne_of_gt hdZ)
  have hmod1 : ((x%(d:ℤ):ℤ):ℝ)<(d:ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos x hdZ
  constructor
  · apply div_le_div_of_nonneg_right _ hSR.le
    apply (le_div_iff₀ hdR).mpr
    nlinarith
  · apply div_le_div_of_nonneg_right _ hSR.le
    apply (div_le_iff₀ hdR).mpr
    nlinarith

/-- Termwise rounding never forms a growing rational denominator. -/
theorem rounded_term_bounds (a w : ℤ) (den wd scale : ℕ)
    (hd : 0<den) (hw : 0<wd) (hs : 0<scale) :
    let r : ℤ := a*(scale:ℤ)*w/((den*wd:ℕ):ℤ)
    (r:ℝ)/(scale:ℝ) ≤ (a:ℝ)/(den:ℝ)*(w:ℝ)/(wd:ℝ) ∧
      (a:ℝ)/(den:ℝ)*(w:ℝ)/(wd:ℝ) ≤ ((r:ℝ)+1)/(scale:ℝ) := by
  dsimp only
  have h := floor_bounds (a*(scale:ℤ)*w) (den*wd) scale (Nat.mul_pos hd hw) hs
  have he : ((a*(scale:ℤ)*w:ℤ):ℝ)/((den*wd:ℕ):ℝ)/(scale:ℝ)=
      (a:ℝ)/(den:ℝ)*(w:ℝ)/(wd:ℝ) := by
    push_cast
    field_simp
    <;> ring
  rw [he] at h
  exact h

#print axioms floor_bounds
#print axioms rounded_term_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
