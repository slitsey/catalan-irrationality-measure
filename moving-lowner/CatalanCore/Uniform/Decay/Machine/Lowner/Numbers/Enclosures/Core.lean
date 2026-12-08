module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program
public import CatalanCore.Uniform.Decay.Class.CurveSignRealEnclosure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open MeasureTheory Set
open CatalanCore.Uniform.Decay.CurveSign

def pairInterval (I : ℚ×ℚ) : RatInterval := ⟨I.1,I.2⟩

/-- The evaluator output is already uniform on the complete coefficient box,
so it applies at the exact geometric solution after coefficient containment. -/
theorem integral_enclosed {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (p : Params) (I : ℚ×ℚ) (h : evaluate A lo hi p=some I)
    (x : Fin n → ℝ) (hx : InBox lo hi x) (y : ℝ → ℂ)
    (hy : A.IsBranch x y) (hb : A.Bounded x y) :
    (pairInterval I).Contains (∫ t in Ioo (0:ℝ) 1,A.integrand x y t).re :=
  evaluate_correct A lo hi p I h x hx y hy hb

theorem scaled_real_enclosed {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (p : Params) (I : ℚ×ℚ) (h : evaluate A lo hi p=some I)
    (x : Fin n → ℝ) (hx : InBox lo hi x) (y : ℝ → ℂ)
    (hy : A.IsBranch x y) (hb : A.Bounded x y) (K : ℚ) :
    ((pairInterval I).scale K).Contains ((K:ℂ)*(∫ t in Ioo (0:ℝ) 1,A.integrand x y t)).re := by
  have hh := RatInterval.contains_scale (integral_enclosed A lo hi p I h x hx y hy hb) K
  simpa [Complex.mul_re] using hh

theorem value_enclosed {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)
    (p : Params) (I : ℚ×ℚ) (h : evaluate A lo hi p=some I)
    (x : Fin n → ℝ) (hx : InBox lo hi x) (y : ℝ → ℂ)
    (hy : A.IsBranch x y) (hb : A.Bounded x y) (K : ℚ) {v : ℂ}
    (hv : (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,A.integrand x y t)=v) :
    ((pairInterval I).scale K).Contains v.re := by
  rw [←hv]
  exact scaled_real_enclosed A lo hi p I h x hx y hy hb K

/-- Reuse a certificate on the coefficient image of a geometric box. -/
theorem mapped_value_enclosed {m n : ℕ} (A : CurveIntegral n)
    (glo ghi : Fin m → ℚ) (coefficients : (Fin m → ℝ) → Fin n → ℝ)
    (lo hi : Fin n → ℚ) (hmap : ∀ x,InBox glo ghi x → InBox lo hi (coefficients x))
    (p : Params) (I : ℚ×ℚ) (h : evaluate A lo hi p=some I)
    (x : Fin m → ℝ) (hx : InBox glo ghi x) (y : ℝ → ℂ)
    (hy : A.IsBranch (coefficients x) y) (hb : A.Bounded (coefficients x) y)
    (K : ℚ) {v : ℂ} (hv : (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,A.integrand (coefficients x) y t)=v) :
    ((pairInterval I).scale K).Contains v.re :=
  value_enclosed A lo hi p I h (coefficients x) (hmap x hx) y hy hb K hv

def inflate (I : RatInterval) (r : ℚ) : RatInterval := ⟨I.lo-r,I.hi+r⟩

/-- Optional centre-only transport. The analytic value-change bound must be
certified separately; no continuity estimate is inferred from a sample. -/
theorem center_radius_enclosed {I : RatInterval} {vc vx : ℝ} (hc : I.Contains vc)
    (r : ℚ) (herr : |vx-vc|≤(r:ℝ)) : (inflate I r).Contains vx := by
  obtain ⟨hl,hu⟩ := abs_le.mp herr
  constructor <;> simp only [inflate,Rat.cast_sub,Rat.cast_add] <;> linarith [hc.1,hc.2]

#print axioms integral_enclosed
#print axioms value_enclosed
#print axioms mapped_value_enclosed
#print axioms center_radius_enclosed
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures

