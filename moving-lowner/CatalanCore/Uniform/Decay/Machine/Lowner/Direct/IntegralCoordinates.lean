module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralPoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Operations
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Complex Set
/-- Every real point in a nondegenerate piece has a unit-circle coordinate. -/
theorem unitCircle_representation {a h t : ℝ} (hh : 0<h) (ht : t∈Icc a (a+h)) :
    ∃u:ℂ,‖u‖=1 ∧ (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4 := by
  have htl := ht.1
  have htr := ht.2
  let x : ℝ := 2*(t-a)/h-1
  have hx : -1≤x ∧ x≤1 := by
    dsimp [x]
    constructor
    · have hp := div_nonneg (by linarith : 0≤2*(t-a)) hh.le
      linarith
    · have hp := (div_le_iff₀ hh).mpr (by linarith : 2*(t-a)≤2*h)
      linarith
  have hx2 : 0≤1-x^2 := by nlinarith [mul_nonneg (by linarith : 0≤1-x) (by linarith : 0≤1+x)]
  let u : ℂ := ⟨x,Real.sqrt (1-x^2)⟩
  have hn : Complex.normSq u=1 := by
    change x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2)=1
    nlinarith [Real.sq_sqrt hx2]
  have hu : ‖u‖=1 := by
    have he := Complex.normSq_eq_norm_sq u
    rw [hn] at he
    nlinarith [norm_nonneg u]
  have hi : u⁻¹=(starRingEnd ℂ) u := by rw [Complex.inv_def,hn]; simp
  refine ⟨u,hu,?_⟩
  rw [hi]
  have hs : u+(starRingEnd ℂ) u=(2*x:ℝ) := by apply Complex.ext <;> simp [u] <;> ring
  rw [hs]
  have hr : t=a+h/2+h*(2*x)/4 := by dsimp [x]; field_simp [ne_of_gt hh]; ring
  exact_mod_cast hr
/-- Ball enclosure yields a bound at every real point, not only at a chosen coordinate. -/
theorem Ball.norm_le_piece {a h : ℚ} {p : Ball} {f : ℝ→ℂ} (hh : 0<h)
    (hp : p.Encloses a h f) {t : ℝ} (ht : t∈Icc (a:ℝ) ((a+h:ℚ):ℝ)) :
    ‖f t‖≤(p.bound:ℝ) := by
  obtain ⟨u,hu,he⟩ := unitCircle_representation (a:=(a:ℝ)) (h:=(h:ℝ)) (Rat.cast_pos.mpr hh)
    (by simpa only [Rat.cast_add] using ht)
  apply Ball.norm_le_at p u (f t) hu
  exact hp t ht u hu (by simpa only [Complex.ofReal_ratCast] using he)
#print axioms unitCircle_representation
#print axioms Ball.norm_le_piece
end CatalanCore.Uniform.Decay.Machine.Direct
