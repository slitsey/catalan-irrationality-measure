module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.TimeInverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Set
 theorem clockDensity_bounds (b : Bool) {T x : ℝ} (hT : 0<T) (hx : x ∈ Icc (0:ℝ) 1) :
    clockDensity b T x≤30*T*x ∧ clockDensity b T x≤30*T*(1-x) := by
  have hx0 : 0≤x := hx.1
  have hx2 : x^2≤x := by nlinarith [hx.1,hx.2]
  have hx1 : x^2≤1 := by nlinarith [hx.1,hx.2]
  have hy : 0≤1-x := sub_nonneg.mpr hx.2
  have hy2 : (1-x)^2≤1-x := by nlinarith [hx.1,hx.2]
  have hy1 : (1-x)^2≤1 := by nlinarith [hx.1,hx.2]
  cases b
  · change 12*T*x^2*(1-x)≤30*T*x ∧ 12*T*x^2*(1-x)≤30*T*(1-x)
    constructor
    · calc
        _ ≤ 30*T*x*1 := by gcongr <;> first | positivity | nlinarith [hx.1,hx.2]
        _ = _ := mul_one _
    · calc
        _ ≤ 30*T*1*(1-x) := by gcongr <;> first | positivity | nlinarith [hx.1,hx.2]
        _ = _ := by ring
  · change 30*T*x^2*(1-x)^2≤30*T*x ∧ 30*T*x^2*(1-x)^2≤30*T*(1-x)
    constructor
    · calc
        _ ≤ 30*T*x*1 := by gcongr <;> first | positivity | nlinarith [hx.1,hx.2]
        _ = _ := mul_one _
    · calc
        _ ≤ 30*T*1*(1-x) := by gcongr <;> first | positivity | nlinarith [hx.1,hx.2]
        _ = _ := by ring

 theorem clock_difference_bound (b : Bool) {T K : ℝ} (hT : 0<T) (hk : 0≤K) {q q' : ℝ → ℝ}
    (hq : ∀ x, HasDerivAt q (q' x) x)
    (hB : ∀ x ∈ Ioo (0:ℝ) 1, clockDensity b T x≤K*q' x) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      |clock b T s-clock b T t|≤K*|q s-q t| := by
  let G : ℝ → ℝ := fun x => K*q x-clock b T x
  have hD x : HasDerivAt G (K*q' x-clockDensity b T x) x :=
    ((hq x).const_mul K).fun_sub (clock_hasDerivAt b T x)
  have hm : MonotoneOn G (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · intro x _; exact (hD x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hD x).deriv]
      exact sub_nonneg.mpr (hB x (by simpa only [interior_Icc] using hx))
  have ho : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s≤t →
      clock b T t-clock b T s≤K*|q t-q s| := by
    intro s hs t ht hst
    have hh := hm hs ht hst
    dsimp only [G] at hh
    have hab := mul_le_mul_of_nonneg_left (le_abs_self (q t-q s)) hk
    nlinarith
  intro s hs t ht
  rcases le_total s t with hst|hts
  · rw [abs_of_nonpos (sub_nonpos.mpr ((clock_strictMono b hT).monotoneOn hs ht hst)),neg_sub,abs_sub_comm (q s)]
    exact ho s hs t ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr ((clock_strictMono b hT).monotoneOn ht hs hts))]
    exact ho t ht s hs hts
 theorem clock_differences (b : Bool) {T : ℝ} (hT : 0<T) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |clock b T s-clock b T t|≤30*T*|s-t| ∧
    |clock b T s-clock b T t|≤15*T*|s^2-t^2| ∧
    |clock b T s-clock b T t|≤15*T*|(1-s)^2-(1-t)^2| := by
  have hreg := clock_difference_bound b hT (show 0≤30*T by positivity)
    (q := id) (q' := fun _ => 1) (fun x => hasDerivAt_id x)
    (fun x hx => by
      have hh := (clockDensity_bounds b hT (Ioo_subset_Icc_self hx)).1
      nlinarith [hx.2]) s hs t ht
  have htip := clock_difference_bound b hT (show 0≤15*T by positivity)
    (q := fun x => x^2) (q' := fun x => 2*x)
    (fun x => by convert (hasDerivAt_id x).fun_pow 2 using 1 <;> first | rfl | (simp [id_eq] <;> ring))
    (fun x hx => by
      have hh := (clockDensity_bounds b hT (Ioo_subset_Icc_self hx)).1
      nlinarith) s hs t ht
  have hend := clock_difference_bound b hT (show 0≤15*T by positivity)
    (q := fun x => 2*x-x^2) (q' := fun x => 2*(1-x))
    (fun x => by
      convert ((hasDerivAt_id x).const_mul 2).fun_sub ((hasDerivAt_id x).fun_pow 2) using 1 <;>
        simp [id_eq] <;> ring)
    (fun x hx => by
      have hh := (clockDensity_bounds b hT (Ioo_subset_Icc_self hx)).2
      nlinarith) s hs t ht
  refine ⟨hreg,htip,?_⟩
  have he : 2*s-s^2-(2*t-t^2) = -((1-s)^2-(1-t)^2) := by ring
  simpa only [he,abs_neg] using hend
#print axioms clock_differences
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc



