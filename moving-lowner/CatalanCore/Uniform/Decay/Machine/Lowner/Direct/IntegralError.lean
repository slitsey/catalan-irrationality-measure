module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralPoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Complex Set MeasureTheory
/-- Residual and one sign observation control the reciprocal on the entire piece. -/
theorem piece_pointwise {a b t₀ δ : ℝ} {K D R S v : ℝ→ℂ} {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hδ : δ<1)
    (hD : ContinuousOn D (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (hsquare : ∀t∈Icc a b,(R t)^2=S t)
    (hres : ∀t∈Icc a b,‖1-(v t)^2*(D t)^2*S t‖≤δ)
    (ht₀ : t₀∈Icc a b) (hsign : 0<σ*(v t₀*D t₀*R t₀).re) :
    ∀t∈Icc a b,‖K t/(D t*R t)-(σ:ℂ)*K t*v t‖≤‖K t*v t‖*δ/(1-δ) := by
  have he : ∀t∈Icc a b,‖1-(v t*D t*R t)^2‖≤δ := by
    intro t ht
    convert hres t ht using 1
    rw [←hsquare t ht]
    congr 1
    ring
  have hc : ContinuousOn (fun t=>v t*D t*R t) (Icc a b) := (hv.mul hD).mul hR
  rcases hσ with rfl | rfl
  · have hp := residual_positive_on hc hδ he ht₀ (by simpa using hsign)
    intro t ht
    simpa using quotient_error_one (K t) (D t) (R t) (v t) δ hδ (hp t ht).le (he t ht)
  · have hn : ∀t∈Icc a b,‖1-(-(v t*D t*R t))^2‖≤δ := by
      intro t ht
      simpa only [neg_sq] using he t ht
    have hp := residual_positive_on hc.neg hδ hn ht₀ (by simpa using hsign)
    intro t ht
    have hh := quotient_error_one (K t) (D t) (R t) (-v t) δ hδ
      (by simpa only [neg_mul] using (show 0≤(-(v t*D t*R t)).re from (hp t ht).le))
      (by simpa only [neg_mul] using hn t ht)
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,mul_neg,norm_neg] using hh
/-- The residual itself supplies nonvanishing, without a separate lower-bound certificate. -/
theorem piece_denominator_ne_zero {a b δ : ℝ} {D R S v : ℝ→ℂ} (hδ : δ<1)
    (hsquare : ∀t∈Icc a b,(R t)^2=S t)
    (hres : ∀t∈Icc a b,‖1-(v t)^2*(D t)^2*S t‖≤δ) :
    ∀t∈Icc a b,D t*R t≠0 := by
  intro t ht hz
  have he := hres t ht
  rw [←hsquare t ht] at he
  have hh : (v t)^2*(D t)^2*(R t)^2=0 := by
    calc _ = (v t)^2*(D t*R t)^2 := by ring
         _ = 0 := by rw [hz]; ring
  rw [hh] at he
  norm_num at he
  linarith
/-- Explicit complex disk around the integrated polynomial approximation. -/
theorem piece_error {a b t₀ δ C : ℝ} {K D R S v : ℝ→ℂ} {σ : ℝ}
    (hab : a≤b) (hσ : σ=1 ∨ σ= -1) (hδ : δ<1)
    (hK : ContinuousOn K (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hR : ContinuousOn R (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hsquare : ∀t∈Icc a b,(R t)^2=S t)
    (hres : ∀t∈Icc a b,‖1-(v t)^2*(D t)^2*S t‖≤δ)
    (hKv : ∀t∈Icc a b,‖K t*v t‖≤C)
    (ht₀ : t₀∈Icc a b) (hsign : 0<σ*(v t₀*D t₀*R t₀).re) :
    ‖(∫t in a..b,K t/(D t*R t))-(σ:ℂ)*(∫t in a..b,K t*v t)‖≤
      (b-a)*(C*δ/(1-δ)) := by
  have hden := piece_denominator_ne_zero hδ hsquare hres
  have hf : ContinuousOn (fun t=>K t/(D t*R t)) (Icc a b) := hK.div (hD.mul hR) hden
  have hg : ContinuousOn (fun t=>(σ:ℂ)*K t*v t) (Icc a b) := (continuousOn_const.mul hK).mul hv
  have hδ0 : 0≤δ := (norm_nonneg _).trans (hres t₀ ht₀)
  have hp := piece_pointwise (K:=K) hσ hδ hD hR hv hsquare hres ht₀ hsign
  have herr : ∀t∈uIoc a b,‖K t/(D t*R t)-(σ:ℂ)*K t*v t‖≤C*δ/(1-δ) := by
    intro t ht
    rw [uIoc_of_le hab] at ht
    have ht' : t∈Icc a b := ⟨ht.1.le,ht.2⟩
    exact (hp t ht').trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hKv t ht') hδ0) (by linarith))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const herr
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable_of_Icc hab)] at hh
  have hid : (∫t in a..b,(σ:ℂ)*K t*v t)=(σ:ℂ)*(∫t in a..b,K t*v t) := by
    simp only [mul_assoc,intervalIntegral.integral_const_mul]
  rw [hid,abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  simpa only [mul_comm] using hh
/-- Include the radius of a polynomial enclosure of K*v in the integral error. -/
theorem piece_error_with_approximation {a b t₀ δ C r : ℝ} {K D R S v g : ℝ→ℂ} {σ : ℝ} {c : ℂ}
    (hab : a≤b) (hσ : σ=1 ∨ σ= -1) (hδ : δ<1)
    (hK : ContinuousOn K (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hR : ContinuousOn R (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hsquare : ∀t∈Icc a b,(R t)^2=S t)
    (hres : ∀t∈Icc a b,‖1-(v t)^2*(D t)^2*S t‖≤δ)
    (hKv : ∀t∈Icc a b,‖K t*v t‖≤C)
    (ht₀ : t₀∈Icc a b) (hsign : 0<σ*(v t₀*D t₀*R t₀).re)
    (hg : IntervalIntegrable g volume a b)
    (happrox : ∀t∈Icc a b,‖K t*v t-g t‖≤r)
    (hc : (∫t in a..b,g t)=c) :
    ‖(∫t in a..b,K t/(D t*R t))-(σ:ℂ)*c‖≤
      (b-a)*(r+C*δ/(1-δ)) := by
  have hmain := piece_error hab hσ hδ hK hD hR hv hsquare hres hKv ht₀ hsign
  have hvint : IntervalIntegrable (fun t=>K t*v t) volume a b := (hK.mul hv).intervalIntegrable_of_Icc hab
  have hpoly : ‖(∫t in a..b,K t*v t)-c‖≤(b-a)*r := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht =>
      happrox t (by rw [uIoc_of_le hab] at ht; exact ⟨ht.1.le,ht.2⟩))
    rw [intervalIntegral.integral_sub hvint hg,hc,abs_of_nonneg (sub_nonneg.mpr hab)] at hh
    simpa only [mul_comm] using hh
  have hnorm : ‖(σ:ℂ)‖=1 := by rcases hσ with rfl | rfl <;> norm_num
  have herr : ‖(σ:ℂ)*((∫t in a..b,K t*v t)-c)‖≤(b-a)*r := by
    rw [norm_mul,hnorm,one_mul]
    exact hpoly
  have hid : (∫t in a..b,K t/(D t*R t))-(σ:ℂ)*c=
      ((∫t in a..b,K t/(D t*R t))-(σ:ℂ)*(∫t in a..b,K t*v t))+
      (σ:ℂ)*((∫t in a..b,K t*v t)-c) := by ring
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add hmain herr).trans (by ring_nf; exact le_rfl))
/-- Read an explicit real interval from a complex disk. -/
theorem real_interval_of_disk {z c : ℂ} {e : ℝ} (h : ‖z-c‖≤e) :
    c.re-e≤z.re ∧ z.re≤c.re+e := by
  have hh := (Complex.abs_re_le_norm (z-c)).trans h
  rw [Complex.sub_re,abs_le] at hh
  constructor <;> linarith
/-- Piecewise errors add over any finite partition. -/
theorem partition_error {f : ℝ→ℂ} (a : ℕ→ℝ) (N : ℕ) (c : ℕ→ℂ) (e : ℕ→ℝ)
    (hint : ∀k < N,IntervalIntegrable f volume (a k) (a (k+1)))
    (herr : ∀k < N,‖(∫t in a k..a (k+1),f t)-c k‖≤e k) :
    ‖(∫t in a 0..a N,f t)-∑k∈Finset.range N,c k‖≤∑k∈Finset.range N,e k := by
  rw [←intervalIntegral.sum_integral_adjacent_intervals hint,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k hk=>herr k (Finset.mem_range.mp hk)))
#print axioms piece_pointwise
#print axioms piece_denominator_ne_zero
#print axioms piece_error
#print axioms piece_error_with_approximation
#print axioms real_interval_of_disk
#print axioms partition_error
end CatalanCore.Uniform.Decay.Machine.Direct
