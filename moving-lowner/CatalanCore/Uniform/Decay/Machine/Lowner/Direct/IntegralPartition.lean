module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralError
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Complex Set MeasureTheory
 theorem piece_integrable {a b δ : ℝ} {K D R S v : ℝ→ℂ} (hab : a≤b) (hδ : δ<1)
    (hK : ContinuousOn K (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hR : ContinuousOn R (Icc a b))
    (hsquare : ∀t∈Icc a b,(R t)^2=S t)
    (hres : ∀t∈Icc a b,‖1-(v t)^2*(D t)^2*S t‖≤δ) :
    IntervalIntegrable (fun t=>K t/(D t*R t)) volume a b :=
  (hK.div (hD.mul hR) (piece_denominator_ne_zero hδ hsquare hres)).intervalIntegrable_of_Icc hab
 theorem partition_error_Ioo {f : ℝ→ℂ} (a : ℕ→ℝ) (N : ℕ) (c : ℕ→ℂ) (e : ℕ→ℝ)
    (ha₀ : a 0=0) (haN : a N=1)
    (hint : ∀k < N,IntervalIntegrable f volume (a k) (a (k+1)))
    (herr : ∀k < N,‖(∫t in a k..a (k+1),f t)-c k‖≤e k) :
    ‖(∫t in Ioo (0:ℝ) 1,f t)-∑k∈Finset.range N,c k‖≤∑k∈Finset.range N,e k := by
  have hp := partition_error a N c e hint herr
  rw [ha₀,haN,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at hp
  exact hp
 theorem partition_real_interval {f : ℝ→ℂ} (a : ℕ→ℝ) (N : ℕ) (c : ℕ→ℂ) (e : ℕ→ℝ)
    (ha₀ : a 0=0) (haN : a N=1)
    (hint : ∀k < N,IntervalIntegrable f volume (a k) (a (k+1)))
    (herr : ∀k < N,‖(∫t in a k..a (k+1),f t)-c k‖≤e k) :
    (∑k∈Finset.range N,c k).re-(∑k∈Finset.range N,e k)≤(∫t in Ioo (0:ℝ) 1,f t).re ∧
    (∫t in Ioo (0:ℝ) 1,f t).re≤(∑k∈Finset.range N,c k).re+(∑k∈Finset.range N,e k) :=
  real_interval_of_disk (partition_error_Ioo a N c e ha₀ haN hint herr)
#print axioms piece_integrable
#print axioms partition_error_Ioo
#print axioms partition_real_interval
end CatalanCore.Uniform.Decay.Machine.Direct
