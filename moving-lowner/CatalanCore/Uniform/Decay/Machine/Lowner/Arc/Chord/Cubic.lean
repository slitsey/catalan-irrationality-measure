module
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Set

private theorem cubic_differences_ordered {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hst : s≤t) :
    t^3-s^3≤3*(t-s) ∧ t^3-s^3≤3*(t^2-s^2) := by
  have hs2 : s^2≤s := by nlinarith [hs.1,hs.2]
  have ht2 : t^2≤t := by nlinarith [ht.1,ht.2]
  have hst2 : s*t≤t := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) ht.1]
  have hq1 : 0≤3-(t^2+t*s+s^2) := by nlinarith [hs.2,ht.2]
  have hq2 : 0≤3*(t+s)-(t^2+t*s+s^2) := by nlinarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hst) hq1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hst) hq2]

 theorem cubic_differences {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |s^3-t^3|≤3*|s-t| ∧ |s^3-t^3|≤3*|s^2-t^2| := by
  rcases le_total s t with hst|hts
  · have h := cubic_differences_ordered hs ht hst
    have hp : s^3≤t^3 := pow_le_pow_left₀ hs.1 hst 3
    have hq : s^2≤t^2 := pow_le_pow_left₀ hs.1 hst 2
    simpa only [abs_of_nonpos (sub_nonpos.mpr hp),abs_of_nonpos (sub_nonpos.mpr hst),
      abs_of_nonpos (sub_nonpos.mpr hq),neg_sub] using h
  · have h := cubic_differences_ordered ht hs hts
    have hp : t^3≤s^3 := pow_le_pow_left₀ ht.1 hts 3
    have hq : t^2≤s^2 := pow_le_pow_left₀ ht.1 hts 2
    simpa only [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr hts),
      abs_of_nonneg (sub_nonneg.mpr hq)] using h

 theorem clock_differences {T s t : ℝ} (hT : 0≤T)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |T*s^3-T*t^3|≤(3*T)*|s-t| ∧ |T*s^3-T*t^3|≤(3*T)*|s^2-t^2| := by
  rw [←mul_sub,abs_mul,abs_of_nonneg hT]
  have h := cubic_differences hs ht
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h.1 hT]
  · nlinarith [mul_le_mul_of_nonneg_left h.2 hT]

#print axioms clock_differences
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc
