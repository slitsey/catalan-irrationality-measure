module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
open Arithmetic

theorem rounded_sign_bound (scale num den count : ℕ) (value : ℤ) (x : ℝ) (positive : Bool)
    (hs : 0<scale) (hd : 0<den)
    (hnum : if positive then value*(den : ℤ)≤-((num*scale : ℕ) : ℤ)
      else ((num*scale : ℕ) : ℤ)≤value*(den : ℤ))
    (herr : |(value : ℝ)/(scale : ℝ)-x|≤(count : ℝ)/(scale : ℝ)) :
    (num : ℝ)/den-(count : ℝ)/(scale : ℝ)≤ if positive then -x else x := by
  have he := abs_le.mp herr
  have hS : (0 : ℝ)<scale := by exact_mod_cast hs
  have hdenR : (0 : ℝ)<den := by exact_mod_cast hd
  cases positive
  · simp only [Bool.false_eq_true,ite_false] at hnum ⊢
    have hn : (num : ℝ)*(scale : ℝ)≤(value : ℝ)*(den : ℝ) := by exact_mod_cast hnum
    have hn' : (num : ℝ)/den≤(value : ℝ)/(scale : ℝ) :=
      (div_le_div_iff₀ hdenR hS).mpr hn
    linarith [he.1,he.2]
  · simp only [ite_true] at hnum ⊢
    have hn : (value : ℝ)*(den : ℝ)≤-(num : ℝ)*(scale : ℝ) := by
      have hn0 := Int.cast_mono (R := ℝ) hnum
      simpa only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,Nat.cast_mul,neg_mul] using hn0
    have hn' : (num : ℝ)/den≤-((value : ℝ)/(scale : ℝ)) := by
      rw [← neg_div]
      apply (div_le_div_iff₀ hdenR hS).mpr
      nlinarith
    linarith [he.1,he.2]

theorem integralSignCheck_sound (bases : Powers) (width : ℕ)
    (ha : 0<bases.a) (hb : 0<bases.b) (hc : 0<bases.c) (hw : 0<width)
    (u v : Kernel.Poly) (hub : u.bits=0) (hvb : v.bits=0)
    (positive : Bool) (num den : ℕ)
    (hcheck : integralSignCheck bases width u v positive num den=true) :
    let p := integrandValue bases width u v
    let f := approximateIntegrand (seedTime bases.d u) (seedTime bases.d v)
    (num : ℝ)/den-(2^p.readDepth : ℕ)/(bases.d : ℝ) ≤
      if positive then -(∫s in (0 : ℝ)..1,f s).re else (∫s in (0 : ℝ)..1,f s).re := by
  let p := integrandValue bases width u v
  have hh := hcheck
  simp only [integralSignCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hu,hv⟩,hstate⟩,ha2,hd,hdb,hdc,hdd,hden,hnum⟩ := hh
  change p.denominator.b=0 at hdb
  change p.denominator.c=0 at hdc
  change p.denominator.d=1 at hdd
  have hD : p.denominator.value bases=2^p.denominator.a*bases.d := by
    simp only [Powers.value,hdb,hdc,hdd,ha2,pow_zero,pow_one,mul_one,one_mul]
  have hr := integrandValue_realizes bases width bases.d ha hb hc hd ha2 rfl hw u v hub hvb hu hv
  have herr := hr.integral_error hd hstate hD
  exact rounded_sign_bound bases.d num den (2^p.readDepth) (integralRounded width p).1 _ positive
    hd hden hnum herr
#print axioms integralSignCheck_sound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
