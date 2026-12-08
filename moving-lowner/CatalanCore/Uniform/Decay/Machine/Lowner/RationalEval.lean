module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Presentation
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Polynomial
open scoped BigOperators

theorem rational_C (c : ℚ) : algebraMap ℚ RatFun c = RatFunc.C c := by
  rw [eq_ratCast]
  simpa only [Rat.cast_id] using (map_ratCast (RatFunc.C (K := ℚ)) c).symm

/-- Evaluation is regular at the point, so it respects the finite algebra used below. -/
def RegularAt (f : RatFun) (z : ℂ) : Prop :=
  Polynomial.eval₂ (algebraMap ℚ ℂ) z f.denom ≠ 0

theorem regularAt_add {f g : RatFun} {z : ℂ} (hf : RegularAt f z) (hg : RegularAt g z) : RegularAt (f + g) z := by
  intro h
  have hh := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z (RatFunc.denom_add_dvd f g) h
  rw [Polynomial.eval₂_mul] at hh
  exact mul_ne_zero hf hg hh

theorem regularAt_mul {f g : RatFun} {z : ℂ} (hf : RegularAt f z) (hg : RegularAt g z) : RegularAt (f * g) z := by
  intro h
  have hh := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z (RatFunc.denom_mul_dvd f g) h
  rw [Polynomial.eval₂_mul] at hh
  exact mul_ne_zero hf hg hh

theorem regularAt_const (c : ℚ) (z : ℂ) : RegularAt (algebraMap ℚ RatFun c) z := by
  rw [rational_C]
  unfold RegularAt
  rw [RatFunc.denom_C]; simp

theorem regularAt_neg {f : RatFun} {z : ℂ} (hf : RegularAt f z) : RegularAt (-f) z := by
  simpa using regularAt_mul (regularAt_const (-1) z) hf

theorem regularAt_sub {f g : RatFun} {z : ℂ} (hf : RegularAt f z) (hg : RegularAt g z) : RegularAt (f - g) z := by
  simpa only [sub_eq_add_neg] using regularAt_add hf (regularAt_neg hg)

theorem eval_add {f g : RatFun} {z : ℂ} (hf : RegularAt f z) (hg : RegularAt g z) :
    (f + g).evalC z = f.evalC z + g.evalC z := RatFunc.eval_add (algebraMap ℚ ℂ) z hf hg

theorem eval_mul {f g : RatFun} {z : ℂ} (hf : RegularAt f z) (hg : RegularAt g z) :
    (f * g).evalC z = f.evalC z * g.evalC z := RatFunc.eval_mul (algebraMap ℚ ℂ) z hf hg

theorem eval_neg {f : RatFun} {z : ℂ} (hf : RegularAt f z) : (-f).evalC z = -f.evalC z := by
  have hh := eval_mul (regularAt_const (-1) z) hf
  have hc : (algebraMap ℚ RatFun (-1)).evalC z = -1 := by
    rw [rational_C]
    unfold RatFun.evalC
    rw [RatFunc.eval_C]; simp
  rw [hc] at hh
  simpa using hh

theorem eval_sub {f g : RatFun} {z : ℂ} (hf : RegularAt f z) (hg : RegularAt g z) :
    (f - g).evalC z = f.evalC z - g.evalC z := by
  simpa only [sub_eq_add_neg, eval_neg hg] using eval_add hf (regularAt_neg hg)

theorem eval_fraction (p q : Polynomial ℚ) (z : ℂ)
    (hq : q.eval₂ (algebraMap ℚ ℂ) z ≠ 0) :
    RegularAt (algebraMap (Polynomial ℚ) RatFun p / algebraMap (Polynomial ℚ) RatFun q) z ∧
      (algebraMap (Polynomial ℚ) RatFun p / algebraMap (Polynomial ℚ) RatFun q).evalC z =
        p.eval₂ (algebraMap ℚ ℂ) z / q.eval₂ (algebraMap ℚ ℂ) z := by
  let f : RatFun := algebraMap (Polynomial ℚ) RatFun p / algebraMap (Polynomial ℚ) RatFun q
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hreg : RegularAt f z := by
    intro h
    exact hq (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z (RatFunc.denom_div_dvd p q) h)
  refine ⟨hreg, ?_⟩
  have hid : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have hh := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) z) hid
  simp only [Polynomial.eval₂_mul] at hh
  exact (div_eq_div_iff hreg hq).mpr hh

theorem simplePole_eval (c a : ℚ) {z : ℂ} (hz : z ≠ (a : ℂ)) :
    RegularAt (algebraMap ℚ RatFun c * (RatFunc.X - algebraMap ℚ RatFun a)⁻¹) z ∧
      (algebraMap ℚ RatFun c * (RatFunc.X - algebraMap ℚ RatFun a)⁻¹).evalC z = (c : ℂ) / (z - (a : ℂ)) := by
  have hh := eval_fraction (C c) (X - C a) z (by simpa using sub_ne_zero.mpr hz)
  simpa [map_sub, div_eq_mul_inv] using hh

theorem regularAt_sum {ι : Type*} (s : Finset ι) (f : ι → RatFun) {z : ℂ}
    (hf : ∀ j ∈ s, RegularAt (f j) z) : RegularAt (∑ j ∈ s, f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [RegularAt] using regularAt_const 0 z
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact regularAt_add (hf j (by simp)) (ih fun k hk => hf k (by simp [hk]))

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → RatFun) {z : ℂ}
    (hf : ∀ j ∈ s, RegularAt (f j) z) : (∑ j ∈ s, f j).evalC z = ∑ j ∈ s, (f j).evalC z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RatFun.evalC]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, eval_add (hf j (by simp))
      (regularAt_sum s f (fun k hk => hf k (by simp [hk]))), ih (fun k hk => hf k (by simp [hk]))]

end CatalanCore.Uniform.Decay.Machine.Lowner


