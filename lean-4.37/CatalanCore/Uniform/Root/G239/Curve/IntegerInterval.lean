module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerSystemSound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

open CatalanCore.Uniform.Decay.CurveSign

def scaleBounds (a : ℤ) (b : Bounds) : Bounds :=
  if 0≤a then (a*b.1,a*b.2) else (a*b.2,a*b.1)

def liftBounds (b : Bounds) (S : ℤ) : RatInterval :=
  ⟨(b.1 : ℚ)/(S : ℚ),(b.2 : ℚ)/(S : ℚ)⟩

theorem intervalDot_ofFn {n : ℕ} (a : Fin n → ℤ) (b : Fin n → Bounds) :
    intervalDot (List.ofFn a) (List.ofFn b) =
      (∑ i, (scaleBounds (a i) (b i)).1, ∑ i, (scaleBounds (a i) (b i)).2) := by
  induction n with
  | zero => simp [intervalDot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, intervalDot, ih]
    by_cases ha : 0≤a 0
    · simp [scaleBounds,ha,Fin.sum_univ_succ]
    · simp [scaleBounds,ha,Fin.sum_univ_succ]

theorem liftBounds_scale (a S : ℤ) (b : Bounds) (hS : 0<S) :
    RatInterval.scale ((a : ℚ)/(S : ℚ)) (liftBounds b S) =
      liftBounds (scaleBounds a b) (S*S) := by
  have hs : (0 : ℚ)<(S : ℚ) := by exact_mod_cast hS
  by_cases ha : 0≤a
  · have ha' : (0 : ℚ)≤(a : ℚ)/(S : ℚ) :=
      div_nonneg (by exact_mod_cast ha) hs.le
    simp only [RatInterval.scale,scaleBounds,ha,ha',↓reduceIte,liftBounds,
      Int.cast_mul]
    apply congrArg₂ RatInterval.mk <;> field_simp <;> ring
  · have ha' : ¬(0 : ℚ)≤(a : ℚ)/(S : ℚ) := by
      have h : (a : ℚ)<0 := by exact_mod_cast (lt_of_not_ge ha)
      exact not_le.mpr (div_neg_of_neg_of_pos h hs)
    simp only [RatInterval.scale,scaleBounds,ha,ha',↓reduceIte,liftBounds,
      Int.cast_mul]
    apply congrArg₂ RatInterval.mk <;> field_simp <;> ring

theorem liftBounds_sum {n : ℕ} (b : Fin n → Bounds) (S : ℤ) :
    RatInterval.sum (fun i => liftBounds (b i) S) =
      liftBounds (∑ i, (b i).1, ∑ i, (b i).2) S := by
  change RatInterval.mk _ _ = RatInterval.mk _ _
  apply congrArg₂ RatInterval.mk <;>
    simp only [RatInterval.sum,liftBounds,Int.cast_sum,Finset.sum_div]

theorem preconditioned_sum {n : ℕ} (a : Fin n → ℤ) (b : Fin n → Bounds)
    (S : ℤ) (hS : 0<S) :
    RatInterval.sum (fun i => RatInterval.scale ((a i : ℚ)/(S : ℚ)) (liftBounds (b i) S)) =
      liftBounds (intervalDot (List.ofFn a) (List.ofFn b)) (S*S) := by
  simp_rw [liftBounds_scale _ _ _ hS]
  rw [liftBounds_sum,intervalDot_ofFn]

#print axioms intervalDot_ofFn
#print axioms liftBounds_scale
#print axioms liftBounds_sum
#print axioms preconditioned_sum

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
