module

public import CatalanCore.Uniform.Content.Generic.TheoremD.ExistencePP
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

/-!
# Theorem D existence: the derivative `ratD` on `K(X)` and its expansions

`ratD` is the formal derivative of rational functions (a ring hom into the dual numbers). It commutes
with `laurent`, preserves regularity at a point, acts on principal parts by `ratD_pp`, and on expansions
by `ccn_ratD` / `ccn_iter_zero`.
-/

open Polynomial
namespace CatalanCore.Uniform.Content.Generic.TheoremD.Existence
section Deriv
variable {K : Type*} [Field K]

open TrivSqZeroExt in
/-- `P ↦ (P, P')` as a ring hom into the dual numbers over `K(X)`. -/
noncomputable def dPoly : K[X] →+* TrivSqZeroExt (RatFunc K) (RatFunc K) where
  toFun P := inl (algebraMap K[X] (RatFunc K) P) + inr (algebraMap K[X] (RatFunc K) (derivative P))
  map_one' := by simp
  map_zero' := by simp
  map_add' P Q := by
    simp only [map_add, TrivSqZeroExt.inr_add, TrivSqZeroExt.inl_add]
    abel
  map_mul' P Q := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul, derivative_mul]
      ring

lemma fst_dPoly (P : K[X]) : (dPoly P).fst = algebraMap K[X] (RatFunc K) P := by
  simp [dPoly]

lemma snd_dPoly (P : K[X]) : (dPoly P).snd = algebraMap K[X] (RatFunc K) (derivative P) := by
  simp [dPoly]

lemma dPoly_isUnit (y : nonZeroDivisors K[X]) : IsUnit (dPoly (K := K) y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_dPoly]
  refine IsUnit.mk0 _ ?_
  exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2
    (nonZeroDivisors.coe_ne_zero y)

noncomputable def dLift : RatFunc K →+* TrivSqZeroExt (RatFunc K) (RatFunc K) :=
  IsLocalization.lift (M := nonZeroDivisors K[X]) (dPoly_isUnit (K := K))

lemma dLift_algebraMap (P : K[X]) : dLift (algebraMap K[X] (RatFunc K) P) = dPoly P :=
  IsLocalization.lift_eq _ P

lemma fst_dLift (f : RatFunc K) : (dLift f).fst = f := by
  have : (TrivSqZeroExt.fstHom K (RatFunc K) (RatFunc K)).toRingHom.comp (dLift (K := K)) =
      RingHom.id (RatFunc K) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors K[X]) (RingHom.ext fun P => ?_)
    simp [dLift_algebraMap, fst_dPoly]
  exact DFunLike.congr_fun this f

/-- the derivative `d/dX` on rational functions. -/
noncomputable def ratD (f : RatFunc K) : RatFunc K := (dLift f).snd

lemma ratD_add (f g : RatFunc K) : ratD (f + g) = ratD f + ratD g := by
  simp [ratD]

lemma ratD_mul (f g : RatFunc K) : ratD (f * g) = f * ratD g + g * ratD f := by
  simp [ratD, TrivSqZeroExt.snd_mul, fst_dLift]
  ring

lemma ratD_algebraMap (P : K[X]) : ratD (algebraMap K[X] (RatFunc K) P) =
    algebraMap K[X] (RatFunc K) (derivative P) := by
  simp [ratD, dLift_algebraMap, snd_dPoly]

lemma ratD_C (c : K) : ratD (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, ratD_algebraMap]; simp

lemma ratD_X : ratD (RatFunc.X : RatFunc K) = 1 := by
  rw [← RatFunc.algebraMap_X, ratD_algebraMap]; simp

lemma ratD_one : ratD (1 : RatFunc K) = 0 := by
  have := ratD_C (K := K) 1
  simpa using this

lemma ratD_neg (f : RatFunc K) : ratD (-f) = -ratD f := by
  have h := ratD_add f (-f)
  rw [add_neg_cancel] at h
  have h0 : ratD (0 : RatFunc K) = 0 := by simp [ratD]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma ratD_sub (f g : RatFunc K) : ratD (f - g) = ratD f - ratD g := by
  rw [sub_eq_add_neg, ratD_add, ratD_neg, sub_eq_add_neg]

lemma ratD_pow (f : RatFunc K) (n : ℕ) : ratD (f ^ n) = n • f ^ (n - 1) * ratD f := by
  induction n with
  | zero => simp [ratD_one]
  | succ n ih =>
    rw [pow_succ, ratD_mul, ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, succ_nsmul, pow_succ]
      simp only [nsmul_eq_mul]
      push_cast
      ring

lemma ratD_inv (f : RatFunc K) (hf : f ≠ 0) : ratD f⁻¹ = -(f⁻¹ ^ 2) * ratD f := by
  have h := ratD_mul f f⁻¹
  rw [mul_inv_cancel₀ hf, ratD_one] at h
  have e : ratD f⁻¹ = f⁻¹ * (f * ratD f⁻¹) := by field_simp
  have h' : f * ratD f⁻¹ = -(f⁻¹ * ratD f) := by linear_combination -h
  rw [e, h']; ring

/-- `ratD` as a `K`-linear map. -/
noncomputable def ratDL : RatFunc K →ₗ[K] RatFunc K where
  toFun := ratD
  map_add' := ratD_add
  map_smul' c f := by
    rw [RatFunc.smul_eq_C_mul, ratD_mul, ratD_C, RingHom.id_apply, RatFunc.smul_eq_C_mul]
    ring

lemma ratDL_apply (f : RatFunc K) : ratDL f = ratD f := rfl


lemma ratD_smul (c : K) (f : RatFunc K) : ratD (c • f) = c • ratD f := ratDL.map_smul c f

lemma ratD_pp (a : K) (j : ℕ) : ratD (pp a j) = (-((j : K) + 1)) • pp a (j + 1) := by
  have hu := XsubC_ne (K := K) a
  have hdu : ratD (RatFunc.X - RatFunc.C a : RatFunc K) = 1 := by
    rw [ratD_sub, ratD_X, ratD_C, sub_zero]
  have hpow : ((RatFunc.X - RatFunc.C a : RatFunc K) ^ (j + 1)) ≠ 0 := pow_ne_zero _ hu
  unfold pp
  rw [ratD_inv _ hpow, ratD_pow, hdu, mul_one, RatFunc.smul_eq_C_mul]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  rw [inv_pow]
  field_simp
  simp only [map_sub, map_neg, map_one, map_natCast, map_add]
  push_cast
  ring


lemma ratD_iter_pp0 (a : K) (J : ℕ) :
    ratD^[J] (pp a 0) = (((-1 : K) ^ J * (J.factorial : K))) • pp a J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Function.iterate_succ_apply', ih, ratD_smul, ratD_pp, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

lemma regAt_algebraMap_poly (a : K) (P : K[X]) : RegAt a (algebraMap K[X] (RatFunc K) P) := by
  intro h; simp [RatFunc.denom_algebraMap] at h

lemma regAt_inv_algebraMap (a : K) {Q : K[X]} (hQ : Q.eval a ≠ 0) :
    RegAt a ((algebraMap K[X] (RatFunc K) Q)⁻¹) := by
  have : (algebraMap K[X] (RatFunc K) Q)⁻¹ =
      algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) Q := by simp
  rw [this]
  intro h
  exact hQ (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd _ _) h)

lemma ratD_regAt {a : K} {f : RatFunc K} (hf : RegAt a f) : RegAt a (ratD f) := by
  have hQ0 : RatFunc.denom f ≠ 0 := RatFunc.denom_ne_zero f
  set q := algebraMap K[X] (RatFunc K) (RatFunc.denom f) with hq
  have hq0 : q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hQ0
  have hfq : f * q = algebraMap K[X] (RatFunc K) (RatFunc.num f) := by
    calc f * q = (algebraMap K[X] (RatFunc K) (RatFunc.num f) / q) * q := by
          rw [hq, RatFunc.num_div_denom]
      _ = _ := div_mul_cancel₀ _ hq0
  have h1 := congrArg ratD hfq
  rw [ratD_mul, ratD_algebraMap, hq, ratD_algebraMap] at h1
  have h2 : ratD f = (algebraMap K[X] (RatFunc K) (derivative (RatFunc.num f)) -
      f * algebraMap K[X] (RatFunc K) (derivative (RatFunc.denom f))) * q⁻¹ := by
    rw [← hq] at h1
    field_simp
    linear_combination h1
  rw [h2]
  refine (regAtS a).mul_mem ((regAtS a).sub_mem (regAt_algebraMap_poly a _)
    ((regAtS a).mul_mem hf (regAt_algebraMap_poly a _))) (regAt_inv_algebraMap a hf)


lemma ratD_div (P Q : K[X]) (hQ : Q ≠ 0) :
    ratD (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      (algebraMap K[X] (RatFunc K) (derivative P) * algebraMap K[X] (RatFunc K) Q -
        algebraMap K[X] (RatFunc K) P * algebraMap K[X] (RatFunc K) (derivative Q)) /
        (algebraMap K[X] (RatFunc K) Q) ^ 2 := by
  have hq : (algebraMap K[X] (RatFunc K) Q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hQ
  rw [div_eq_mul_inv, ratD_mul, ratD_inv _ hq, ratD_algebraMap, ratD_algebraMap]
  field_simp
  ring

lemma ratD_laurent (r : K) (f : RatFunc K) :
    ratD (RatFunc.laurent r f) = RatFunc.laurent r (ratD f) := by
  induction f using RatFunc.induction_on with
  | f P Q hQ =>
    have hTQ : taylor r Q ≠ 0 := fun h => hQ ((Polynomial.taylor_eq_zero _ _).1 h)
    rw [RatFunc.laurent_div, ratD_div _ _ hTQ, ratD_div _ _ hQ]
    simp only [map_div₀, map_sub, map_mul, map_pow, RatFunc.laurent_algebraMap,
      ← Polynomial.taylor_derivative]

open scoped LaurentSeries in
lemma expansion_D {a : K} {f : RatFunc K} {φ ψ : PowerSeries K}
    (hφ : coeA (RatFunc.laurent a f) = (φ : LaurentSeries K))
    (hψ : coeA (RatFunc.laurent a (ratD f)) = (ψ : LaurentSeries K))
    (hQ0 : PowerSeries.constantCoeff ((taylor a (RatFunc.denom f) : K[X]) : PowerSeries K) ≠ 0) :
    ψ = PowerSeries.derivative (R := K) φ := by
  have hq0 : algebraMap K[X] (RatFunc K) (RatFunc.denom f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (RatFunc.denom_ne_zero f)
  have hfq : f * algebraMap K[X] (RatFunc K) (RatFunc.denom f) =
      algebraMap K[X] (RatFunc K) (RatFunc.num f) := by
    calc f * algebraMap K[X] (RatFunc K) (RatFunc.denom f) =
        (algebraMap K[X] (RatFunc K) (RatFunc.num f) / algebraMap K[X] (RatFunc K) (RatFunc.denom f)) *
          algebraMap K[X] (RatFunc K) (RatFunc.denom f) := by rw [RatFunc.num_div_denom]
      _ = _ := div_mul_cancel₀ _ hq0
  have e1 : φ * ((taylor a (RatFunc.denom f) : K[X]) : PowerSeries K) =
      ((taylor a (RatFunc.num f) : K[X]) : PowerSeries K) := by
    have := congrArg (fun g => coeA (RatFunc.laurent a g)) hfq
    simp only [map_mul, hφ, RatFunc.laurent_algebraMap, coeA_poly] at this
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul]; exact this
  have e2 : φ * ((derivative (taylor a (RatFunc.denom f)) : K[X]) : PowerSeries K) +
      ((taylor a (RatFunc.denom f) : K[X]) : PowerSeries K) * ψ =
      ((derivative (taylor a (RatFunc.num f)) : K[X]) : PowerSeries K) := by
    have h2 := congrArg (fun g => coeA (RatFunc.laurent a g)) (congrArg ratD hfq)
    simp only [ratD_mul, ratD_algebraMap, map_add, map_mul, RatFunc.laurent_algebraMap, coeA_poly,
      hφ, hψ, Polynomial.taylor_derivative] at h2
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_add, map_mul, map_mul]; exact h2
  have e3 := congrArg (PowerSeries.derivative (R := K)) e1
  rw [Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe] at e3
  simp only [smul_eq_mul] at e3
  have hQne : ((taylor a (RatFunc.denom f) : K[X]) : PowerSeries K) ≠ 0 := fun h => hQ0 (by simp [h])
  have : (ψ - PowerSeries.derivative (R := K) φ) * ((taylor a (RatFunc.denom f) : K[X]) : PowerSeries K) = 0 := by
    linear_combination e2 - e3
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hQne


lemma constCoeff_taylor_denom_ne {a : K} {f : RatFunc K} (hf : RegAt a f) :
    PowerSeries.constantCoeff ((taylor a (RatFunc.denom f) : K[X]) : PowerSeries K) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.taylor_coeff_zero]
  exact hf

lemma ccn_ratD {a : K} {f : RatFunc K} (hf : RegAt a f) (n : ℕ) :
    ccn a (n : ℤ) (ratD f) = ((n : K) + 1) * ccn a ((n : ℤ) + 1) f := by
  obtain ⟨φ, hφ, _⟩ := regular_expansion a f hf
  obtain ⟨ψ, hψ, _⟩ := regular_expansion a (ratD f) (ratD_regAt hf)
  have h := expansion_D hφ hψ (constCoeff_taylor_denom_ne hf)
  show (coeA (RatFunc.laurent a (ratD f))).coeff _ = _ * (coeA (RatFunc.laurent a f)).coeff _
  have e1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have e2 : ((n : ℤ)).natAbs = n := by omega
  rw [hψ, hφ, PowerSeries.coeff_coe, PowerSeries.coeff_coe, h, PowerSeries.coeff_derivative,
    if_neg (by omega), if_neg (by omega), e1, e2]
  ring

lemma regAt_iter {a : K} {f : RatFunc K} (hf : RegAt a f) (J : ℕ) : RegAt a (ratD^[J] f) := by
  induction J with
  | zero => simpa using hf
  | succ J ih => rw [Function.iterate_succ_apply']; exact ratD_regAt ih

lemma ccn_iter_zero {a : K} (J : ℕ) : ∀ {f : RatFunc K}, RegAt a f →
    ccn a 0 (ratD^[J] f) = (J.factorial : K) * ccn a (J : ℤ) f := by
  induction J with
  | zero => intro f _; simp
  | succ J ih =>
    intro f hf
    rw [Function.iterate_succ_apply, ih (ratD_regAt hf)]
    have := ccn_ratD hf J
    rw [this, Nat.factorial_succ]
    push_cast
    ring

end Deriv
end CatalanCore.Uniform.Content.Generic.TheoremD.Existence
