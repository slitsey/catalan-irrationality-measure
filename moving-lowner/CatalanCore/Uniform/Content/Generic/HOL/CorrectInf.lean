module

public import CatalanCore.Uniform.Content.Generic.HOL.Correct
public import CatalanCore.Uniform.Content.Generic.UR.InfForm

@[expose] public section

/-!
# Correctness of the polynomial part (spec §1.4 item 3; ledger entry C07)

The construction's polynomial part `polyPart (g · wtRF)` (Euclidean quotient `num / denom` of the reduced
fraction) is step 1b's `Conf.poly g = (g · num) /ₘ den`.  Hence `ℒ_∞ = Λ_c ∘ Poly` of the core
(`infForm`) is exactly the construction's `Λ_c (polyPart (g R))`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial CatalanCore.Uniform.Content.Generic.UR

noncomputable section

variable {K : Type*} [Field K]

/-- The Euclidean quotient of the reduced fraction `A / B` (`B` monic) is the quotient `A /ₘ B`. -/
theorem polyPart_div (A B : K[X]) (hB : B.Monic) :
    polyPart (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) = A /ₘ B := by
  have key : ∀ F : RatFunc K, F = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B →
      polyPart F = A /ₘ B := by
    intro F hF
    have hB0 : B ≠ 0 := hB.ne_zero
    have hd0 : F.denom ≠ 0 := RatFunc.denom_ne_zero F
    have hdm : F.denom.Monic := RatFunc.monic_denom F
    have h : algebraMap K[X] (RatFunc K) F.num / algebraMap K[X] (RatFunc K) F.denom =
        algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B :=
      (RatFunc.num_div_denom F).trans hF
    rw [div_eq_div_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hd0)
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hB0)] at h
    have hcross : F.num * B = A * F.denom :=
      RatFunc.algebraMap_injective K (by simpa only [map_mul] using h)
    have hA := modByMonic_add_div A B
    set q := A /ₘ B with hq
    set r := A %ₘ B with hr
    set n := F.num with hn
    set d := F.denom with hd
    have hr' : (n - q * d) * B = r * d := by linear_combination hcross - d * hA
    have hdeg : degree (n - q * d) < degree d := by
      by_cases hr0 : r = 0
      · have : (n - q * d) * B = 0 := by rw [hr', hr0, zero_mul]
        have h0 : n - q * d = 0 := by
          rcases mul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h hB0
        rw [h0, degree_zero, degree_eq_natDegree hd0]
        exact WithBot.bot_lt_coe _
      · have hrd : r * d ≠ 0 := mul_ne_zero hr0 hd0
        have hne : n - q * d ≠ 0 := by
          intro h0; apply hrd; rw [← hr', h0, zero_mul]
        have hlt : r.natDegree < B.natDegree :=
          natDegree_lt_natDegree hr0 (degree_modByMonic_lt A hB)
        have := congrArg natDegree hr'
        rw [natDegree_mul hne hB0, natDegree_mul hr0 hd0] at this
        apply degree_lt_degree
        omega
    have huniq := div_modByMonic_unique q (n - q * d) hdm ⟨by ring, hdeg⟩
    unfold polyPart
    rw [← divByMonic_eq_div _ hdm, huniq.1]
  exact key _ rfl

/-- The weight `R = ∏ (t - b)^{ord b}` as the quotient `num / den` of the core. -/
theorem wtRF_eq_num_div_den (conf : Conf) :
    wtRF K conf.pts conf.ord = algebraMap K[X] (RatFunc K) (Conf.num conf) /
      algebraMap K[X] (RatFunc K) (Conf.den conf) := by
  unfold wtRF Conf.num Conf.den
  rw [map_prod, map_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  have hx : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C ((b : ℤ) : K)) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 (Polynomial.X_sub_C_ne_zero _)
  rw [map_pow, map_pow]
  generalize algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C ((b : ℤ) : K)) = x at hx ⊢
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (conf.ord b)
  · rw [hn, zpow_natCast, Int.toNat_natCast]
    have : (-((n : ℤ))).toNat = 0 := by omega
    rw [this]; simp
  · rw [hn, zpow_neg, zpow_natCast, neg_neg, Int.toNat_natCast]
    have : (-(n : ℤ)).toNat = 0 := by omega
    rw [this]; simp [div_eq_inv_mul]

/-- **The polynomial part of the construction is the core's `Conf.poly`.** -/
theorem polyPart_eq_poly (conf : Conf) (g : K[X]) :
    polyPart (algebraMap K[X] (RatFunc K) g * wtRF K conf.pts conf.ord) = conf.poly g := by
  rw [wtRF_eq_num_div_den, ← mul_div_assoc, ← map_mul]
  rw [polyPart_div _ _ conf.den_monic]
  rfl

end

end CatalanCore.Uniform.Content.Generic.HOL
