module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPattern
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerReduction
public import CatalanCore.Uniform.Content.Generic.HOL.FrameRat

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

section

variable {K : Type*} [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)}

theorem lownerLambda_shift_bulk {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (s : ℚ) (i : ℕ) (hden : ¬ p ∣ s.den)
    (hsmall : ((s.den : ℤ) * (i : ℤ) + s.num).natAbs < p ^ 2) :
    (i : K) + (s : K) = 0 ∨ v ((i : K) + (s : K)) ≤ (1 : ℕ) := by
  let z : ℤ := (s.den : ℤ) * (i : ℤ) + s.num
  have hden' : (s.den : K) ≠ 0 := by exact_mod_cast s.den_nz
  have he : (i : K) + (s : K) = (z : K) / (s.den : K) := by
    rw [Rat.cast_def]
    push_cast [z]
    field_simp
  rw [he]
  by_cases hz : z = 0
  · left
    simp [hz]
  · right
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, lownerNatUnitVal hpv hden,
      neg_zero, add_zero]
    exact v_int_le_one hp hpv hz hsmall

/-- The grouped normalized prefixes. The valuation bound is incurred only
by the active terms, so cancellation of written arms is allowed. -/
theorem lownerLambda_prefix_integral {p : ℕ} (hpv : PAdicVal v p)
    {P x : K} (hP : v P = 1) (hx : 0 ≤ v x) (S : CauchyScheme)
    (n kf kd W : ℕ)
    (hc : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hshift : ∀ i < n, ∀ a ∈ lownerActiveTerms S,
      (i : K) + (a.1 : K) = 0 ∨ v ((i : K) + (a.1 : K)) ≤ (W : ℕ))
    (hf : ∀ a ∈ lownerActiveTerms S, a.2 * W ≤ kf)
    (hd : ∀ a ∈ lownerActiveTerms S, (a.2 + 1) * W ≤ kd) :
    0 ≤ v (P ^ kf * (RatData.ofTerms S.terms).f n) ∧
      0 ≤ v (P ^ kd * (x + (RatData.ofTerms S.terms).dsum n)) := by
  have hv (e : ℕ) : v (P ^ e) = (e : WithTop ℤ) := by
    rw [AddValuation.map_pow, hP, nsmul_one]
  constructor
  · unfold RatData.f
    rw [Finset.mul_sum]
    refine AddValuation.map_le_sum v fun i hi => ?_
    rw [lownerGrouped_eval, Finset.mul_sum]
    refine AddValuation.map_le_sum v fun a ha => ?_
    rw [AddValuation.map_mul, AddValuation.map_mul, hv, ← add_assoc]
    exact nonneg_of_parts (lownerRatIntegral hpv _ (hc a ha))
      (HOL.v_inv_pow_ge (hshift i (Finset.mem_range.mp hi) a ha) a.2) (hf a ha)
  · unfold RatData.dsum
    rw [mul_add, Finset.mul_sum]
    apply le_trans (le_min ?_ ?_) (v.map_add _ _)
    · rw [AddValuation.map_mul, hv]
      exact add_nonneg (by exact_mod_cast Nat.zero_le kd) hx
    · refine AddValuation.map_le_sum v fun i hi => ?_
      rw [lownerGrouped_deriv, Finset.mul_sum]
      refine AddValuation.map_le_sum v fun a ha => ?_
      rw [AddValuation.map_mul, AddValuation.map_mul, hv, AddValuation.map_neg, AddValuation.map_mul,
        ← add_assoc]
      have ha0 := add_nonneg (hpv.nat_nonneg a.2) (lownerRatIntegral hpv _ (hc a ha))
      exact nonneg_of_parts ha0
        (HOL.v_inv_pow_ge (hshift i (Finset.mem_range.mp hi) a ha) (a.2 + 1)) (hd a ha)

/-- At an ordinary prime the global active depth normalizes the whole
frame even if the local active depth is smaller. -/
theorem lownerLambda_compiled_polarDepth {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    {P x : K} (hP : v P = 1) (hx : 0 ≤ v x) (S : CauchyScheme)
    (r m : ℕ) (I : List ℕ) (T : ℕ)
    (hT : ∀ t ∈ (frameOfCell (RatData.ofTerms S.terms) x r m I).nodes, t.toNat ≤ T)
    (hc : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hs : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ a.1.den)
    (hsmall : ∀ i < T, ∀ a ∈ lownerActiveTerms S,
      ((a.1.den : ℤ) * (i : ℤ) + a.1.num).natAbs < p ^ 2) :
    (frameOfCell (RatData.ofTerms S.terms) x r m I).PolarDepth v P (lownerLambdaDepth S) := by
  let F := frameOfCell (RatData.ofTerms S.terms) x r m I
  let d := lownerLambdaDepth S
  have hpre (t : ℤ) (ht : t ∈ F.nodes) :=
    lownerLambda_prefix_integral hpv hP hx S t.toNat d (d + 1) 1 hc
      (fun i hi a ha => lownerLambda_shift_bulk hp hpv a.1 i (hs a ha)
        (hsmall i (hi.trans_le (hT t ht)) a ha))
      (fun a ha => by simpa [d, lownerLambdaDepth] using (Finset.le_sup (f := Prod.snd) ha))
      (fun a ha => by
        simpa [d, lownerLambdaDepth] using Nat.succ_le_succ (Finset.le_sup (f := Prod.snd) ha))
  refine ⟨fun t ht => (hpre t ht).1, ?_⟩
  intro t ht
  have he := (hpre t (Finset.mem_union_left _ (Finset.mem_inter.mp ht).1)).2
  simpa [F, frameOfCell, CauchyFrame.ofRat, RatData.diag] using he

end
end CatalanCore.Uniform.Content.Generic.UR
