module

public import CatalanCore.Uniform.Content.Generic.UR.RowIRLocal

@[expose] public section

/-! The lead read from exact bulk Gamma positions is the valuation of
the constant coefficient of the regular product. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

private theorem ir_const_facPow (d : K) (s : ℤ) :
    PowerSeries.constantCoeff (facPow d s) = d ^ s := by
  have hinv : PowerSeries.constantCoeff (facSer d) = d⁻¹ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, facSer, PowerSeries.coeff_mk]
    simp
  unfold facPow
  split_ifs with h
  · rw [map_pow, map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add,
      ← zpow_natCast, Int.toNat_of_nonneg h]
  · have hn : 0 ≤ -s := by omega
    rw [map_pow, hinv, ← zpow_natCast, Int.toNat_of_nonneg hn, inv_zpow, ← zpow_neg, neg_neg]

/-- The regular factor has a nonzero constant term at each integral site. -/
theorem ir_ureg_const_ne_zero [CharZero K] (C : Conf) (a : ℤ) :
    PowerSeries.coeff 0 (C.Ureg (K := K) a) ≠ 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Conf.Ureg, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  rw [ir_const_facPow]
  have h : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_mem_erase hb))
  exact zpow_ne_zero _ (by exact_mod_cast h)

/-- The lead in IR2, read by counting the signed orders at all the other
positions in the prime class. In the bulk every such difference has
valuation one. -/
theorem ir_lead_valuation {C : Conf} {p : ℕ} {a : ℤ}
    (bulk : Bulk v C p a) (ha : a ∈ C.cls p a) :
    v (PowerSeries.coeff 0 (C.Ureg a)) = (irLead C p a : WithTop ℤ) := by
  classical
  have hsite : ∀ b ∈ C.pts.erase a,
      v (PowerSeries.constantCoeff (facPow (((a - b : ℤ)) : K) (C.ord b))) =
        ((if b ∈ C.cls p a then C.ord b else 0 : ℤ) : WithTop ℤ) := by
    intro b hb
    rw [ir_const_facPow]
    by_cases hc : b ∈ C.cls p a
    · rw [if_pos hc, v_zpow_of (s := 1) (by simpa using bulk.same a ha b hc (ne_of_mem_erase hb))]
      simp
    · rw [if_neg hc, v_zpow_of (s := 0) (by simpa using bulk.other a ha b (mem_of_mem_erase hb) hc)]
      simp
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, Conf.Ureg, irLead, WithTop.coe_sum]
  have hprod : ∀ S : Finset ℤ, S ⊆ C.pts.erase a →
      v (PowerSeries.constantCoeff (∏ b ∈ S, facPow (((a - b : ℤ)) : K) (C.ord b))) =
        ∑ b ∈ S, ((if b ∈ C.cls p a then C.ord b else 0 : ℤ) : WithTop ℤ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [AddValuation.map_one]
    | insert b S hb ih =>
      intro hS
      rw [prod_insert hb, sum_insert hb, map_mul, AddValuation.map_mul,
        hsite b (hS (mem_insert_self _ _)), ih (fun c hc => hS (mem_insert_of_mem hc))]
  exact hprod _ (fun _ hb => hb)

end

end CatalanCore.Uniform.Content.Generic.UR
