module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerDatum

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

private theorem lownerGroupTerms {α β A : Type*} [DecidableEq β] [CommSemiring A]
    (key : α → β) (c : α → A) (f : β → A) (s : Finset β)
    (l : List α) (hs : ∀ x ∈ l, key x ∈ s) :
    (l.map fun x => c x * f (key x)).sum =
      ∑ z ∈ s, ((l.filter fun x => key x = z).map c).sum * f z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun x hx => hs x (List.mem_cons_of_mem a hx))]
    have ha := hs a (List.mem_cons_self)
    have hc : (∑ z ∈ s, if key a = z then c a * f z else 0) = c a * f (key a) := by
      simp only [eq_comm (a := key a)]
      rw [Finset.sum_ite_eq', if_pos ha]
    rw [← hc]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : key a = z
    · subst z
      simp [add_mul]
    · simp [hz, Ne.symm hz]

/-- Group the compiled rational sum by its active normalized terms. -/
theorem lownerGroupedTerms {K : Type*} [Field K] [CharZero K] (S : CauchyScheme)
    (f : ℚ × ℕ → K) :
    (S.terms.map fun t => (t.2.2 : K) * f (t.1, t.2.1)).sum =
      ∑ t ∈ lownerActiveTerms S, (S.netCoeff t.1 t.2 : K) * f t := by
  let key := fun t : ℚ × ℕ × ℚ => (t.1, t.2.1)
  let keys := (S.terms.map key).toFinset
  have hk (t : ℚ × ℕ × ℚ) (ht : t ∈ S.terms) : key t ∈ keys := by
    simpa [keys] using List.mem_map.mpr ⟨t, ht, rfl⟩
  rw [lownerGroupTerms key (fun t : ℚ × ℕ × ℚ => (t.2.2 : K)) f keys S.terms hk]
  have he (t : ℚ × ℕ) :
      ((S.terms.filter fun a => key a = t).map fun a => (a.2.2 : K)).sum =
        (S.netCoeff t.1 t.2 : K) := by
    rw [CauchyScheme.netCoeff, Rat.cast_list_sum, List.map_map]
    simp [key, Prod.ext_iff, Function.comp_def]
  simp_rw [he]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hn => ?_
  have hz : S.netCoeff t.1 t.2 = 0 := by
    simpa [lownerActiveTerms, keys, key, ht] using hn
  simp [hz]

theorem lownerGrouped_eval {K : Type*} [Field K] [CharZero K] (S : CauchyScheme) (x : K) :
    (RatData.ofTerms S.terms).r x =
      ∑ t ∈ lownerActiveTerms S, (S.netCoeff t.1 t.2 : K) *
        ((x + (t.1 : K)) ^ t.2)⁻¹ := by
  simpa [RatData.r, RatData.ofTerms, Function.comp_def] using
    (lownerGroupedTerms S fun t => ((x + (t.1 : K)) ^ t.2)⁻¹)

theorem lownerGrouped_deriv {K : Type*} [Field K] [CharZero K] (S : CauchyScheme) (x : K) :
    (RatData.ofTerms S.terms).dr x =
      ∑ t ∈ lownerActiveTerms S, -((t.2 : K) * (S.netCoeff t.1 t.2 : K)) *
        ((x + (t.1 : K)) ^ (t.2 + 1))⁻¹ := by
  simpa [RatData.dr, RatData.ofTerms, Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
    (lownerGroupedTerms S fun t => -((t.2 : K) * ((x + (t.1 : K)) ^ (t.2 + 1))⁻¹))

end CatalanCore.Uniform.Content.Generic.UR
