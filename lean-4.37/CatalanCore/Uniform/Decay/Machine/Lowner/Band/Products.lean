module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Regular

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Set Polynomial CoverAux

def Separated (iv jv : ℝ × ℝ) : Prop := iv.2 ≤ jv.1 ∨ jv.2 ≤ iv.1

noncomputable def bandPolynomial (bs : List (ℝ × ℝ)) : Polynomial ℝ :=
  (bs.map fun iv => (X-C iv.1)*(X-C iv.2)).prod

def bandProduct (bs : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (bs.map fun iv => (x-iv.1)*(x-iv.2)).prod

theorem bandPolynomial_eval (bs : List (ℝ × ℝ)) (x : ℝ) :
    (bandPolynomial bs).eval x = bandProduct bs x := by
  induction bs with
  | nil => simp [bandPolynomial,bandProduct]
  | cons iv bs ih =>
    simpa only [bandPolynomial,bandProduct,List.map_cons,List.prod_cons,Polynomial.eval_mul,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using
      congrArg (fun y : ℝ => (x-iv.1)*(x-iv.2)*y) ih

theorem quadratic_negative_iff {a b x : ℝ} (hab : a ≤ b) :
    (x-a)*(x-b) < 0 ↔ x ∈ Ioo a b := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have hxa : x-a ≤ 0 := by linarith
      have hxb : x-b ≤ 0 := by linarith
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hxa hxb)) h
    · by_contra hn
      have hxa : 0 ≤ x-a := by linarith
      have hxb : 0 ≤ x-b := by linarith
      exact (not_lt_of_ge (mul_nonneg hxa hxb)) h
  · intro h
    exact mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (sub_neg.mpr h.2)

theorem separated_quadratic_positive {iv jv : ℝ × ℝ} {x : ℝ}
    (hs : Separated iv jv) (ho : jv.1 ≤ jv.2) (hx : x ∈ Ioo iv.1 iv.2) :
    0 < (x-jv.1)*(x-jv.2) := by
  rcases hs with h | h
  · exact mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
  · exact mul_pos (by linarith [hx.1]) (by linarith [hx.1])

theorem bandProduct_positive {bs : List (ℝ × ℝ)} {x : ℝ}
    (h : ∀ iv ∈ bs, 0 < (x-iv.1)*(x-iv.2)) : 0 < bandProduct bs x := by
  induction bs with
  | nil => simp [bandProduct]
  | cons iv bs ih =>
    change 0 < ((x-iv.1)*(x-iv.2))*bandProduct bs x
    exact mul_pos (h iv (by simp)) (ih (fun jv hjv => h jv (by simp [hjv])))

/-- A negative product must belong to one of the named open bands. -/
theorem bandProduct_negative_member {bs : List (ℝ × ℝ)} {x : ℝ}
    (ho : ∀ iv ∈ bs, iv.1 ≤ iv.2) (hn : bandProduct bs x < 0) :
    ∃ iv ∈ bs, x ∈ Ioo iv.1 iv.2 := by
  induction bs with
  | nil => norm_num [bandProduct] at hn
  | cons iv bs ih =>
    by_cases hq : (x-iv.1)*(x-iv.2) < 0
    · exact ⟨iv,by simp,(quadratic_negative_iff (ho iv (by simp))).mp hq⟩
    · have htail : bandProduct bs x < 0 := by
        by_contra ht
        have hh := mul_nonneg (le_of_not_gt hq) (le_of_not_gt ht)
        exact (not_lt_of_ge hh) hn
      obtain ⟨jv,hjv,hx⟩ := ih (fun jv hjv => ho jv (by simp [hjv])) htail
      exact ⟨jv,by simp [hjv],hx⟩

/-- Pairwise separation makes exactly the chosen quadratic negative inside a band. -/
theorem bandProduct_negative_of_member {bs : List (ℝ × ℝ)} {iv : ℝ × ℝ} {x : ℝ}
    (hs : bs.Pairwise Separated) (ho : ∀ jv ∈ bs, jv.1 ≤ jv.2)
    (hiv : iv ∈ bs) (hx : x ∈ Ioo iv.1 iv.2) : bandProduct bs x < 0 := by
  induction bs with
  | nil => simp at hiv
  | cons jv bs ih =>
    have hpair := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hiv with rfl | hiv
    · have htail : 0 < bandProduct bs x := bandProduct_positive (fun kv hkv =>
        separated_quadratic_positive (hpair.1 kv hkv) (ho kv (by simp [hkv])) hx)
      exact mul_neg_of_neg_of_pos ((quadratic_negative_iff (ho iv (by simp))).mpr hx) htail
    · have htail := ih hpair.2 (fun kv hkv => ho kv (by simp [hkv])) hiv
      have hsep : Separated iv jv := by
        rcases hpair.1 iv hiv with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hq := separated_quadratic_positive hsep (ho jv (by simp)) hx
      exact mul_neg_of_pos_of_neg hq htail

theorem discriminant_band_factor (d : Data) (h : d.Admissible) (bs : List (ℝ × ℝ))
    (hb : branches d.roots = bandPolynomial bs) (x : ℝ) :
    d.N.eval x^2-d.E.eval x = d.A*d.H.eval x^2*d.Q.eval x*bandProduct bs x := by
  have hc := congrArg (fun p : Polynomial ℝ => p.eval x) h.characteristic
  rw [hb] at hc
  simpa only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_C,
    bandPolynomial_eval] using hc

theorem Q_eval_positive (d : Data) (h : d.Admissible) (x : ℝ) : 0 < d.Q.eval x := by
  simp only [Data.Q,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C]
  nlinarith [sq_nonneg (x-d.ξ),sq_pos_of_pos h.η_pos]

theorem negative_discriminant_named_band (d : Data) (h : d.Admissible) (bs : List (ℝ × ℝ))
    (hb : branches d.roots = bandPolynomial bs) (ho : ∀ iv ∈ bs, iv.1 ≤ iv.2)
    {x : ℝ} (hn : d.N.eval x^2-d.E.eval x < 0) : ∃ iv ∈ bs, x ∈ Ioo iv.1 iv.2 := by
  apply bandProduct_negative_member ho
  rw [discriminant_band_factor d h bs hb x] at hn
  by_contra hprod
  have hp : 0 ≤ d.A*d.H.eval x^2*d.Q.eval x :=
    mul_nonneg (mul_nonneg h.A_pos.le (sq_nonneg _)) (Q_eval_positive d h x).le
  exact (not_lt_of_ge (mul_nonneg hp (le_of_not_gt hprod))) hn

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
