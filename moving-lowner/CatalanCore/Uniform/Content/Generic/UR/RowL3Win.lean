module

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

/-!
# Row L3, the window identity (spec A2, [F1] Prop 3.3), pure algebra

Expansion at a window point `i`: the inverse powers `(i + w)^{-m}` in `K⟦w⟧` and the coefficient formula
`[w^n] (i + w)^{-(d+1)} = (−1)^n C(d + n, d) i^{−(d+1+n)}` (this is `D^J` of `u^{-m}` at `u = i`, the weight of the
alive part).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open PowerSeries

section Inv

variable {K : Type*} [Field K]

/-- `(i + w)^{-(d+1)}` as a power series in `w`. -/
noncomputable def invLinPow (i : K) (d : ℕ) : K⟦X⟧ :=
  C (i⁻¹ ^ (d + 1)) * rescale (-(i⁻¹)) (invOneSubPow K (d + 1)).val

lemma mul_invLinPow {i : K} (hi : i ≠ 0) (d : ℕ) :
    (X + C i) ^ (d + 1) * invLinPow i d = 1 := by
  have h0 : i * -(i⁻¹) = -1 := by field_simp
  have h1 : (X + C i : K⟦X⟧) = C i * rescale (-(i⁻¹)) (1 - X) := by
    rw [map_sub, map_one, rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul, h0, map_neg,
      map_one]
    ring
  have h2 : (1 - X : K⟦X⟧) ^ (d + 1) * (invOneSubPow K (d + 1)).val = 1 := by
    have := (invOneSubPow K (d + 1)).inv_val
    rwa [invOneSubPow_inv_eq_one_sub_pow] at this
  have h3 : (C i) ^ (d + 1) * C (i⁻¹ ^ (d + 1)) = (1 : K⟦X⟧) := by
    rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hi, one_pow, map_one]
  rw [invLinPow, h1, mul_pow, ← map_pow (rescale (-i⁻¹)) (1 - X) (d + 1)]
  calc C i ^ (d + 1) * rescale (-i⁻¹) ((1 - X) ^ (d + 1)) *
        (C (i⁻¹ ^ (d + 1)) * rescale (-i⁻¹) (invOneSubPow K (d + 1)).val)
      = (C i ^ (d + 1) * C (i⁻¹ ^ (d + 1))) *
          rescale (-i⁻¹) ((1 - X) ^ (d + 1) * (invOneSubPow K (d + 1)).val) := by
        rw [map_mul]; ring
    _ = 1 := by rw [h3, h2, map_one, one_mul]

lemma coeff_invLinPow (i : K) (d n : ℕ) :
    coeff n (invLinPow i d) = (-1) ^ n * ((d + n).choose d : K) * (i⁻¹) ^ (d + 1 + n) := by
  rw [invLinPow, invOneSubPow_val_succ_eq_mk_add_choose, rescale_mk, coeff_C_mul, coeff_mk,
    neg_pow, pow_add]
  ring

end Inv

section Window

variable {K : Type*} [Field K]

/-- Integral power series: every coefficient has `v ≥ 0`. -/
def IntSer (v : AddValuation K (WithTop ℤ)) (f : K⟦X⟧) : Prop := ∀ n, 0 ≤ v (coeff n f)

/-- Integral polynomial. -/
def IntPoly (v : AddValuation K (WithTop ℤ)) (f : Polynomial K) : Prop := ∀ n, 0 ≤ v (f.coeff n)

lemma v_natCast_nonneg_L3 (v : AddValuation K (WithTop ℤ)) (n : ℕ) : 0 ≤ v (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by simp)) (v.map_add _ _)

variable {v : AddValuation K (WithTop ℤ)}

lemma IntSer.of_poly {f : Polynomial K} (h : IntPoly v f) : IntSer v (f : K⟦X⟧) := fun n => by
  rw [Polynomial.coeff_coe]; exact h n

lemma IntPoly.of_ser {f : Polynomial K} (h : IntSer v (f : K⟦X⟧)) : IntPoly v f := fun n => by
  have := h n
  rwa [Polynomial.coeff_coe] at this

lemma IntSer.mul {f g : K⟦X⟧} (hf : IntSer v f) (hg : IntSer v g) : IntSer v (f * g) := fun n => by
  rw [coeff_mul]
  refine v.map_le_sum fun p _ => ?_
  rw [v.map_mul]
  exact add_nonneg (hf _) (hg _)

lemma IntPoly.mul {f g : Polynomial K} (hf : IntPoly v f) (hg : IntPoly v g) : IntPoly v (f * g) := by
  refine IntPoly.of_ser ?_
  rw [Polynomial.coe_mul]
  exact (IntSer.of_poly hf).mul (IntSer.of_poly hg)

lemma IntPoly.sub {f g : Polynomial K} (hf : IntPoly v f) (hg : IntPoly v g) : IntPoly v (f - g) :=
  fun n => by
    rw [Polynomial.coeff_sub]
    exact le_trans (le_min (hf n) (hg n)) (v.map_sub _ _)

lemma IntSer.inv {f : K⟦X⟧} (hf : IntSer v f) (h0 : v (constantCoeff f) = 0) : IntSer v f⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv]
    have h1 : v (-(constantCoeff f)⁻¹) = 0 := by rw [v.map_neg, v.map_inv, h0]; simp
    split_ifs with hn
    · rw [v.map_inv, h0]; simp
    · rw [v.map_mul, h1, zero_add]
      refine v.map_le_sum fun x _ => ?_
      split_ifs with hlt
      · rw [v.map_mul]
        exact add_nonneg (hf _) (ih _ hlt)
      · simp

lemma IntPoly.taylor {f : Polynomial K} {i : K} (hf : IntPoly v f) (hi : 0 ≤ v i) :
    IntPoly v (Polynomial.taylor i f) := by
  intro n
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
  refine v.map_le_sum fun m _ => ?_
  rw [v.map_mul]
  refine add_nonneg ?_ (by rw [v.map_pow]; exact nsmul_nonneg hi m)
  rw [Polynomial.hasseDeriv_coeff, v.map_mul]
  exact add_nonneg (v_natCast_nonneg_L3 v _) (hf _)

/-- A polynomial with a unit constant term stays a unit at a point of positive valuation. -/
lemma v_eval_eq_zero {D : Polynomial K} (hD : IntPoly v D) (hD0 : v (D.coeff 0) = 0) {i : K}
    (hi : 0 < v i) : v (D.eval i) = 0 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', add_comm]
  have hr : 0 < v (∑ m ∈ Finset.range (D.natDegree), D.coeff (m + 1) * i ^ (m + 1)) := by
    refine v.map_lt_sum (by simp) fun m _ => ?_
    rw [v.map_mul, v.map_pow]
    have hm : v i ≤ (m + 1) • v i := by
      rw [succ_nsmul]; exact le_add_of_nonneg_left (nsmul_nonneg hi.le m)
    exact lt_of_lt_of_le hi (le_trans hm (le_add_of_nonneg_left (hD _)))
  have h0 : v (D.coeff 0 * i ^ 0) = 0 := by simpa using hD0
  rw [v.map_add_eq_of_lt_left (by rw [h0]; exact hr), h0]

/-- `S = G N D⁻¹`, the series whose truncation below the pole order is the polynomial `T`. -/
noncomputable def winSer (G N D : Polynomial K) : K⟦X⟧ :=
  (G : K⟦X⟧) * (N : K⟦X⟧) * (D : K⟦X⟧)⁻¹

lemma winSer_mul (G N D : Polynomial K) (hD : D.coeff 0 ≠ 0) :
    winSer G N D * (D : K⟦X⟧) = (G : K⟦X⟧) * (N : K⟦X⟧) := by
  have h : (D : K⟦X⟧) * (D : K⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rwa [Polynomial.constantCoeff_coe])
  unfold winSer
  calc (G : K⟦X⟧) * N * (D : K⟦X⟧)⁻¹ * D = (G : K⟦X⟧) * N * ((D : K⟦X⟧) * (D : K⟦X⟧)⁻¹) := by ring
    _ = _ := by rw [h, mul_one]

/-- The polynomial division `G N = T D + X^L Q` with `T` the truncation of `S` below `L`. -/
lemma exists_winQ (G N D : Polynomial K) (L : ℕ) (hD : D.coeff 0 ≠ 0) :
    ∃ Q : Polynomial K, G * N =
      PowerSeries.trunc L (winSer G N D) * D + (Polynomial.X : Polynomial K) ^ L * Q := by
  set T := PowerSeries.trunc L (winSer G N D) with hT
  have hdvd : (Polynomial.X : Polynomial K) ^ L ∣ G * N - T * D := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have key : ∀ k, k < L → T.coeff k = coeff k (winSer G N D) := fun k hk => by
      simp [hT, PowerSeries.coeff_trunc, hk]
    have e1 : (G * N).coeff d = coeff d ((G * N : Polynomial K) : K⟦X⟧) := by
      rw [Polynomial.coeff_coe]
    have e2 : (T * D).coeff d = coeff d ((T * D : Polynomial K) : K⟦X⟧) := by
      rw [Polynomial.coeff_coe]
    rw [Polynomial.coeff_sub, e1, e2, Polynomial.coe_mul, Polynomial.coe_mul,
      ← winSer_mul G N D hD, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx1 : x.1 < L := by
      have := Finset.mem_antidiagonal.mp hx
      omega
    simp only [Polynomial.coeff_coe]
    rw [key _ hx1, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  exact ⟨Q, by rw [← hQ]; ring⟩

lemma winSer_int {G N D : Polynomial K} (hG : IntPoly v G) (hN : IntPoly v N) (hD : IntPoly v D)
    (hD0 : v (D.coeff 0) = 0) : IntSer v (winSer G N D) := by
  unfold winSer
  refine ((IntSer.of_poly hG).mul (IntSer.of_poly hN)).mul (IntSer.inv (IntSer.of_poly hD) ?_)
  rwa [Polynomial.constantCoeff_coe]

/-- The window split with integral remainder. -/
theorem window_split {G N D : Polynomial K} (hG : IntPoly v G) (hN : IntPoly v N) (hD : IntPoly v D)
    (hD0 : v (D.coeff 0) = 0) (L : ℕ) :
    ∃ Q : Polynomial K, G * N =
      PowerSeries.trunc L (winSer G N D) * D + (Polynomial.X : Polynomial K) ^ L * Q
      ∧ IntPoly v Q := by
  have hD0' : D.coeff 0 ≠ 0 := fun h => by simp [h] at hD0
  obtain ⟨Q, hQ⟩ := exists_winQ G N D L hD0'
  refine ⟨Q, hQ, ?_⟩
  have hS := winSer_int hG hN hD hD0
  have hT : IntPoly v (PowerSeries.trunc L (winSer G N D)) := fun n => by
    rw [PowerSeries.coeff_trunc]
    split_ifs
    · exact hS n
    · simp
  have hdiff : IntPoly v (G * N - PowerSeries.trunc L (winSer G N D) * D) :=
    (hG.mul hN).sub (hT.mul hD)
  intro k
  have : Q.coeff k = (G * N - PowerSeries.trunc L (winSer G N D) * D).coeff (k + L) := by
    have h2 : G * N - PowerSeries.trunc L (winSer G N D) * D = Polynomial.X ^ L * Q := by
      rw [hQ]; ring
    rw [h2, Polynomial.coeff_X_pow_mul]
  rw [this]
  exact hdiff _

lemma X_add_C_ne_zero {i : K} (hi : i ≠ 0) : (X + C i : K⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := K)) h
  simp at this
  exact hi this

lemma pow_mul_invLinPow {i : K} (hi : i ≠ 0) {k d : ℕ} (hk : k ≤ d) :
    (X + C i : K⟦X⟧) ^ k * invLinPow i d = invLinPow i (d - k) := by
  have h1 := mul_invLinPow hi d
  have h2 := mul_invLinPow hi (d - k)
  refine mul_left_cancel₀ (pow_ne_zero (d - k + 1) (X_add_C_ne_zero hi)) ?_
  rw [h2, ← mul_assoc, ← pow_add, show d - k + 1 + k = d + 1 by omega, h1]

lemma coe_sum' {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) :
    ((∑ x ∈ s, f x : Polynomial K) : K⟦X⟧) = ∑ x ∈ s, (f x : K⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

/-- `T(i + w) (i + w)^{-(d+1)}` for `deg T ≤ d`: the finite sum of inverse linear powers. -/
lemma taylor_mul_invLinPow {i : K} (hi : i ≠ 0) (T : Polynomial K) (d : ℕ) (hT : T.natDegree ≤ d) :
    ((Polynomial.taylor i T : Polynomial K) : K⟦X⟧) * invLinPow i d
      = ∑ k ∈ Finset.range (d + 1), C (T.coeff k) * invLinPow i (d - k) := by
  conv_lhs => rw [Polynomial.as_sum_range' T (d + 1) (by omega)]
  rw [map_sum, coe_sum', Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
  rw [Polynomial.taylor_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, mul_assoc, pow_mul_invLinPow hi hk']

/-- **The window identity** (exact).  `G N = T D + X^{d+1} Q`, `D(i) ≠ 0`, `i ≠ 0`:
`G_i N_i D_i^{-1} (i + w)^{-(d+1)} = T_i (i + w)^{-(d+1)} + Q_i D_i^{-1}` in `K⟦w⟧`, with `f_i(w) = f(i + w)`. -/
theorem window_eq (G N D T Q : Polynomial K) (d : ℕ) (i : K)
    (hGN : G * N = T * D + (Polynomial.X : Polynomial K) ^ (d + 1) * Q) (hDi : D.eval i ≠ 0) (hi : i ≠ 0) :
    ((Polynomial.taylor i G : Polynomial K) : K⟦X⟧) * ((Polynomial.taylor i N : Polynomial K) : K⟦X⟧) *
        ((Polynomial.taylor i D : Polynomial K) : K⟦X⟧)⁻¹ * invLinPow i d
      = ((Polynomial.taylor i T : Polynomial K) : K⟦X⟧) * invLinPow i d
        + ((Polynomial.taylor i Q : Polynomial K) : K⟦X⟧) * ((Polynomial.taylor i D : Polynomial K) : K⟦X⟧)⁻¹ := by
  have h0 := congrArg (Polynomial.taylor i) hGN
  rw [Polynomial.taylor_mul, map_add, Polynomial.taylor_mul, Polynomial.taylor_mul,
    Polynomial.taylor_X_pow] at h0
  have h1 := congrArg (fun p : Polynomial K => (p : K⟦X⟧)) h0
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_C] at h1
  have hDD : ((Polynomial.taylor i D : Polynomial K) : K⟦X⟧) *
      ((Polynomial.taylor i D : Polynomial K) : K⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rwa [Polynomial.constantCoeff_coe, Polynomial.taylor_coeff_zero])
  have hP := mul_invLinPow hi d
  rw [h1]
  linear_combination (((Polynomial.taylor i T : Polynomial K) : K⟦X⟧) * invLinPow i d) * hDD +
    (((Polynomial.taylor i Q : Polynomial K) : K⟦X⟧) * ((Polynomial.taylor i D : Polynomial K) : K⟦X⟧)⁻¹) * hP

/-- **Valuation corollary of the window identity** ([F1] Prop 3.2/3.3, the alive part of a window point).
For integral `G, N, D` with `D(0)` a unit and a window point `i ≠ 0`, `v i > 0`: the `J`-th Taylor coefficient of
`G_i N_i D_i^{-1} (i+w)^{-(d+1)}` equals `Σ_{k ≤ d} [u^k](G N D^{-1}) · [w^J](i+w)^{-(d+1-k)}` up to an element
of `v ≥ 0`. -/
theorem window_alive_val {G N D : Polynomial K} (hG : IntPoly v G) (hN : IntPoly v N) (hD : IntPoly v D)
    (hD0 : v (D.coeff 0) = 0) (d J : ℕ) {i : K} (hi0 : i ≠ 0) (hi : 0 < v i) :
    0 ≤ v (coeff J (((Polynomial.taylor i G : Polynomial K) : K⟦X⟧) *
        ((Polynomial.taylor i N : Polynomial K) : K⟦X⟧) * ((Polynomial.taylor i D : Polynomial K) : K⟦X⟧)⁻¹ *
        invLinPow i d)
      - ∑ k ∈ Finset.range (d + 1), coeff k (winSer G N D) *
          ((-1) ^ J * (((d - k) + J).choose (d - k) : K) * (i⁻¹) ^ ((d - k) + 1 + J))) := by
  obtain ⟨Q, hQ, hQi⟩ := window_split hG hN hD hD0 (d + 1)
  have hDev : v (D.eval i) = 0 := v_eval_eq_zero hD hD0 hi
  have hDi : D.eval i ≠ 0 := fun h => by simp [h] at hDev
  have hid := window_eq G N D _ Q d i hQ hDi hi0
  have hdeg : (PowerSeries.trunc (d + 1) (winSer G N D)).natDegree ≤ d := by
    have := PowerSeries.natDegree_trunc_lt (winSer G N D) d
    omega
  rw [hid, map_add, add_sub_assoc, taylor_mul_invLinPow hi0 _ d hdeg]
  have hsum : coeff J (∑ k ∈ Finset.range (d + 1),
        C ((PowerSeries.trunc (d + 1) (winSer G N D)).coeff k) * invLinPow i (d - k))
      = ∑ k ∈ Finset.range (d + 1), coeff k (winSer G N D) *
          ((-1) ^ J * (((d - k) + J).choose (d - k) : K) * (i⁻¹) ^ ((d - k) + 1 + J)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < d + 1 := Finset.mem_range.mp hk
    rw [coeff_C_mul, coeff_invLinPow, PowerSeries.coeff_trunc, if_pos hk']
  rw [hsum, show ∀ a b : K, a + (b - a) = b from fun a b => by ring]
  have hiv : 0 ≤ v i := hi.le
  have hTD : IntSer v (((Polynomial.taylor i D : Polynomial K) : K⟦X⟧)⁻¹) := by
    refine IntSer.inv (IntSer.of_poly (hD.taylor hiv)) ?_
    rw [Polynomial.constantCoeff_coe, Polynomial.taylor_coeff_zero]; exact hDev
  exact ((IntSer.of_poly (hQi.taylor hiv)).mul hTD) J

/-- The jet form of a window functional: if `W = X^o W'` then `[w^J](G W)` reads only the Taylor coefficients of
`G` of order `≤ J − o` (none when `o > J`). -/
lemma coeff_mul_X_pow_mul (G W : K⟦X⟧) (o J : ℕ) :
    coeff J (G * (X ^ o * W)) =
      if o ≤ J then ∑ m ∈ Finset.range (J - o + 1), coeff m G * coeff (J - o - m) W else 0 := by
  rw [mul_left_comm, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · rfl

end Window

end CatalanCore.Uniform.Content.Generic.UR
