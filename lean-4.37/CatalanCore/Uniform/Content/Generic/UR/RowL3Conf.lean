module

public import CatalanCore.Uniform.Content.Generic.UR.LocalForm
public import CatalanCore.Uniform.Content.Generic.UR.ClassRank
public import CatalanCore.Uniform.Content.Generic.UR.RowL3Alg
public import CatalanCore.Uniform.Content.Generic.UR.RowL3Rank
public import CatalanCore.Uniform.Content.Generic.UR.RowL3Win

@[expose] public section

/-!
# Row L3 at the level of a configuration ([F1] Props 3.2, 3.3, audit A4/A5)

A class of a `Conf` with ONE pole point `a` (all other class points have `ord ≥ 0`).  The class Hankel
matrix `H` satisfies the capped rung relation with the first-order rungs `e + 2i`, `e = N_C − J`, capped at
`cap = min(L, Σ_{ξ = a + i, p ∣ i, 1 ≤ i ≤ win a} (J + 1 − o_ξ)₊)`, `L` the pole order, `o_ξ` the zero order
(`0` at a regular point), and zeros afterwards.

This file: the algebraic splitting of the regular factor (`Ureg = Num · Den⁻¹`), the split of the rational
part into the alive part (`p ∣ i`) and the unit part.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

section Split

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma IntPoly.one' : IntPoly v (1 : Polynomial K) := fun n => by
  rw [Polynomial.coeff_one]; split_ifs <;> simp

lemma IntPoly.X_add_C' {δ : K} (hδ : 0 ≤ v δ) :
    IntPoly v (Polynomial.X + Polynomial.C δ) := fun n => by
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | n <;> simp [hδ]

lemma IntPoly.pow' {f : Polynomial K} (hf : IntPoly v f) (n : ℕ) : IntPoly v (f ^ n) := by
  induction n with
  | zero => simpa using (IntPoly.one' (v := v))
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma IntPoly.prod' {ι : Type*} (s : Finset ι) (f : ι → Polynomial K)
    (h : ∀ i ∈ s, IntPoly v (f i)) : IntPoly v (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IntPoly.one' (v := v))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coe_prod' {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) :
    ((∏ x ∈ s, f x : Polynomial K) : PowerSeries K) = ∏ x ∈ s, (f x : PowerSeries K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]

lemma v_prod_eq_zero {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, v (f i) = 0) :
    v (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, v.map_mul, h a (Finset.mem_insert_self _ _),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi), add_zero]

/-- The numerator of the regular factor at `a`. -/
noncomputable def winNum (K : Type*) [Field K] (conf : Conf) (a : ℤ) : Polynomial K :=
  ∏ b ∈ conf.pts.erase a, (Polynomial.X + Polynomial.C ((a - b : ℤ) : K)) ^ (conf.ord b).toNat

/-- The denominator of the regular factor at `a`. -/
noncomputable def winDen (K : Type*) [Field K] (conf : Conf) (a : ℤ) : Polynomial K :=
  ∏ b ∈ conf.pts.erase a, (Polynomial.X + Polynomial.C ((a - b : ℤ) : K)) ^ (-(conf.ord b)).toNat

lemma facSer_eq_invLinPow (δ : K) : facSer δ = invLinPow δ 0 := by
  ext r
  rw [facSer, PowerSeries.coeff_mk, coeff_invLinPow, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have e : ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_natCast, ← inv_pow, show 0 + 1 + r = r + 1 by omega]

lemma facSer_mul_X_add_C {δ : K} (hδ : δ ≠ 0) :
    facSer δ * (PowerSeries.X + PowerSeries.C δ) = 1 := by
  have := mul_invLinPow hδ 0
  rw [facSer_eq_invLinPow]
  simpa [mul_comm] using this

lemma facPow_mul_pow {δ : K} (o : ℤ) (hδ : o < 0 → δ ≠ 0) :
    facPow δ o * (PowerSeries.X + PowerSeries.C δ) ^ (-o).toNat
      = (PowerSeries.X + PowerSeries.C δ) ^ o.toNat := by
  unfold facPow
  split_ifs with ho
  · have : (-o).toNat = 0 := by omega
    rw [this, pow_zero, mul_one]
  · have h1 : o.toNat = 0 := by omega
    rw [h1, pow_zero, ← mul_pow, facSer_mul_X_add_C (hδ (by omega)), one_pow]

lemma Ureg_mul_winDen (conf : Conf) (a : ℤ)
    (hδ : ∀ b ∈ conf.pts.erase a, conf.ord b < 0 → ((a - b : ℤ) : K) ≠ 0) :
    (conf.Ureg a : PowerSeries K) * ((winDen K conf a : Polynomial K) : PowerSeries K)
      = ((winNum K conf a : Polynomial K) : PowerSeries K) := by
  unfold Conf.Ureg winDen winNum
  rw [coe_prod', coe_prod', ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b hb => ?_
  simp only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  exact facPow_mul_pow _ (hδ b hb)

lemma winDen_coeff_zero (conf : Conf) (a : ℤ)
    (h0 : ∀ b ∈ conf.pts.erase a, conf.ord b < 0 → v ((a - b : ℤ) : K) = 0) :
    v ((winDen K conf a).coeff 0) = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, winDen, Polynomial.eval_prod]
  refine v_prod_eq_zero _ _ fun b hb => ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    zero_add]
  by_cases hb0 : conf.ord b < 0
  · rw [v.map_pow, h0 b hb hb0]; simp
  · have : (-(conf.ord b)).toNat = 0 := by omega
    rw [this]; simp

lemma winNum_int (conf : Conf) (a : ℤ) (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K)) :
    IntPoly v (winNum K conf a) :=
  IntPoly.prod' _ _ fun b _ => (IntPoly.X_add_C' (hint _)).pow' _

lemma winDen_int (conf : Conf) (a : ℤ) (hint : ∀ n : ℤ, 0 ≤ v ((n : ℤ) : K)) :
    IntPoly v (winDen K conf a) :=
  IntPoly.prod' _ _ fun b _ => (IntPoly.X_add_C' (hint _)).pow' _

/-- `Ureg = Num · Den⁻¹`. -/
lemma Ureg_eq (conf : Conf) (a : ℤ) (hD0 : (winDen K conf a).coeff 0 ≠ 0)
    (hδ : ∀ b ∈ conf.pts.erase a, conf.ord b < 0 → ((a - b : ℤ) : K) ≠ 0) :
    (conf.Ureg a : PowerSeries K) = ((winNum K conf a : Polynomial K) : PowerSeries K) *
      ((winDen K conf a : Polynomial K) : PowerSeries K)⁻¹ := by
  have h1 := Ureg_mul_winDen conf a hδ
  have h2 : ((winDen K conf a : Polynomial K) : PowerSeries K) *
      ((winDen K conf a : Polynomial K) : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rwa [Polynomial.constantCoeff_coe])
  rw [← h1]
  calc (conf.Ureg a : PowerSeries K) = conf.Ureg a * (((winDen K conf a : Polynomial K) : PowerSeries K) *
      ((winDen K conf a : Polynomial K) : PowerSeries K)⁻¹) := by rw [h2, mul_one]
    _ = _ := by ring

end Split

section Alive

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The hypotheses of the single-pole case: the bulk regime of the class, `v` restricted to `ℤ` is `v_p`,
and `a` is the only pole of its class. -/
structure L3Hyp (v : AddValuation K (WithTop ℤ)) (conf : Conf) (p : ℕ) (ρ a : ℤ) : Prop where
  bulk : Bulk v conf p ρ
  padic : PAdicVal v p
  mem : a ∈ conf.cls p ρ
  neg : conf.ord a < 0
  single : ∀ b ∈ conf.cls p ρ, b ≠ a → 0 ≤ conf.ord b

lemma L3Hyp.delta0 {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) :
    ∀ b ∈ conf.pts.erase a, conf.ord b < 0 → v ((a - b : ℤ) : K) = 0 := by
  intro b hb hneg
  have hbpts := Finset.mem_of_mem_erase hb
  have hne := Finset.ne_of_mem_erase hb
  by_cases hbc : b ∈ conf.cls p ρ
  · exact absurd (h.single b hbc hne) (by omega)
  · exact h.bulk.other a h.mem b hbpts hbc

lemma L3Hyp.delta_ne {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) :
    ∀ b ∈ conf.pts.erase a, conf.ord b < 0 → ((a - b : ℤ) : K) ≠ 0 := by
  intro b hb hneg heq
  have := h.delta0 b hb hneg
  rw [heq, v.map_zero] at this
  exact absurd this (by simp)

lemma L3Hyp.den0 {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) :
    v ((winDen K conf a).coeff 0) = 0 := winDen_coeff_zero conf a h.delta0

lemma L3Hyp.den0_ne {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) :
    (winDen K conf a).coeff 0 ≠ 0 := by
  intro h0
  have := h.den0
  rw [h0, v.map_zero] at this
  exact absurd this (by simp)

lemma L3Hyp.ureg_eq {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) :
    (conf.Ureg a : PowerSeries K) = ((winNum K conf a : Polynomial K) : PowerSeries K) *
      ((winDen K conf a : Polynomial K) : PowerSeries K)⁻¹ :=
  Ureg_eq conf a h.den0_ne h.delta_ne

/-- A window point `a + i`, `p ∣ i`, `i ≥ 1`: `i` has positive valuation and is nonzero. -/
lemma L3Hyp.win_pos {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) {i : ℕ} (hi : 1 ≤ i)
    (hpi : p ∣ i) : 0 < v (((i : ℤ)) : K) ∧ (((i : ℤ)) : K) ≠ 0 := by
  have hmod : (a + (i : ℤ)) % (p : ℤ) = a % (p : ℤ) := by
    obtain ⟨k, hk⟩ := Int.natCast_dvd_natCast.mpr hpi
    rw [hk]
    exact Int.add_mul_emod_self_left a p k
  have h1 := h.bulk.dvd (a + (i : ℤ)) a hmod
  rw [add_sub_cancel_left] at h1
  refine ⟨lt_of_lt_of_le (by simp) h1, fun h0 => ?_⟩
  have hn := h.padic.nat i (by omega)
  have : (((i : ℤ)) : K) = (i : K) := by simp
  rw [this] at h0
  rw [h0, v.map_zero] at hn
  exact absurd hn (by simp)

/-- The alive part of the rational part: the window terms with `p ∣ i`. -/
def hratWin (c : ℤ → K) (p : ℕ) (a : ℤ) (N : ℕ) (s : ℕ) : K :=
  ∑ i ∈ (Finset.Icc 1 N).filter (fun i => p ∣ i), c (a + (i : ℤ)) * ((i : ℤ) : K) ^ (-(s : ℤ))

/-- The unit part of the rational part: the window terms with `p ∤ i`. -/
def hratUnit (c : ℤ → K) (p : ℕ) (a : ℤ) (N : ℕ) (s : ℕ) : K :=
  ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ p ∣ i), c (a + (i : ℤ)) * ((i : ℤ) : K) ^ (-(s : ℤ))

lemma hrat_split (c : ℤ → K) (p : ℕ) (a : ℤ) (N s : ℕ) :
    hrat c a N s = hratWin c p a N s + hratUnit c p a N s := by
  unfold hrat hratWin hratUnit
  rw [Finset.sum_filter_add_sum_filter_not]

/-- The alive weight `−(−(1+t))^{\underline J} · (window sum over p ∣ i)`. -/
def wtAlive (J : ℕ) (c : ℤ → K) (p : ℕ) (a : ℤ) (N : ℕ) (t : ℕ) : K :=
  -((fallInt (-(1 + (t : ℤ))) J : ℤ) : K) * hratWin c p a N (J + 1 + t)

/-- The rest weight: the constant and the unit part of the window sum. -/
def wtRest (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (a : ℤ) (N : ℕ) (t : ℕ) : K :=
  ((fallInt (-(1 + (t : ℤ))) J : ℤ) : K) * (Ω a (J + 1 + t) - hratUnit c p a N (J + 1 + t))

lemma jetWeight_split (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (a : ℤ) (N t : ℕ) :
    jetWeight J Ω c a N t = wtAlive J c p a N t + wtRest J Ω c p a N t := by
  unfold jetWeight wtAlive wtRest
  rw [hrat_split c p a N (J + 1 + t)]
  ring

lemma readJetU_add (m : ℕ) (w1 w2 : ℕ → K) (U Γ : PowerSeries K) :
    readJetU m (fun t => w1 t + w2 t) U Γ = readJetU m w1 U Γ + readJetU m w2 U Γ := by
  simp only [readJetU_apply, add_mul, Finset.sum_add_distrib]

lemma readJetU_eq_coeff_mul (m : ℕ) (wt : ℕ → K) (U Γ : PowerSeries K) :
    readJetU m wt U Γ = ∑ t ∈ Finset.range m, wt t * PowerSeries.coeff (m - 1 - t) (Γ * U) := by
  rw [readJetU_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [PowerSeries.coeff_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

lemma fallInt_neg_L3 (t J : ℕ) :
    fallInt (-(1 + (t : ℤ))) J = (-1) ^ J * ((J.factorial * (t + J).choose J : ℕ) : ℤ) := by
  induction J with
  | zero => simp [fallInt]
  | succ J ih =>
    have h1 : fallInt (-(1 + (t : ℤ))) (J + 1)
        = fallInt (-(1 + (t : ℤ))) J * (-(1 + (t : ℤ)) - J) := Finset.prod_range_succ _ _
    rw [h1, ih]
    have h2 : (t + J + 1) * (t + J).choose J = (t + J + 1).choose (J + 1) * (J + 1) :=
      Nat.add_one_mul_choose_eq (t + J) J
    have hnat : (J + 1).factorial * (t + (J + 1)).choose (J + 1)
        = (t + J + 1) * (J.factorial * (t + J).choose J) := by
      rw [show t + (J + 1) = t + J + 1 by omega, Nat.factorial_succ]
      calc (J + 1) * J.factorial * (t + J + 1).choose (J + 1)
          = J.factorial * ((t + J + 1).choose (J + 1) * (J + 1)) := by ring
        _ = J.factorial * ((t + J + 1) * (t + J).choose J) := by rw [h2]
        _ = _ := by ring
    have hz := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast at hz ⊢
    linear_combination (-1) ^ J * hz

lemma fall_mul_inv_pow (t J : ℕ) (i : K) :
    ((fallInt (-(1 + (t : ℤ))) J : ℤ) : K) * i ^ (-((J + 1 + t : ℕ) : ℤ))
      = (J.factorial : K) * ((-1) ^ J * (((t + J).choose t : ℕ) : K) * (i⁻¹) ^ (t + 1 + J)) := by
  rw [fallInt_neg_L3, zpow_neg, zpow_natCast, ← inv_pow, show J + 1 + t = t + 1 + J by omega,
    Nat.choose_symm_add]
  push_cast
  ring

lemma winSer_eq (conf : Conf) (a : ℤ) {p : ℕ} {ρ : ℤ} (h : L3Hyp v conf p ρ a) (G : Polynomial K) :
    (G : PowerSeries K) * conf.Ureg a = winSer G (winNum K conf a) (winDen K conf a) := by
  rw [h.ureg_eq, winSer]
  ring

/-- The window points `i ∈ [1, N]`, `p ∣ i`. -/
def winPts (p N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun i => p ∣ i)

/-- The weight of the `t`-th Laurent coefficient at a window point `x`: `[w^J] (x + w)^{-(t+1)}`. -/
def wInv (J : ℕ) (x : K) (t : ℕ) : K := (-1) ^ J * (((t + J).choose t : ℕ) : K) * (x⁻¹) ^ (t + 1 + J)

/-- The window sum of a polynomial `G` at the point `x`. -/
noncomputable def winSum (G N D : Polynomial K) (J d : ℕ) (x : K) : K :=
  ∑ k ∈ Finset.range (d + 1), PowerSeries.coeff k (winSer G N D) * wInv J x (d - k)

lemma sum_reflect_aux (s w : ℕ → K) (d : ℕ) :
    ∑ t ∈ Finset.range (d + 1), w t * s (d - t) = ∑ k ∈ Finset.range (d + 1), s k * w (d - k) := by
  rw [← Finset.sum_range_reflect (fun k => s k * w (d - k)) (d + 1)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.mp ht
  have e1 : d + 1 - 1 - t = d - t := by omega
  have e2 : d - (d - t) = t := by omega
  simp only [e1, e2]
  ring

/-- **The alive part as window functionals** ([F1] Prop 3.3).  For an integral polynomial `G` (the germ of a
test polynomial at the pole `a`), the alive part of the local form is
`− Σ_{i ∈ W} c(a+i) · J! · [w^J] (G_i N_i D_i⁻¹ (i+w)^{−L})` plus an integral element, `G_i(w) = G(i + w)`. -/
theorem alive_split {conf : Conf} {J : ℕ} {c : ℤ → K} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a)
    (hc : ∀ k, 0 ≤ v (c k)) (G : Polynomial K) (hG : IntPoly v G) (d : ℕ)
    (hd : conf.poleOrd a = d + 1) :
    ∃ E : K, 0 ≤ v E ∧
      readJetU (conf.poleOrd a) (wtAlive J c p a (conf.win a)) (conf.Ureg a) (G : PowerSeries K)
        = -(∑ i ∈ winPts p (conf.win a), c (a + (i : ℤ)) * (J.factorial : K) *
            PowerSeries.coeff J (((Polynomial.taylor ((i : ℤ) : K) G : Polynomial K) : PowerSeries K) *
              ((Polynomial.taylor ((i : ℤ) : K) (winNum K conf a) : Polynomial K) : PowerSeries K) *
              ((Polynomial.taylor ((i : ℤ) : K) (winDen K conf a) : Polynomial K) : PowerSeries K)⁻¹ *
              invLinPow ((i : ℤ) : K) d)) + E := by
  have hNi : IntPoly v (winNum K conf a) := winNum_int conf a h.bulk.int
  have hDi : IntPoly v (winDen K conf a) := winDen_int conf a h.bulk.int
  have hwin : ∀ i ∈ winPts p (conf.win a),
      0 ≤ v (PowerSeries.coeff J (((Polynomial.taylor ((i : ℤ) : K) G : Polynomial K) : PowerSeries K) *
              ((Polynomial.taylor ((i : ℤ) : K) (winNum K conf a) : Polynomial K) : PowerSeries K) *
              ((Polynomial.taylor ((i : ℤ) : K) (winDen K conf a) : Polynomial K) : PowerSeries K)⁻¹ *
              invLinPow ((i : ℤ) : K) d)
        - winSum G (winNum K conf a) (winDen K conf a) J d ((i : ℤ) : K)) := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hi1 := (Finset.mem_Icc.mp hi'.1).1
    obtain ⟨hpos, hne⟩ := h.win_pos hi1 hi'.2
    exact window_alive_val hG hNi hDi h.den0 d J hne hpos
  refine ⟨∑ i ∈ winPts p (conf.win a), c (a + (i : ℤ)) * (J.factorial : K) *
    (PowerSeries.coeff J (((Polynomial.taylor ((i : ℤ) : K) G : Polynomial K) : PowerSeries K) *
              ((Polynomial.taylor ((i : ℤ) : K) (winNum K conf a) : Polynomial K) : PowerSeries K) *
              ((Polynomial.taylor ((i : ℤ) : K) (winDen K conf a) : Polynomial K) : PowerSeries K)⁻¹ *
              invLinPow ((i : ℤ) : K) d)
        - winSum G (winNum K conf a) (winDen K conf a) J d ((i : ℤ) : K)), ?_, ?_⟩
  · refine v.map_le_sum fun i hi => ?_
    rw [v.map_mul, v.map_mul]
    exact add_nonneg (add_nonneg (hc _) (v_natCast_nonneg_L3 v _)) (hwin i hi)
  · have key : readJetU (conf.poleOrd a) (wtAlive J c p a (conf.win a)) (conf.Ureg a)
        (G : PowerSeries K)
        = -(∑ i ∈ winPts p (conf.win a), c (a + (i : ℤ)) * (J.factorial : K) *
            winSum G (winNum K conf a) (winDen K conf a) J d ((i : ℤ) : K)) := by
      rw [hd, readJetU_eq_coeff_mul]
      have e1 : ∀ t ∈ Finset.range (d + 1),
          wtAlive J c p a (conf.win a) t *
            PowerSeries.coeff (d + 1 - 1 - t) ((G : PowerSeries K) * conf.Ureg a)
          = ∑ i ∈ winPts p (conf.win a), -(c (a + (i : ℤ)) * (J.factorial : K)) *
              (wInv J ((i : ℤ) : K) t *
                PowerSeries.coeff (d - t) (winSer G (winNum K conf a) (winDen K conf a))) := by
        intro t _
        have e : d + 1 - 1 - t = d - t := by omega
        rw [e, winSer_eq conf a h G]
        unfold wtAlive hratWin
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := fall_mul_inv_pow t J (((i : ℤ)) : K)
        unfold wInv
        linear_combination (-(c (a + (i : ℤ))) *
          PowerSeries.coeff (d - t) (winSer G (winNum K conf a) (winDen K conf a))) * this
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, sum_reflect_aux (fun k => PowerSeries.coeff k
        (winSer G (winNum K conf a) (winDen K conf a))) (fun t => wInv J ((i : ℤ) : K) t) d]
      unfold winSum
      ring
    rw [key]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

end Alive

section Mat

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma classFormG_single {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ a : ℤ}
    (h : L3Hyp v conf p ρ a) (Γ : Germs K) :
    classFormG conf J Ω c p ρ Γ = conf.readJet J Ω c a (Γ a) := by
  unfold classFormG
  rw [formG_apply, Finset.sum_eq_single a]
  · intro b hb hne
    have h0 : conf.poleOrd b = 0 := by
      unfold Conf.poleOrd
      have := h.single b hb hne
      omega
    unfold Conf.readJet
    rw [h0, readJetU_apply]
    simp
  · intro ha
    exact absurd h.mem ha

lemma sum_poleOrd_single {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) :
    ∑ b ∈ conf.cls p ρ, conf.poleOrd b = conf.poleOrd a := by
  refine Finset.sum_eq_single_of_mem a h.mem fun b hb hne => ?_
  unfold Conf.poleOrd
  have := h.single b hb hne
  omega

lemma hankel_apply {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ a : ℤ}
    (h : L3Hyp v conf p ρ a) (hh : ℕ) (r s : Fin hh) :
    gramG (classFormG conf J Ω c p ρ) (monoFam K hh) r s =
      readJetU (conf.poleOrd a) (wtAlive J c p a (conf.win a)) (conf.Ureg a)
        ((Polynomial.taylor ((a : ℤ) : K) ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ))) :
          Polynomial K) : PowerSeries K)
      + readJetU (conf.poleOrd a) (wtRest J Ω c p a (conf.win a)) (conf.Ureg a)
        ((Polynomial.taylor ((a : ℤ) : K) ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ))) :
          Polynomial K) : PowerSeries K) := by
  simp only [gramG, Matrix.of_apply, monoFam]
  rw [classFormG_single h, ← readJetU_add]
  show readJetU (conf.poleOrd a) (jetWeight J Ω c a (conf.win a)) (conf.Ureg a) _ = _
  rw [funext fun t => jetWeight_split J Ω c p a (conf.win a) t]
  rfl

lemma ureg_int {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) :
    IntSer v (conf.Ureg a : PowerSeries K) := by
  rw [h.ureg_eq]
  refine (IntSer.of_poly (winNum_int conf a h.bulk.int)).mul
    (IntSer.inv (IntSer.of_poly (winDen_int conf a h.bulk.int)) ?_)
  rw [Polynomial.constantCoeff_coe]
  exact h.den0

lemma v_unit_nat {p : ℕ} (h : PAdicVal v p) {i : ℕ} (hi : 1 ≤ i) (hn : ¬ p ∣ i) :
    v (((i : ℤ)) : K) = 0 := by
  rw [Int.cast_natCast, h.nat i (by omega), multiplicity_eq_zero_of_not_dvd hn]
  rfl

lemma hratUnit_int {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) {c : ℤ → K}
    (hc : ∀ k, 0 ≤ v (c k)) (N s : ℕ) : 0 ≤ v (hratUnit c p a N s) := by
  unfold hratUnit
  refine v.map_le_sum fun i hi => ?_
  have hi' := Finset.mem_filter.mp hi
  have hi1 := (Finset.mem_Icc.mp hi'.1).1
  rw [v.map_mul, v_zpow_of (s := 0) (by simpa using v_unit_nat h.padic hi1 hi'.2)]
  refine add_nonneg (hc _) ?_
  simp

lemma rest_int {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ a : ℤ}
    (h : L3Hyp v conf p ρ a) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k))
    (G : Polynomial K) (hG : IntPoly v G) :
    0 ≤ v (readJetU (conf.poleOrd a) (wtRest J Ω c p a (conf.win a)) (conf.Ureg a)
      (G : PowerSeries K)) := by
  rw [readJetU_apply]
  refine v.map_le_sum fun t _ => ?_
  rw [v.map_mul]
  refine add_nonneg ?_ ?_
  · unfold wtRest
    rw [v.map_mul]
    refine add_nonneg (h.bulk.int _) ?_
    exact le_trans (le_min (hΩ _ _) (hratUnit_int h hc _ _)) (v.map_sub _ _)
  · refine v.map_le_sum fun x _ => ?_
    rw [v.map_mul]
    exact add_nonneg (ureg_int h _) (by rw [Polynomial.coeff_coe]; exact hG _)

lemma readJetU_jets (m : ℕ) (wt : ℕ → K) (U : PowerSeries K) :
    ∃ α : ℕ → K, ∀ Γ : PowerSeries K,
      readJetU m wt U Γ = ∑ j ∈ Finset.range m, α j * PowerSeries.coeff j Γ := by
  refine ⟨fun j => ∑ t ∈ Finset.range m,
    if j ≤ m - 1 - t then wt t * PowerSeries.coeff (m - 1 - t - j) U else 0, fun Γ => ?_⟩
  rw [readJetU_apply]
  have e : ∀ t ∈ Finset.range m, wt t * ∑ x ∈ Finset.antidiagonal (m - 1 - t),
      PowerSeries.coeff x.2 U * PowerSeries.coeff x.1 Γ
      = ∑ j ∈ Finset.range m, (if j ≤ m - 1 - t then wt t * PowerSeries.coeff (m - 1 - t - j) U
          else 0) * PowerSeries.coeff j Γ := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hf : (Finset.range m).filter (fun j => j ≤ m - 1 - t) = Finset.range (m - 1 - t + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

/-- The alive part reads only the jet at the pole of order `< L`: the rank of its Hankel matrix is `≤ L`. -/
theorem alive_pole_minor_zero {conf : Conf} {J : ℕ} {c : ℤ → K} {p : ℕ} {a : ℤ} (d : ℕ)
    (hd : conf.poleOrd a = d + 1) (hh : ℕ) (j : ℕ) (hj : d + 1 < j) (f g : Fin j → Fin hh) :
    ((Matrix.of fun r s : Fin hh => readJetU (conf.poleOrd a) (wtAlive J c p a (conf.win a))
        (conf.Ureg a) ((Polynomial.taylor ((a : ℤ) : K)
          ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ))) : Polynomial K) : PowerSeries K)).submatrix
      f g).det = 0 := by
  obtain ⟨α, hα⟩ := readJetU_jets (conf.poleOrd a) (wtAlive J c p a (conf.win a)) (conf.Ureg a)
  refine hankel_jets_minor_zero (σ := Unit) (fun _ => ((a : ℤ) : K)) (fun _ => d) (fun _ m => α m)
    _ ?_ j (by simpa using hj) f g
  intro r s
  simp only [Matrix.of_apply, Fintype.sum_unique]
  rw [hα, hd]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_coe]

/-- The zero order of the window point `a + i` (`0` at a regular point). -/
def zOrd (conf : Conf) (a : ℤ) (i : ℕ) : ℕ :=
  if a + (i : ℤ) ∈ conf.pts then (conf.ord (a + (i : ℤ))).toNat else 0

/-- The numerator with the factor of the window point `a + i` removed. -/
noncomputable def winNum0 (K : Type*) [Field K] (conf : Conf) (a : ℤ) (i : ℕ) : Polynomial K :=
  if a + (i : ℤ) ∈ conf.pts then
    ∏ b ∈ (conf.pts.erase a).erase (a + (i : ℤ)),
      (Polynomial.X + Polynomial.C ((a - b : ℤ) : K)) ^ (conf.ord b).toNat
  else winNum K conf a

lemma winNum_factor (conf : Conf) (a : ℤ) {i : ℕ} (hi : 1 ≤ i) :
    winNum K conf a = (Polynomial.X - Polynomial.C (((i : ℤ)) : K)) ^ (zOrd conf a i) *
      winNum0 K conf a i := by
  by_cases hm : a + (i : ℤ) ∈ conf.pts
  · have hmem : a + (i : ℤ) ∈ conf.pts.erase a := Finset.mem_erase.mpr ⟨by omega, hm⟩
    rw [zOrd, if_pos hm, winNum0, if_pos hm, winNum, ← Finset.mul_prod_erase _ _ hmem]
    congr 2
    rw [show ((a - (a + (i : ℤ)) : ℤ) : K) = -(((i : ℤ)) : K) by push_cast; ring, Polynomial.C_neg,
      sub_eq_add_neg]
  · rw [zOrd, if_neg hm, winNum0, if_neg hm, pow_zero, one_mul]

lemma taylor_winNum {conf : Conf} {a : ℤ} {i : ℕ} (hi : 1 ≤ i) :
    ((Polynomial.taylor (((i : ℤ)) : K) (winNum K conf a) : Polynomial K) : PowerSeries K)
      = PowerSeries.X ^ (zOrd conf a i) *
        ((Polynomial.taylor (((i : ℤ)) : K) (winNum0 K conf a i) : Polynomial K) : PowerSeries K) := by
  rw [winNum_factor conf a hi, Polynomial.taylor_mul, Polynomial.taylor_pow,
    Polynomial.taylor_X_sub_C, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]

/-- The power series `N0_i D_i⁻¹ (i + w)^{-(d+1)}` of the window point `i`. -/
noncomputable def winW (conf : Conf) (a : ℤ) (d i : ℕ) : PowerSeries K :=
  ((Polynomial.taylor (((i : ℤ)) : K) (winNum0 K conf a i) : Polynomial K) : PowerSeries K) *
    ((Polynomial.taylor (((i : ℤ)) : K) (winDen K conf a) : Polynomial K) : PowerSeries K)⁻¹ *
    invLinPow (((i : ℤ)) : K) d

/-- The jet coefficient of the window functional at the point `a + i`. -/
noncomputable def winBeta (conf : Conf) (J : ℕ) (c : ℤ → K) (a : ℤ) (d i m : ℕ) : K :=
  -(c (a + (i : ℤ)) * (J.factorial : K)) * PowerSeries.coeff (J - zOrd conf a i - m) (winW conf a d i)

/-- The window functional: jets of order `≤ J − o_ξ` at the window points `ξ = a + i`, `p ∣ i`. -/
noncomputable def winJets (conf : Conf) (J : ℕ) (c : ℤ → K) (p : ℕ) (a : ℤ) (d : ℕ)
    (g : Polynomial K) : K :=
  ∑ i ∈ (winPts p (conf.win a)).filter (fun i => zOrd conf a i ≤ J),
    ∑ m ∈ Finset.range (J - zOrd conf a i + 1), winBeta conf J c a d i m *
      (Polynomial.taylor ((((i : ℤ)) : K) + ((a : ℤ) : K)) g).coeff m

/-- The window cap `Σ_{ξ} (J + 1 − o_ξ)₊`. -/
def capWin (conf : Conf) (J p : ℕ) (a : ℤ) : ℕ :=
  ∑ i ∈ winPts p (conf.win a), (J + 1 - zOrd conf a i)

/-- **The alive part is the window functional, up to an integral element** ([F1] Prop 3.3). -/
theorem alive_window {conf : Conf} {J : ℕ} {c : ℤ → K} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a)
    (hc : ∀ k, 0 ≤ v (c k)) (g : Polynomial K)
    (hG : IntPoly v (Polynomial.taylor ((a : ℤ) : K) g)) (d : ℕ) (hd : conf.poleOrd a = d + 1) :
    ∃ E : K, 0 ≤ v E ∧
      readJetU (conf.poleOrd a) (wtAlive J c p a (conf.win a)) (conf.Ureg a)
        ((Polynomial.taylor ((a : ℤ) : K) g : Polynomial K) : PowerSeries K)
        = winJets conf J c p a d g + E := by
  obtain ⟨E, hE, hEq⟩ := alive_split (J := J) h hc _ hG d hd
  refine ⟨E, hE, ?_⟩
  rw [hEq]
  congr 1
  rw [← Finset.sum_neg_distrib, winJets, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_filter.mp hi
  have hi1 := (Finset.mem_Icc.mp hi'.1).1
  have e1 : ((Polynomial.taylor (((i : ℤ)) : K) (Polynomial.taylor ((a : ℤ) : K) g) : Polynomial K) :
        PowerSeries K) *
      ((Polynomial.taylor (((i : ℤ)) : K) (winNum K conf a) : Polynomial K) : PowerSeries K) *
      ((Polynomial.taylor (((i : ℤ)) : K) (winDen K conf a) : Polynomial K) : PowerSeries K)⁻¹ *
      invLinPow (((i : ℤ)) : K) d
      = ((Polynomial.taylor (((i : ℤ)) : K) (Polynomial.taylor ((a : ℤ) : K) g) : Polynomial K) :
        PowerSeries K) * (PowerSeries.X ^ zOrd conf a i * winW conf a d i) := by
    rw [taylor_winNum hi1, winW]
    ring
  rw [e1, coeff_mul_X_pow_mul]
  split_ifs with hz
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_coe, Polynomial.taylor_taylor, winBeta]
    ring
  · simp

lemma capWin_sum (conf : Conf) (J p : ℕ) (a : ℤ) :
    ∑ i ∈ (winPts p (conf.win a)).filter (fun i => zOrd conf a i ≤ J), (J - zOrd conf a i + 1)
      = capWin conf J p a := by
  rw [Finset.sum_filter, capWin]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h1 <;> omega

/-- **Rank of the window functional**: minors of size `> Σ (J + 1 − o_ξ)₊` of its Hankel matrix vanish. -/
theorem winJets_minor_zero (conf : Conf) (J : ℕ) (c : ℤ → K) (p : ℕ) (a : ℤ) (d : ℕ) (hh : ℕ)
    (j : ℕ) (hj : capWin conf J p a < j) (f g : Fin j → Fin hh) :
    ((Matrix.of fun r s : Fin hh => winJets conf J c p a d
        ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)))).submatrix f g).det = 0 := by
  classical
  set Wj := (winPts p (conf.win a)).filter (fun i => zOrd conf a i ≤ J) with hWj
  refine hankel_jets_minor_zero (σ := ↥Wj) (fun x => ((((x : ℕ) : ℤ)) : K) + ((a : ℤ) : K))
    (fun x => J - zOrd conf a x) (fun x m => winBeta conf J c a d x m) _ ?_ j ?_ f g
  · intro r s
    simp only [Matrix.of_apply, winJets]
    rw [← hWj]
    exact (Finset.sum_coe_sort Wj (fun i => ∑ m ∈ Finset.range (J - zOrd conf a i + 1),
      winBeta conf J c a d i m *
        (Polynomial.taylor ((((i : ℤ)) : K) + ((a : ℤ) : K))
          ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)))).coeff m)).symm
  · rw [Finset.sum_coe_sort Wj (fun i => J - zOrd conf a i + 1), hWj, capWin_sum]
    exact hj

end Mat

section Final

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- The alive part of the class form on a test polynomial `g`. -/
noncomputable def aliveE (conf : Conf) (J : ℕ) (c : ℤ → K) (p : ℕ) (a : ℤ) (g : Polynomial K) : K :=
  readJetU (conf.poleOrd a) (wtAlive J c p a (conf.win a)) (conf.Ureg a)
    ((Polynomial.taylor ((a : ℤ) : K) g : Polynomial K) : PowerSeries K)

/-- The rest of the class form on a test polynomial `g`. -/
noncomputable def restE (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (p : ℕ) (a : ℤ)
    (g : Polynomial K) : K :=
  readJetU (conf.poleOrd a) (wtRest J Ω c p a (conf.win a)) (conf.Ureg a)
    ((Polynomial.taylor ((a : ℤ) : K) g : Polynomial K) : PowerSeries K)

/-- The cap of the single-pole class: `min(L, Σ_ξ (J + 1 − o_ξ)₊)`. -/
def capConf (conf : Conf) (J p : ℕ) (a : ℤ) : ℕ := min (conf.poleOrd a) (capWin conf J p a)

lemma intPoly_X_pow (m : ℕ) : IntPoly v ((Polynomial.X : Polynomial K) ^ m) := fun n => by
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

lemma intPoly_taylor_X_pow {conf : Conf} {p : ℕ} {ρ a : ℤ} (h : L3Hyp v conf p ρ a) (m : ℕ) :
    IntPoly v (Polynomial.taylor ((a : ℤ) : K) ((Polynomial.X : Polynomial K) ^ m)) :=
  (intPoly_X_pow m).taylor (h.bulk.int a)

lemma hankel_entry {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ a : ℤ}
    (h : L3Hyp v conf p ρ a) (hh : ℕ) (r s : Fin hh) :
    gramG (classFormG conf J Ω c p ρ) (monoFam K hh) r s =
      aliveE conf J c p a ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)))
      + restE conf J Ω c p a ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ))) :=
  hankel_apply h hh r s

lemma card_zero {hh j : ℕ} (hj : hh < j) (H : Matrix (Fin hh) (Fin hh) K) (f g : Fin j → Fin hh) :
    (H.submatrix f g).det = 0 := by
  have hf : ¬ Function.Injective f := fun hinj => by
    have := Fintype.card_le_of_injective f hinj
    simp at this
    omega
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨i, i', hii, hne⟩ := hf
  exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [hii])

/-- **Row L3 at the level of a configuration** ([F1] Props 3.2, 3.3, audit A4).  A class `ρ mod p` with the
single pole `a` of order `L`, in the bulk regime.  The class Hankel matrix on the monomials has the capped
rung relation: the first `cap` rungs `e + 2i` (`e = N_C − J`), then `0`, where
`cap = min(L, Σ_{ξ = a + i, p ∣ i, 1 ≤ i ≤ win a} (J + 1 − o_ξ)₊)`, `o_ξ` the zero order at `ξ`.  `N` is any
index count at least `min(h, L)` (minors beyond `min(h, L)` vanish). -/
theorem ur_L3_conf {conf : Conf} {J : ℕ} {Ω : ℤ → ℕ → K} {c : ℤ → K} {p : ℕ} {ρ a : ℤ}
    (h : L3Hyp v conf p ρ a) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (c k)) (hh N : ℕ)
    (hN : min hh (conf.poleOrd a) ≤ N) :
    MinorRel v (fun i : Fin N => cappedRung (fun i : ℕ => (conf.netC p ρ - J) + 2 * (i : ℤ))
        (min (capConf conf J p a) hh) i)
      (gramG (classFormG conf J Ω c p ρ) (monoFam K hh)) := by
  set H := gramG (classFormG conf J Ω c p ρ) (monoFam K hh) with hHdef
  obtain ⟨d, hd⟩ : ∃ d, conf.poleOrd a = d + 1 := ⟨conf.poleOrd a - 1, by
    have := h.neg
    unfold Conf.poleOrd
    omega⟩
  have hbase : MinorRel v (fun i : Fin hh => (conf.netC p ρ - J) + 2 * ((i : ℕ) : ℤ)) H :=
    classHankel_minorRel h.bulk hΩ hc (β := a) (Conf.mem_cls.mp h.mem).2 hh
  have hz : ∀ j, N < j → ∀ f g : Fin j → Fin hh, (H.submatrix f g).det = 0 := by
    intro j hj f g
    by_cases hjh : hh < j
    · exact card_zero hjh H f g
    · refine classHankel_det_eq_zero conf J Ω c p ρ ?_ f g
      rw [sum_poleOrd_single h]
      omega
  have hmono : Monotone (fun i : ℕ => (conf.netC p ρ - J) + 2 * (i : ℤ)) := fun i j hij => by
    simp only
    have : (i : ℤ) ≤ j := by exact_mod_cast hij
    omega
  have hc' : min (capConf conf J p a) hh ≤ hh := min_le_right _ _
  by_cases hcase : conf.poleOrd a ≤ capWin conf J p a
  · have hcap : capConf conf J p a = conf.poleOrd a := min_eq_left hcase
    set B : Matrix (Fin hh) (Fin hh) K :=
      Matrix.of fun r s => aliveE conf J c p a ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)))
      with hB
    refine capped_minorRel (fun i : ℕ => (conf.netC p ρ - J) + 2 * (i : ℤ)) hmono hc' H B (H - B)
      (by abel) ?_ ?_ hz hbase
    · intro r s
      rw [Matrix.sub_apply, hHdef, hankel_entry h, hB, Matrix.of_apply, add_sub_cancel_left]
      exact rest_int h hΩ hc _ (intPoly_taylor_X_pow h _)
    · intro j hj f g
      by_cases hjh : hh < j
      · exact card_zero hjh B f g
      · rw [hcap] at hj
        have hj' : d + 1 < j := by omega
        exact alive_pole_minor_zero (J := J) (c := c) (p := p) d hd hh j hj' f g
  · have hcap : capConf conf J p a = capWin conf J p a := min_eq_right (by omega)
    set B : Matrix (Fin hh) (Fin hh) K :=
      Matrix.of fun r s => winJets conf J c p a d ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)))
      with hB
    refine capped_minorRel (fun i : ℕ => (conf.netC p ρ - J) + 2 * (i : ℤ)) hmono hc' H B (H - B)
      (by abel) ?_ ?_ hz hbase
    · intro r s
      obtain ⟨E, hE, hEq⟩ := alive_window (J := J) h hc ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)))
        (intPoly_taylor_X_pow h _) d hd
      have e1 : (H - B) r s = E + restE conf J Ω c p a
          ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ))) := by
        rw [Matrix.sub_apply, hHdef, hankel_entry h, hB, Matrix.of_apply]
        have : aliveE conf J c p a ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ)))
            = winJets conf J c p a d ((Polynomial.X : Polynomial K) ^ ((r : ℕ) + (s : ℕ))) + E := hEq
        rw [this]
        ring
      rw [e1]
      exact le_trans (le_min hE (rest_int h hΩ hc _ (intPoly_taylor_X_pow h _))) (v.map_add _ _)
    · intro j hj f g
      by_cases hjh : hh < j
      · exact card_zero hjh B f g
      · rw [hcap] at hj
        exact winJets_minor_zero conf J c p a d hh j (by omega) f g

end Final

end CatalanCore.Uniform.Content.Generic.UR
