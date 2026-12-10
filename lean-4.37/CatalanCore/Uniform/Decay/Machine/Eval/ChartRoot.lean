module

public import CatalanCore.Uniform.Decay.Machine.Eval.BSeries
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartSeries

@[expose] public section

/-!# DF05 pw-assemble: ball enclosure of the Taylor coefficients of the chart branch

`rootCoeffs` computes balls for `c_0, .., c_{K-1}` of a root `w = Σ c_j X^j` of `F(w) = Σ_k q_k w^k`, by the
formal Newton recursion (`newton_step`): `c_j = -d⁻¹ [X^j] F(c_{<j})`. Soundness is for any power series root.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open PowerSeries Finset

namespace BSeries

theorem coeff_mul_eq (φ ψ : ℂ⟦X⟧) (n : ℕ) :
    coeff n (φ * ψ) = seqMul (fun i => coeff i φ) (fun i => coeff i ψ) n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem coeff_pow_eq (φ : ℂ⟦X⟧) (m : ℕ) (n : ℕ) :
    coeff n (φ ^ m) = seqPow (fun i => coeff i φ) m n := by
  induction m generalizing n with
  | zero => simp [seqPow, coeff_one]
  | succ m ih =>
    rw [pow_succ, coeff_mul_eq]
    simp only [seqPow]
    congr 1
    funext i; exact ih i

/-- `Σ_{k ≤ D} Q_k * Y^k` on balls. -/
def evalBS (S : ℕ) (qb : ℕ → BSeries) (D : ℕ) (Y : BSeries) : BSeries :=
  (List.range (D + 1)).foldl (fun acc k => add acc (mul S (qb k) (pow S Y k)))
    ⟨List.replicate Y.len FBall.zero⟩

theorem evalBS_len (S : ℕ) (qb : ℕ → BSeries) (D : ℕ) (Y : BSeries) (hq : ∀ k, Y.len ≤ (qb k).len) :
    (evalBS S qb D Y).len = Y.len := by
  have : ∀ (l : List ℕ) (acc : BSeries), acc.len = Y.len →
      (l.foldl (fun acc k => add acc (mul S (qb k) (pow S Y k))) acc).len = Y.len := by
    intro l
    induction l with
    | nil => intro acc h; simpa using h
    | cons k l ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rw [len_add, len_mul, len_pow, h]
      have := hq k
      omega
  exact this _ _ (by simp [len])

theorem Contains.congr {S : ℕ} {A : BSeries} {a b : ℕ → ℂ} (h : A.Contains S a) (e : ∀ j, a j = b j) :
    A.Contains S b := fun j hj => by rw [← e j]; exact h j hj

theorem list_sum_range_gen {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem evalBS_sound {S : ℕ} (hS : 0 < S) (q : ℕ → ℂ⟦X⟧) (qb : ℕ → BSeries) (D : ℕ) {Y : BSeries}
    {y : ℂ⟦X⟧} (hq : ∀ k, (qb k).Contains S (fun j => coeff j (q k)))
    (hY : Y.Contains S (fun j => coeff j y)) (hl : ∀ k, Y.len ≤ (qb k).len) :
    (evalBS S qb D Y).Contains S (fun j => coeff j (evalSeries q D y)) := by
  have key : ∀ (l : List ℕ) (acc : BSeries) (a : ℕ → ℂ), acc.Contains S a → acc.len = Y.len →
      (l.foldl (fun acc k => add acc (mul S (qb k) (pow S Y k))) acc).Contains S
        (fun j => a j + coeff j ((l.map fun k => q k * y ^ k).sum)) := by
    intro l
    induction l with
    | nil => intro acc a ha _; simpa using ha
    | cons k l ih =>
      intro acc a ha hlen
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hm := mul_sound hS (hq k) (pow_sound hS hY k)
      have hadd := add_sound hS ha hm
      have hlen' : (add acc (mul S (qb k) (pow S Y k))).len = Y.len := by
        rw [len_add, len_mul, len_pow, hlen]
        have := hl k
        omega
      have := ih _ _ hadd hlen'
      refine this.congr fun j => ?_
      simp only [map_add]
      rw [coeff_mul_eq]
      simp only [coeff_pow_eq]
      ring
  have hz : (⟨List.replicate Y.len FBall.zero⟩ : BSeries).Contains S (fun _ => (0 : ℂ)) := by
    intro j hj
    have hj' : j < Y.len := by simpa [len] using hj
    simpa [get, List.getD_eq_getElem?_getD, List.getElem?_replicate, hj'] using FBall.zero_sound S
  have := key (List.range (D + 1)) _ _ hz (by simp [len])
  refine this.congr fun j => ?_
  rw [zero_add, evalSeries, list_sum_range_gen, map_sum]

/-- `l` padded with zero balls to length `K`. -/
def padTo (K : ℕ) (l : List FBall) : BSeries := ⟨l ++ List.replicate (K - l.length) FBall.zero⟩

theorem padTo_len {K : ℕ} {l : List FBall} (h : l.length ≤ K) : (padTo K l).len = K := by
  simp [padTo, len]; omega

/-- Balls for `c_0, .., c_{n-1}` (`W0 ∋ c_0`, `idB ∋ d⁻¹`). -/
def rootStep (S : ℕ) (qb : ℕ → BSeries) (D K : ℕ) (W0 idB : FBall) : ℕ → List FBall
  | 0 => []
  | n + 1 =>
    let prev := rootStep S qb D K W0 idB n
    prev ++ [if n = 0 then W0 else
      FBall.neg (FBall.mul S idB ((evalBS S qb D (padTo K prev)).get n))]

theorem length_rootStep (S : ℕ) (qb : ℕ → BSeries) (D K : ℕ) (W0 idB : FBall) (n : ℕ) :
    (rootStep S qb D K W0 idB n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rootStep, ih]

theorem rootStep_sound {S : ℕ} (hS : 0 < S) (q : ℕ → ℂ⟦X⟧) (qb : ℕ → BSeries) (D K : ℕ) {w : ℂ⟦X⟧}
    (hw : evalSeries q D w = 0) (hq : ∀ k, (qb k).Contains S (fun j => coeff j (q k)))
    (hK : ∀ k, K ≤ (qb k).len) {W0 idB : FBall} (hW0 : W0.Contains S (coeff 0 w))
    (hid : idB.Contains S (derivConst q D (coeff 0 w))⁻¹) (hd0 : derivConst q D (coeff 0 w) ≠ 0) :
    ∀ n, n ≤ K → ∀ j, j < n → ((rootStep S qb D K W0 idB n).getD j FBall.zero).Contains S (coeff j w) := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ n ih =>
    intro hn j hj
    have ih' := ih (by omega)
    have hlen := length_rootStep S qb D K W0 idB n
    by_cases hjn : j < n
    · simp only [rootStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [hlen]; exact hjn)]
      simpa [List.getD_eq_getElem?_getD] using ih' j hjn
    · have hj' : j = n := by omega
      subst hj'
      simp only [rootStep, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hlen])]
      simp only [hlen, Nat.sub_self]
      by_cases h0 : j = 0
      · subst h0; simpa using hW0
      · simp only [h0, if_false, List.getElem?_cons_zero, Option.getD_some]
        -- the padded truncation encloses `truncSeries j w`
        set Y := padTo K (rootStep S qb D K W0 idB j) with hY
        have hYlen : Y.len = K := padTo_len (by rw [hlen]; omega)
        have hYc : Y.Contains S (fun i => coeff i (truncSeries j w)) := by
          intro i hi
          rw [hYlen] at hi
          by_cases hij : i < j
          · have : Y.get i = (rootStep S qb D K W0 idB j).getD i FBall.zero := by
              simp only [hY, padTo, get, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left (by rw [hlen]; exact hij)]
            have e : coeff i (truncSeries j w) = coeff i w := by rw [truncSeries, coeff_mk, if_pos hij]
            show FBall.Contains S (Y.get i) (coeff i (truncSeries j w))
            rw [this, e]
            exact ih' i hij
          · have : Y.get i = FBall.zero := by
              simp only [hY, padTo, get, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by rw [hlen]; omega)]
              simp only [List.getElem?_replicate]
              split_ifs <;> simp
            have e : coeff i (truncSeries j w) = 0 := by rw [truncSeries, coeff_mk, if_neg hij]
            show FBall.Contains S (Y.get i) (coeff i (truncSeries j w))
            rw [this, e]
            exact FBall.zero_sound S
        have hE := evalBS_sound hS q qb D hq hYc (fun k => by rw [hYlen]; exact hK k)
        have hjK : j < (evalBS S qb D Y).len := by
          rw [evalBS_len S qb D Y (fun k => by rw [hYlen]; exact hK k), hYlen]; omega
        have hEj := hE j hjK
        have hm := FBall.neg_sound (FBall.mul_sound hS hid hEj)
        have hnewton := newton_step q D hw (by omega : 1 ≤ j)
        have hval : coeff j w = -((derivConst q D (coeff 0 w))⁻¹ * coeff j (evalSeries q D (truncSeries j w))) := by
          field_simp
          linear_combination hnewton
        rw [hval]; exact hm

end BSeries

end CatalanCore.Uniform.Decay.Machine.Eval
