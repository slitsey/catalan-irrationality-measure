module

public import CatalanCore.Uniform.Decay.Machine.Eval.Tube
public import CatalanCore.Uniform.Decay.Machine.Eval.BallContr

@[expose] public section

/-!# DF05 restated: Taylor models in the real leg parameter (PERIOD-SPEC §3.6, §9.8)

`TModel` has `FBall` coefficients (any complex value in the ball) and a natural remainder bound on
`|s| ≤ h/S`. One soundness lemma per operation (statements here; proofs are the next layer). The general
route is the correctness route of every row; the fast paths (`Assemble`) carry equality theorems.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval

/-- A Taylor model on the real interval `[-h/S, h/S]` around the centre: coefficients `a_0 .. a_{K-1}` are
balls, the remainder is a natural bound in units `1/S` (D060). -/
structure TModel where
  coeffs : List FBall
  h : ℕ
  rem : ℕ

/-- Semantics (D061): continuity, and a choice of coefficients in the balls with the remainder bound. -/
def TModel.Contains (S : ℕ) (T : TModel) (f : ℝ → ℂ) : Prop :=
  ContinuousOn f (Set.Icc (-(T.h : ℝ) / S) (T.h / S)) ∧
  ∃ a : ℕ → ℂ, (∀ j (hj : j < T.coeffs.length), (T.coeffs.get ⟨j, hj⟩).Contains S (a j)) ∧
    ∀ s : ℝ, |s| ≤ T.h / S →
      ‖f s - ∑ j ∈ Finset.range T.coeffs.length, a j * (s : ℂ) ^ j‖ ≤ T.rem / S

namespace TModel

/-- The sup of the polynomial part plus the remainder, in units `1/S`. -/
def sup (S : ℕ) (T : TModel) : ℕ :=
  (((List.range T.coeffs.length).map fun j =>
    let a := T.coeffs.getD j FBall.zero
    ceilDiv ((a.l1 + a.rad) * T.h ^ j) (S ^ j)).sum) + T.rem

def const (h : ℕ) (c : FBall) : TModel := ⟨[c], h, 0⟩

/-- The model of `s` itself. -/
def var (S : ℕ) (h : ℕ) : TModel := ⟨[FBall.zero, FBall.one S], h, 0⟩

def add (A B : TModel) : TModel :=
  ⟨(List.range (max A.coeffs.length B.coeffs.length)).map fun j =>
      FBall.add (A.coeffs.getD j FBall.zero) (B.coeffs.getD j FBall.zero),
    min A.h B.h, A.rem + B.rem⟩

def neg (A : TModel) : TModel := ⟨A.coeffs.map FBall.neg, A.h, A.rem⟩

def sub (A B : TModel) : TModel := add A (neg B)

def scale (S : ℕ) (c : FBall) (A : TModel) : TModel :=
  ⟨A.coeffs.map (FBall.mul S c), A.h, ceilDiv (A.rem * (c.l1 + c.rad)) S⟩

/-- Truncated product at the length of the longer factor; the discarded terms and the cross terms with the
remainders go into the remainder. -/

def mul (S : ℕ) (A B : TModel) : TModel :=
  let h := min A.h B.h
  let K := max A.coeffs.length B.coeffs.length
  let A' := { A with h := h }
  let B' := { B with h := h }
  let kept := (List.range K).map fun k =>
    fballSum ((List.range (k + 1)).map fun i =>
      FBall.mul S (A.coeffs.getD i FBall.zero) (B.coeffs.getD (k - i) FBall.zero))
  let tailTerms := (List.range A.coeffs.length).flatMap fun i =>
    (List.range B.coeffs.length).filterMap fun j =>
      if K ≤ i + j then
        let a := A.coeffs.getD i FBall.zero
        let b := B.coeffs.getD j FBall.zero
        some (ceilDiv ((a.l1 + a.rad) * (b.l1 + b.rad) * h ^ (i + j)) (S ^ (i + j + 1)))
      else none
  ⟨kept, h, tailTerms.sum + ceilDiv (A'.sup S * B.rem) S + ceilDiv (A.rem * B'.sup S) S⟩

/-- Powers. -/
def pow (S : ℕ) (A : TModel) : ℕ → TModel
  | 0 => const A.h (FBall.one S)
  | k + 1 => mul S (pow S A k) A

/-- Inverse: needs `ne0` of the constant term and `|A - a_0| < |a_0|` (geometric series with the tail in
the remainder). -/
def inv? (S : ℕ) (A : TModel) : Option TModel :=
  match A.coeffs.head? with
  | none => none
  | some a0 =>
    match FBall.inv? S a0 with
    | none => none
    | some i0 =>
      let u := scale S i0 (sub A (const A.h a0))
      let q := u.sup S
      if q < S then
        let K := A.coeffs.length
        let series := (List.range K).foldl
          (fun (acc : TModel × TModel) _ =>
            (add acc.1 acc.2, mul S acc.2 (neg u))) (const A.h FBall.zero, const A.h (FBall.one S))
        let S0 := series.1
        let tail := ceilDiv (q ^ K * S) ((S - q) * S ^ (K - 1) )
        some (scale S i0 { S0 with rem := S0.rem + tail })
      else none

/-- `∫_0^s A + c0`; the remainder is `rem · h`. -/
def integrate (S : ℕ) (A : TModel) (c0 : FBall) : TModel :=
  ⟨c0 :: (List.range A.coeffs.length).map fun j => FBall.scaleDiv (j + 1) (A.coeffs.getD j FBall.zero),
    A.h, ceilDiv (A.rem * A.h) S⟩

/-- Value on a sub-ball of `[-h, h]`: Horner plus the remainder radius. -/
def evalBall (S : ℕ) (A : TModel) (s : FBall) : FBall :=
  let v := hornerBall S A.coeffs s
  ⟨v.re, v.im, v.rad + A.rem⟩

end TModel

/-- `P` on models: `Σ_k coeff k (z) · y^k`, `z` and `y` models in the leg parameter. -/
def evalPolyTM {n : ℕ} (S : ℕ) (xs : Fin n → FBall) (z : TModel)
    (p : CandidatePolynomial (CandidateKept n)) : TModel :=
  p.foldl (fun acc t =>
    let c := (List.finRange n).foldl
      (fun a j => FBall.mul S a (FBall.pow S (xs j) (t.powers (some j))))
      (FBall.ofFrac S t.coeff.num t.coeff.den)
    TModel.add acc (TModel.scale S c (TModel.pow S z (t.powers none)))) (TModel.const z.h FBall.zero)

def tmMulI (A : TModel) : TModel := ⟨A.coeffs.map fballMulI, A.h, A.rem⟩

def CurvePoly.evalTM {n : ℕ} (S : ℕ) (P : CurvePoly n) (xs : Fin n → FBall) (z y : TModel) : TModel :=
  (List.finRange (P.deg + 1)).foldl
    (fun acc k =>
      let c := TModel.add (evalPolyTM S xs z (P.coeff k).realCoefficients)
        (tmMulI (evalPolyTM S xs z (P.coeff k).imagCoefficients))
      TModel.add acc (TModel.mul S c (TModel.pow S y k.val))) (TModel.const z.h FBall.zero)

def CurveFun.evalTM? {n : ℕ} (S : ℕ) (R : CurveFun n) (xs : Fin n → FBall) (z y : TModel) :
    Option TModel :=
  (R.den.evalTM S xs z y).inv?  S |>.map (TModel.mul S (R.num.evalTM S xs z y))

/-! ## Soundness of the Taylor model algebra -/

section TMAlg
variable {S : ℕ}

theorem TModel.getD_eq_get (T : TModel) {j : ℕ} (hj : j < T.coeffs.length) :
    T.coeffs.getD j FBall.zero = T.coeffs.get ⟨j, hj⟩ := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem TModel.getD_eq_zero (T : TModel) {j : ℕ} (hj : T.coeffs.length ≤ j) :
    T.coeffs.getD j FBall.zero = FBall.zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]

/-- The padded normal form of `Contains`: coefficients indexed by all of `ℕ`, zero beyond the length. -/
def TModel.Pad (S : ℕ) (T : TModel) (f : ℝ → ℂ) : Prop :=
  ContinuousOn f (Set.Icc (-(T.h : ℝ) / S) (T.h / S)) ∧
  ∃ a : ℕ → ℂ, (∀ j, (T.coeffs.getD j FBall.zero).Contains S (a j)) ∧
    (∀ j, T.coeffs.length ≤ j → a j = 0) ∧
    ∀ s : ℝ, |s| ≤ T.h / S →
      ‖f s - ∑ j ∈ Finset.range T.coeffs.length, a j * (s : ℂ) ^ j‖ ≤ T.rem / S

theorem TModel.contains_iff_pad {T : TModel} {f : ℝ → ℂ} : T.Contains S f ↔ T.Pad S f := by
  constructor
  · rintro ⟨hc, a, ha, hb⟩
    refine ⟨hc, fun j => if j < T.coeffs.length then a j else 0, fun j => ?_, fun j hj => ?_, fun s hs => ?_⟩
    · beta_reduce
      by_cases hj : j < T.coeffs.length
      · rw [if_pos hj, T.getD_eq_get hj]; exact ha j hj
      · rw [if_neg hj, T.getD_eq_zero (not_lt.1 hj)]; exact FBall.zero_sound S
    · beta_reduce
      rw [if_neg (not_lt.2 hj)]
    · have : ∑ j ∈ Finset.range T.coeffs.length, (if j < T.coeffs.length then a j else 0) * (s : ℂ) ^ j =
          ∑ j ∈ Finset.range T.coeffs.length, a j * (s : ℂ) ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]
      rw [this]; exact hb s hs
  · rintro ⟨hc, a, ha, hz, hb⟩
    exact ⟨hc, a, fun j hj => by rw [← T.getD_eq_get hj]; exact ha j, hb⟩

theorem sum_range_pad (f : ℕ → ℂ) {len m : ℕ} (hlm : len ≤ m) (hz : ∀ j, len ≤ j → f j = 0) :
    ∑ j ∈ Finset.range m, f j = ∑ j ∈ Finset.range len, f j :=
  (Finset.sum_subset (Finset.range_mono hlm) (fun j _ hjn => hz j (not_lt.1 (by simpa using hjn)))).symm

theorem TModel.const_sound (hS : 0 < S) {h : ℕ} {c : FBall} {γ : ℂ} (hc : c.Contains S γ) :
    (TModel.const h c).Contains S (fun _ => γ) := by
  refine ⟨continuousOn_const, fun j => if j = 0 then γ else 0, ?_, ?_⟩
  · intro j hj
    have : j = 0 := by simpa [TModel.const] using hj
    subst this
    simpa [TModel.const] using hc
  · intro s _
    simp [TModel.const]

theorem TModel.var_sound (hS : 0 < S) (h : ℕ) :
    (TModel.var S h).Contains S (fun s => (s : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.continuousOn, fun j => if j = 1 then 1 else 0, ?_, ?_⟩
  · intro j hj
    have hj2 : j < 2 := by simpa [TModel.var] using hj
    interval_cases j
    · simpa [TModel.var] using FBall.zero_sound S
    · simpa [TModel.var] using FBall.one_sound hS
  · intro s _
    simp [TModel.var, Finset.sum_range_succ]

theorem TModel.neg_sound (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f) :
    (A.neg).Contains S (fun s => -f s) := by
  obtain ⟨hc, a, ha, hb⟩ := hf
  refine ⟨hc.neg, fun j => -a j, fun j hj => ?_, fun s hs => ?_⟩
  · have hj' : j < A.coeffs.length := by simpa [TModel.neg] using hj
    have := FBall.neg_sound (ha j hj')
    simpa [TModel.neg] using this
  · have := hb s hs
    have e : -f s - ∑ j ∈ Finset.range (A.neg).coeffs.length, -a j * (s : ℂ) ^ j =
        -(f s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j) := by
      simp [TModel.neg, Finset.sum_neg_distrib]; ring
    rw [e, norm_neg]; simpa [TModel.neg] using this

theorem TModel.scale_sound (hS : 0 < S) {c : FBall} {γ : ℂ} (hc : c.Contains S γ) {A : TModel}
    {f : ℝ → ℂ} (hf : A.Contains S f) : (TModel.scale S c A).Contains S (fun s => γ * f s) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨hcn, a, ha, hb⟩ := hf
  refine ⟨continuousOn_const.mul hcn, fun j => γ * a j, fun j hj => ?_, fun s hs => ?_⟩
  · have hj' : j < A.coeffs.length := by simpa [TModel.scale] using hj
    have := FBall.mul_sound hS hc (ha j hj')
    simpa [TModel.scale] using this
  · have h1 := hb s hs
    have e : γ * f s - ∑ j ∈ Finset.range (TModel.scale S c A).coeffs.length, γ * a j * (s : ℂ) ^ j =
        γ * (f s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j) := by
      simp [TModel.scale, mul_sub, Finset.mul_sum, mul_assoc]
    rw [e, norm_mul]
    have hγ : ‖γ‖ ≤ ((c.l1 + c.rad : ℕ) : ℝ) / S := norm_le_l1_add hS hc
    have hceil := ceilDiv_ge (A.rem * (c.l1 + c.rad)) hS
    have : ‖γ‖ * ‖f s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j‖ ≤
        (((c.l1 + c.rad : ℕ) : ℝ) / S) * ((A.rem : ℝ) / S) :=
      mul_le_mul hγ h1 (norm_nonneg _) (by positivity)
    refine this.trans ?_
    have e2 : (((c.l1 + c.rad : ℕ) : ℝ) / S) * ((A.rem : ℝ) / S) =
        ((A.rem : ℝ) * ((c.l1 + c.rad : ℕ) : ℝ) / S) / S := by field_simp
    rw [e2]
    simp only [TModel.scale]
    push_cast at hceil ⊢
    gcongr

theorem TModel.add_getD (A B : TModel) (j : ℕ) :
    (A.add B).coeffs.getD j FBall.zero =
      FBall.add (A.coeffs.getD j FBall.zero) (B.coeffs.getD j FBall.zero) := by
  by_cases hj : j < max A.coeffs.length B.coeffs.length
  · simp [TModel.add, List.getD_eq_getElem?_getD, hj]
  · have h1 : A.coeffs.length ≤ j := by omega
    have h2 : B.coeffs.length ≤ j := by omega
    have h3 : (A.add B).coeffs.length ≤ j := by simp [TModel.add]; omega
    rw [(A.add B).getD_eq_zero h3, A.getD_eq_zero h1, B.getD_eq_zero h2]
    rfl

theorem abs_le_of_min {S a b : ℕ} (hS : 0 < S) {s : ℝ} (hs : |s| ≤ ((min a b : ℕ) : ℝ) / S) :
    |s| ≤ (a : ℝ) / S ∧ |s| ≤ (b : ℝ) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : ((min a b : ℕ) : ℝ) / S ≤ (a : ℝ) / S := by
    have : ((min a b : ℕ) : ℝ) ≤ a := by exact_mod_cast min_le_left _ _
    gcongr
  have h2 : ((min a b : ℕ) : ℝ) / S ≤ (b : ℝ) / S := by
    have : ((min a b : ℕ) : ℝ) ≤ b := by exact_mod_cast min_le_right _ _
    gcongr
  exact ⟨hs.trans h1, hs.trans h2⟩

theorem Icc_mono_min {S a b : ℕ} (hS : 0 < S) :
    Set.Icc (-((min a b : ℕ) : ℝ) / S) (((min a b : ℕ) : ℝ) / S) ⊆ Set.Icc (-(a : ℝ) / S) (a / S) ∧
    Set.Icc (-((min a b : ℕ) : ℝ) / S) (((min a b : ℕ) : ℝ) / S) ⊆ Set.Icc (-(b : ℝ) / S) (b / S) := by
  have key : ∀ s : ℝ, s ∈ Set.Icc (-((min a b : ℕ) : ℝ) / S) (((min a b : ℕ) : ℝ) / S) →
      |s| ≤ ((min a b : ℕ) : ℝ) / S := by
    intro s hs
    have hS' : (0 : ℝ) < S := by exact_mod_cast hS
    rw [abs_le]
    obtain ⟨h1, h2⟩ := hs
    refine ⟨?_, h2⟩
    have : -((min a b : ℕ) : ℝ) / S = -(((min a b : ℕ) : ℝ) / S) := by ring
    linarith
  have mem : ∀ (c : ℕ) (s : ℝ), |s| ≤ (c : ℝ) / S → s ∈ Set.Icc (-(c : ℝ) / S) (c / S) := by
    intro c s hs
    rw [abs_le] at hs
    constructor
    · have : -(c : ℝ) / S = -((c : ℝ) / S) := by ring
      linarith [hs.1]
    · exact hs.2
  exact ⟨fun s hs => mem a s (abs_le_of_min hS (key s hs)).1, fun s hs => mem b s (abs_le_of_min hS (key s hs)).2⟩

theorem TModel.add_sound' (hS : 0 < S) {A B : TModel} {f g : ℝ → ℂ}
    (hf : A.Contains S f) (hg : B.Contains S g) : (A.add B).Contains S (fun s => f s + g s) := by
  rw [TModel.contains_iff_pad] at hf hg ⊢
  obtain ⟨hcf, a, ha, haz, hb⟩ := hf
  obtain ⟨hcg, b, hb', hbz, hc⟩ := hg
  have hlen : (A.add B).coeffs.length = max A.coeffs.length B.coeffs.length := by
    simp [TModel.add]
  have hh : (A.add B).h = min A.h B.h := rfl
  have hr : (A.add B).rem = A.rem + B.rem := rfl
  obtain ⟨hm1, hm2⟩ := Icc_mono_min (a := A.h) (b := B.h) hS
  refine ⟨?_, fun j => a j + b j, fun j => ?_, fun j hj => ?_, fun s hs => ?_⟩
  · rw [hh]
    exact (hcf.mono hm1).add (hcg.mono hm2)
  · rw [TModel.add_getD]; exact FBall.add_sound (ha j) (hb' j)
  · rw [hlen] at hj
    show a j + b j = 0
    rw [haz j ((le_max_left _ _).trans hj), hbz j ((le_max_right _ _).trans hj), add_zero]
  · rw [hh] at hs
    obtain ⟨hsA, hsB⟩ := abs_le_of_min hS hs
    have e1 : ∑ j ∈ Finset.range (A.add B).coeffs.length, (a j + b j) * (s : ℂ) ^ j =
        ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j +
          ∑ j ∈ Finset.range B.coeffs.length, b j * (s : ℂ) ^ j := by
      rw [hlen]
      have hA := sum_range_pad (fun j => a j * (s : ℂ) ^ j) (le_max_left A.coeffs.length B.coeffs.length)
        (fun j hj => by simp [haz j hj])
      have hB := sum_range_pad (fun j => b j * (s : ℂ) ^ j) (le_max_right A.coeffs.length B.coeffs.length)
        (fun j hj => by simp [hbz j hj])
      simp only [add_mul, Finset.sum_add_distrib]
      rw [hA, hB]
    have e2 : f s + g s - ∑ j ∈ Finset.range (A.add B).coeffs.length, (a j + b j) * (s : ℂ) ^ j =
        (f s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j) +
          (g s - ∑ j ∈ Finset.range B.coeffs.length, b j * (s : ℂ) ^ j) := by
      rw [e1]; ring
    show ‖f s + g s - _‖ ≤ _
    rw [e2, hr]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add (hb s hsA) (hc s hsB)
    push_cast
    rw [add_div]
    exact this

end TMAlg


section TMAlg2
variable {S : ℕ}

theorem sum_list_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem diag_flip (F : ℕ → ℕ → ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range (k + 1), F i (k - i) =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range (K - i), F i j := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∀ i ∈ Finset.range K, ∑ j ∈ Finset.range (K + 1 - i), F i j =
        ∑ j ∈ Finset.range (K - i), F i j + F i (K - i) := by
      intro i hi
      have : K + 1 - i = (K - i) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this, Finset.sum_range_succ]
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => F i (K - i)),
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (K + 1 - i), F i j),
      Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp [add_assoc]

/-- The modulus bound of a model-contained function, with the sup taken at any admissible `H`. -/
theorem TModel.norm_le_sup_aux (hS : 0 < S) (A : TModel) (a : ℕ → ℂ)
    (ha : ∀ j, (A.coeffs.getD j FBall.zero).Contains S (a j)) (g : ℝ → ℂ) (s : ℝ) (H : ℕ)
    (hsH : |s| ≤ (H : ℝ) / S)
    (herr : ‖g s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j‖ ≤ (A.rem : ℝ) / S) :
    ‖g s‖ ≤ ((({ A with h := H } : TModel).sup S : ℕ) : ℝ) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 : ‖g s‖ ≤ ‖∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j‖ + (A.rem : ℝ) / S := by
    have : g s = (g s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j) +
        ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j := by ring
    calc ‖g s‖ = ‖(g s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j) +
        ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have h2 : ‖∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j‖ ≤
      ∑ j ∈ Finset.range A.coeffs.length,
        ((ceilDiv (((A.coeffs.getD j FBall.zero).l1 + (A.coeffs.getD j FBall.zero).rad) * H ^ j) (S ^ j) : ℕ) : ℝ) / S := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hn := norm_le_l1_add hS (ha j)
    have hp : |s| ^ j ≤ ((H : ℝ) / S) ^ j := pow_le_pow_left₀ (abs_nonneg _) hsH j
    have hSj : 0 < S ^ j := pow_pos hS j
    have hc := ceilDiv_ge (((A.coeffs.getD j FBall.zero).l1 + (A.coeffs.getD j FBall.zero).rad) * H ^ j) hSj
    push_cast at hc
    calc ‖a j‖ * |s| ^ j ≤ ((((A.coeffs.getD j FBall.zero).l1 + (A.coeffs.getD j FBall.zero).rad : ℕ) : ℝ) / S) *
          (((H : ℝ) / S) ^ j) := mul_le_mul hn hp (by positivity) (by positivity)
      _ = ((((A.coeffs.getD j FBall.zero).l1 + (A.coeffs.getD j FBall.zero).rad : ℕ) : ℝ) * (H : ℝ) ^ j /
            (S : ℝ) ^ j) / S := by
        rw [div_pow]
        first | (field_simp; done) | (field_simp; ring)
      _ ≤ _ := by push_cast; gcongr
  have h3 : ((({ A with h := H } : TModel).sup S : ℕ) : ℝ) / S =
      (∑ j ∈ Finset.range A.coeffs.length,
        ((ceilDiv (((A.coeffs.getD j FBall.zero).l1 + (A.coeffs.getD j FBall.zero).rad) * H ^ j) (S ^ j) : ℕ) : ℝ) / S) +
        (A.rem : ℝ) / S := by
    simp only [TModel.sup, sum_list_range]
    push_cast
    rw [add_div, Finset.sum_div]
  rw [h3]
  linarith

theorem TModel.tail_sum_eq (la lb K : ℕ) (t : ℕ → ℕ → ℕ) :
    (((List.range la).flatMap fun i => (List.range lb).filterMap fun j =>
        if K ≤ i + j then some (t i j) else none).sum) =
      ∑ i ∈ Finset.range la, ∑ j ∈ Finset.range lb, if K ≤ i + j then t i j else 0 := by
  have hf : ∀ (L : List ℕ) (i : ℕ), (L.filterMap fun j => if K ≤ i + j then some (t i j) else none).sum =
      (L.map fun j => if K ≤ i + j then t i j else 0).sum := by
    intro L i
    induction L with
    | nil => simp
    | cons j L ih =>
      by_cases h : K ≤ i + j <;> simp [List.filterMap_cons, h, ih]
  have hg : ∀ (L : List ℕ), ((L.flatMap fun i => (List.range lb).filterMap fun j =>
      if K ≤ i + j then some (t i j) else none).sum) =
      (L.map fun i => ((List.range lb).map fun j => if K ≤ i + j then t i j else 0).sum).sum := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih => simp [List.flatMap_cons, List.sum_append, ih, hf]
  rw [hg, sum_list_range]
  simp only [sum_list_range]


theorem TModel.mul_getD (S : ℕ) (A B : TModel) (j : ℕ) :
    (TModel.mul S A B).coeffs.getD j FBall.zero =
      if j < max A.coeffs.length B.coeffs.length then
        fballSum ((List.range (j + 1)).map fun i =>
          FBall.mul S (A.coeffs.getD i FBall.zero) (B.coeffs.getD (j - i) FBall.zero))
      else FBall.zero := by
  by_cases hj : j < max A.coeffs.length B.coeffs.length
  · rw [if_pos hj]; simp [TModel.mul, List.getD_eq_getElem?_getD, hj]
  · rw [if_neg hj]
    apply TModel.getD_eq_zero
    simp [TModel.mul]; omega

theorem TModel.mul_sound' (hS : 0 < S) {A B : TModel} {f g : ℝ → ℂ}
    (hf : A.Contains S f) (hg : B.Contains S g) :
    (TModel.mul S A B).Contains S (fun s => f s * g s) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [TModel.contains_iff_pad] at hf hg ⊢
  obtain ⟨hcf, a, ha, haz, hb⟩ := hf
  obtain ⟨hcg, b, hb', hbz, hc⟩ := hg
  set la := A.coeffs.length with hla
  set lb := B.coeffs.length with hlb
  set K := max la lb with hK
  have hlen : (TModel.mul S A B).coeffs.length = K := by simp [TModel.mul]; rfl
  have hh : (TModel.mul S A B).h = min A.h B.h := rfl
  obtain ⟨hm1, hm2⟩ := Icc_mono_min (a := A.h) (b := B.h) hS
  let c : ℕ → ℂ := fun j => if j < K then ∑ i ∈ Finset.range (j + 1), a i * b (j - i) else 0
  refine ⟨?_, c, fun j => ?_, fun j hj => ?_, fun s hs => ?_⟩
  · rw [hh]; exact (hcf.mono hm1).mul (hcg.mono hm2)
  · rw [TModel.mul_getD]
    by_cases hj : j < K
    · rw [if_pos hj]
      have hcj : c j = ∑ i ∈ Finset.range (j + 1), a i * b (j - i) := if_pos hj
      rw [hcj, ← sum_list_range]
      exact fballSum_sound _ _ _ (fun i => FBall.mul_sound hS (ha i) (hb' (j - i)))
    · rw [if_neg hj]
      have hcj : c j = 0 := if_neg hj
      rw [hcj]; exact FBall.zero_sound S
  · rw [hlen] at hj
    exact if_neg (not_lt.2 hj)
  · rw [hh] at hs
    obtain ⟨hsA, hsB⟩ := abs_le_of_min hS hs
    rw [hlen]
    set F := ∑ i ∈ Finset.range la, a i * (s : ℂ) ^ i with hF
    set G := ∑ j ∈ Finset.range lb, b j * (s : ℂ) ^ j with hG
    set Kp := ∑ k ∈ Finset.range K, c k * (s : ℂ) ^ k with hKp
    -- the identity for the tail
    have hKq : Kp = ∑ i ∈ Finset.range la, ∑ j ∈ Finset.range lb,
        if i + j < K then a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) else 0 := by
      have e1 : Kp = ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range (k + 1),
          a i * (s : ℂ) ^ i * (b (k - i) * (s : ℂ) ^ (k - i)) := by
        rw [hKp]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkK : k < K := Finset.mem_range.1 hk
        have hck : c k = ∑ i ∈ Finset.range (k + 1), a i * b (k - i) := if_pos hkK
        rw [hck, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have : (s : ℂ) ^ k = (s : ℂ) ^ i * (s : ℂ) ^ (k - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hik]
        rw [this]; ring
      rw [e1, diag_flip (fun i j => a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j)) K]
      -- extend the double sum over `la × lb` to `K × K`
      have e2 : ∀ i, ∑ j ∈ Finset.range (K - i), a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) =
          ∑ j ∈ Finset.range K, if i + j < K then a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) else 0 := by
        intro i
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
        · intros; rfl
      simp only [e2]
      have e3 : ∀ i, ∑ j ∈ Finset.range K, (if i + j < K then a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) else 0) =
          ∑ j ∈ Finset.range lb, if i + j < K then a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) else 0 := by
        intro i
        apply sum_range_pad (fun j => if i + j < K then a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) else 0)
          (le_max_right la lb)
        intro j hj; simp [hbz j hj]
      simp only [e3]
      apply sum_range_pad (fun i => ∑ j ∈ Finset.range lb,
        if i + j < K then a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) else 0) (le_max_left la lb)
      intro i hi; simp [haz i hi]
    have hFG : F * G = ∑ i ∈ Finset.range la, ∑ j ∈ Finset.range lb,
        a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) := by
      rw [hF, hG, Finset.sum_mul_sum]
    have hsplit : F * G - Kp = ∑ i ∈ Finset.range la, ∑ j ∈ Finset.range lb,
        if K ≤ i + j then a i * (s : ℂ) ^ i * (b j * (s : ℂ) ^ j) else 0 := by
      rw [hFG, hKq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i + j < K
      · simp [h, not_le.2 h]
      · simp [h, not_lt.1 h]
    -- the three error terms
    have hfs : ‖f s‖ ≤ ((({ A with h := min A.h B.h } : TModel).sup S : ℕ) : ℝ) / S :=
      TModel.norm_le_sup_aux hS A a ha f s (min A.h B.h) hs (hb s hsA)
    have hGs : ‖G‖ ≤ ((({ B with h := min A.h B.h } : TModel).sup S : ℕ) : ℝ) / S :=
      TModel.norm_le_sup_aux hS B b hb' (fun _ => G) s (min A.h B.h) hs (by
        beta_reduce; rw [hG, sub_self, norm_zero]; positivity)
    have hgG := hc s hsB
    have hfF := hb s hsA
    have ident : f s * g s - Kp = f s * (g s - G) + (f s - F) * G + (F * G - Kp) := by ring
    show ‖f s * g s - Kp‖ ≤ _
    rw [ident]
    have t1 : ‖f s * (g s - G)‖ ≤ ((({ A with h := min A.h B.h } : TModel).sup S : ℕ) : ℝ) / S * ((B.rem : ℝ) / S) := by
      rw [norm_mul]; exact mul_le_mul hfs hgG (norm_nonneg _) (by positivity)
    have t2 : ‖(f s - F) * G‖ ≤ ((A.rem : ℝ) / S) * (((({ B with h := min A.h B.h } : TModel).sup S : ℕ) : ℝ) / S) := by
      rw [norm_mul]; exact mul_le_mul hfF hGs (norm_nonneg _) (by positivity)
    have t3 : ‖F * G - Kp‖ ≤ ((∑ i ∈ Finset.range la, ∑ j ∈ Finset.range lb,
        if K ≤ i + j then ceilDiv (((A.coeffs.getD i FBall.zero).l1 + (A.coeffs.getD i FBall.zero).rad) *
          ((B.coeffs.getD j FBall.zero).l1 + (B.coeffs.getD j FBall.zero).rad) * (min A.h B.h) ^ (i + j))
          (S ^ (i + j + 1)) else 0 : ℕ) : ℝ) / S := by
      rw [hsplit]
      refine (norm_sum_le _ _).trans ?_
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases hij : K ≤ i + j
      · simp only [if_pos hij]
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have na := norm_le_l1_add hS (ha i)
        have nb := norm_le_l1_add hS (hb' j)
        have hp : |s| ^ i * |s| ^ j ≤ (((min A.h B.h : ℕ) : ℝ) / S) ^ (i + j) := by
          rw [pow_add]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs i) (pow_le_pow_left₀ (abs_nonneg _) hs j)
            (by positivity) (by positivity)
        have hSj : 0 < S ^ (i + j + 1) := pow_pos hS _
        have hcd := ceilDiv_ge (((A.coeffs.getD i FBall.zero).l1 + (A.coeffs.getD i FBall.zero).rad) *
          ((B.coeffs.getD j FBall.zero).l1 + (B.coeffs.getD j FBall.zero).rad) * (min A.h B.h) ^ (i + j)) hSj
        push_cast at hcd
        have e : ‖a i‖ * |s| ^ i * (‖b j‖ * |s| ^ j) = ‖a i‖ * ‖b j‖ * (|s| ^ i * |s| ^ j) := by ring
        rw [e]
        calc ‖a i‖ * ‖b j‖ * (|s| ^ i * |s| ^ j) ≤
            ((((A.coeffs.getD i FBall.zero).l1 + (A.coeffs.getD i FBall.zero).rad : ℕ) : ℝ) / S) *
              ((((B.coeffs.getD j FBall.zero).l1 + (B.coeffs.getD j FBall.zero).rad : ℕ) : ℝ) / S) *
              ((((min A.h B.h : ℕ) : ℝ) / S) ^ (i + j)) :=
              mul_le_mul (mul_le_mul na nb (norm_nonneg _) (by positivity)) hp (by positivity) (by positivity)
          _ = (((((A.coeffs.getD i FBall.zero).l1 + (A.coeffs.getD i FBall.zero).rad : ℕ) : ℝ)) *
              (((B.coeffs.getD j FBall.zero).l1 + (B.coeffs.getD j FBall.zero).rad : ℕ) : ℝ) *
              ((min A.h B.h : ℕ) : ℝ) ^ (i + j) / (S : ℝ) ^ (i + j + 1)) / S := by
                rw [div_pow, pow_succ]
                first | (field_simp; done) | (field_simp; ring)
          _ ≤ _ := by push_cast at hcd ⊢; gcongr
      · simp [hij]
    have hrem : ((TModel.mul S A B).rem : ℝ) / S = ((∑ i ∈ Finset.range la, ∑ j ∈ Finset.range lb,
        if K ≤ i + j then ceilDiv (((A.coeffs.getD i FBall.zero).l1 + (A.coeffs.getD i FBall.zero).rad) *
          ((B.coeffs.getD j FBall.zero).l1 + (B.coeffs.getD j FBall.zero).rad) * (min A.h B.h) ^ (i + j))
          (S ^ (i + j + 1)) else 0 : ℕ) : ℝ) / S +
        ((ceilDiv (({ A with h := min A.h B.h } : TModel).sup S * B.rem) S : ℕ) : ℝ) / S +
        ((ceilDiv (A.rem * ({ B with h := min A.h B.h } : TModel).sup S) S : ℕ) : ℝ) / S := by
      simp only [TModel.mul, TModel.tail_sum_eq]
      push_cast
      ring
    rw [hrem]
    have c1 : ((({ A with h := min A.h B.h } : TModel).sup S : ℕ) : ℝ) / S * ((B.rem : ℝ) / S) ≤
        ((ceilDiv (({ A with h := min A.h B.h } : TModel).sup S * B.rem) S : ℕ) : ℝ) / S := by
      have := ceilDiv_ge (({ A with h := min A.h B.h } : TModel).sup S * B.rem) hS
      push_cast at this
      calc _ = ((((({ A with h := min A.h B.h } : TModel).sup S : ℕ) : ℝ) * (B.rem : ℝ)) / S) / S := by
              field_simp
        _ ≤ _ := by gcongr
    have c2 : (A.rem : ℝ) / S * ((({ B with h := min A.h B.h } : TModel).sup S : ℕ) / S : ℝ) ≤
        ((ceilDiv (A.rem * ({ B with h := min A.h B.h } : TModel).sup S) S : ℕ) : ℝ) / S := by
      have := ceilDiv_ge (A.rem * ({ B with h := min A.h B.h } : TModel).sup S) hS
      push_cast at this
      calc _ = (((A.rem : ℝ) * ((({ B with h := min A.h B.h } : TModel).sup S : ℕ) : ℝ)) / S) / S := by
              field_simp
        _ ≤ _ := by gcongr
    have n3 := norm_add_le (f s * (g s - G) + (f s - F) * G) (F * G - Kp)
    have n2 := norm_add_le (f s * (g s - G)) ((f s - F) * G)
    linarith


theorem TModel.pow_sound' (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f) :
    ∀ k : ℕ, (TModel.pow S A k).Contains S (fun s => f s ^ k)
  | 0 => by simpa [TModel.pow] using TModel.const_sound hS (FBall.one_sound hS)
  | k + 1 => by
    have := TModel.mul_sound' hS (TModel.pow_sound' hS hf k) hf
    simpa [TModel.pow, pow_succ] using this

theorem hornerBall_sound (hS : 0 < S) {y : FBall} {z : ℂ} (hy : y.Contains S z) :
    ∀ (L : List FBall) (a : ℕ → ℂ), (∀ j (hj : j < L.length), (L.get ⟨j, hj⟩).Contains S (a j)) →
      (hornerBall S L y).Contains S (∑ j ∈ Finset.range L.length, a j * z ^ j)
  | [], a, _ => by simpa [hornerBall] using FBall.zero_sound S
  | b :: L, a, h => by
    have ih := hornerBall_sound hS hy L (fun j => a (j + 1)) (fun j hj => by
      have := h (j + 1) (by simpa using Nat.succ_lt_succ hj)
      simpa using this)
    have h0 : b.Contains S (a 0) := by simpa using h 0 (by simp)
    have hm := FBall.add_sound h0 (FBall.mul_sound hS hy ih)
    have e : ∑ j ∈ Finset.range (b :: L).length, a j * z ^ j =
        a 0 + z * ∑ j ∈ Finset.range L.length, a (j + 1) * z ^ j := by
      rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    simpa [hornerBall, List.foldr] using hm

theorem TModel.evalBall_sound' (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f)
    {sb : FBall} {s : ℝ} (hs : sb.Contains S s) (hsh : |s| ≤ A.h / S) :
    (TModel.evalBall S A sb).Contains S (f s) := by
  obtain ⟨hc, a, ha, hb⟩ := hf
  have hv := hornerBall_sound hS hs A.coeffs a ha
  have h1 := hb s hsh
  unfold TModel.evalBall FBall.Contains at *
  dsimp only
  have e : f s - FBall.cen S ⟨(hornerBall S A.coeffs sb).re, (hornerBall S A.coeffs sb).im,
      (hornerBall S A.coeffs sb).rad + A.rem⟩ =
      (f s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j) +
        (∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j - FBall.cen S (hornerBall S A.coeffs sb)) := by
    simp only [FBall.cen]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  push_cast
  rw [add_div]
  linarith

end TMAlg2


section TMAlg3
variable {S : ℕ}

theorem integral_cpow_mono (j : ℕ) (s : ℝ) :
    ∫ u in (0 : ℝ)..s, (u : ℂ) ^ j = ((s : ℂ) ^ (j + 1)) / ((j : ℂ) + 1) := by
  have h1 : (fun u : ℝ => (u : ℂ) ^ j) = fun u => ((u ^ j : ℝ) : ℂ) := by funext u; simp
  rw [h1, intervalIntegral.integral_ofReal, integral_pow]
  push_cast
  simp

theorem integral_poly (a : ℕ → ℂ) (len : ℕ) (s : ℝ) :
    ∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.range len, a j * (u : ℂ) ^ j =
      ∑ j ∈ Finset.range len, a j / ((j : ℂ) + 1) * (s : ℂ) ^ (j + 1) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_cpow_mono]
    ring
  · intro j _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem TModel.integrate_getD (S : ℕ) (A : TModel) (c0 : FBall) (j : ℕ) :
    (TModel.integrate S A c0).coeffs.getD (j + 1) FBall.zero =
      if j < A.coeffs.length then FBall.scaleDiv (j + 1) (A.coeffs.getD j FBall.zero) else FBall.zero := by
  by_cases hj : j < A.coeffs.length
  · rw [if_pos hj]
    simp [TModel.integrate, List.getD_eq_getElem?_getD, hj]
  · rw [if_neg hj]
    apply TModel.getD_eq_zero
    simp [TModel.integrate]; omega

theorem TModel.integrate_sound' (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f)
    {c0 : FBall} {c : ℂ} (hc : c0.Contains S c) :
    (TModel.integrate S A c0).Contains S (fun s => c + ∫ u in (0 : ℝ)..s, f u) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [TModel.contains_iff_pad] at hf ⊢
  obtain ⟨hcont, a, ha, haz, hb⟩ := hf
  set len := A.coeffs.length with hlen
  have hh : (TModel.integrate S A c0).h = A.h := rfl
  have hr : (TModel.integrate S A c0).rem = ceilDiv (A.rem * A.h) S := rfl
  have hl : (TModel.integrate S A c0).coeffs.length = len + 1 := by simp [TModel.integrate, hlen]
  have hle : -(A.h : ℝ) / S ≤ (A.h : ℝ) / S := by
    have : (0 : ℝ) ≤ A.h := Nat.cast_nonneg _
    have : -(A.h : ℝ) / S ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg <;> [linarith; exact hS'.le]
    have : (0 : ℝ) ≤ (A.h : ℝ) / S := by positivity
    linarith
  have hInt : IntervalIntegrable f MeasureTheory.volume (-(A.h : ℝ) / S) ((A.h : ℝ) / S) :=
    hcont.intervalIntegrable_of_Icc hle
  have hzero : (0 : ℝ) ∈ Set.uIcc (-(A.h : ℝ) / S) ((A.h : ℝ) / S) := by
    rw [Set.uIcc_of_le hle]
    constructor
    · have : -(A.h : ℝ) / S ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg <;> [linarith [Nat.cast_nonneg (α := ℝ) A.h]; exact hS'.le]
      exact this
    · positivity
  let a' : ℕ → ℂ := fun k => if k = 0 then c else a (k - 1) / (((k - 1 : ℕ) : ℂ) + 1)
  refine ⟨?_, a', fun k => ?_, fun k hk => ?_, fun s hs => ?_⟩
  · rw [hh]
    have := intervalIntegral.continuousOn_primitive_interval' hInt hzero
    rw [Set.uIcc_of_le hle] at this
    exact continuousOn_const.add this
  · rcases k with _ | j
    · simpa [a', TModel.integrate] using hc
    · rw [TModel.integrate_getD]
      by_cases hj : j < len
      · rw [if_pos hj]
        have := FBall.scaleDiv_sound hS (Nat.succ_pos j) (ha j)
        simpa [a'] using this
      · rw [if_neg hj]
        have : a j = 0 := haz j (not_lt.1 hj)
        simp only [a', Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, this, zero_div]
        exact FBall.zero_sound S
  · rw [hl] at hk
    rcases k with _ | j
    · omega
    · have : a j = 0 := haz j (by omega)
      simp [a', this]
  · have hs' : |s| ≤ (A.h : ℝ) / S := hs
    show ‖(c + ∫ u in (0 : ℝ)..s, f u) - ∑ k ∈ Finset.range (TModel.integrate S A c0).coeffs.length,
      a' k * (s : ℂ) ^ k‖ ≤ ((TModel.integrate S A c0).rem : ℝ) / S
    rw [hl, hr]
    have hsub : Set.uIcc (0 : ℝ) s ⊆ Set.uIcc (-(A.h : ℝ) / S) ((A.h : ℝ) / S) := by
      rw [Set.uIcc_of_le hle]
      intro u hu
      rw [Set.mem_uIcc] at hu
      rw [abs_le] at hs'
      have e : -(A.h : ℝ) / S = -((A.h : ℝ) / S) := by ring
      rw [e]
      constructor <;> (rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hs'.1, hs'.2])
    have hfi : IntervalIntegrable f MeasureTheory.volume 0 s := hInt.mono_set hsub
    have hPc : Continuous fun u : ℝ => ∑ j ∈ Finset.range len, a j * (u : ℂ) ^ j :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (Complex.continuous_ofReal.pow j)
    have hPi : IntervalIntegrable (fun u : ℝ => ∑ j ∈ Finset.range len, a j * (u : ℂ) ^ j)
        MeasureTheory.volume 0 s := hPc.intervalIntegrable _ _
    have hsplit : ∫ u in (0 : ℝ)..s, f u =
        (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.range len, a j * (u : ℂ) ^ j) +
          ∫ u in (0 : ℝ)..s, (f u - ∑ j ∈ Finset.range len, a j * (u : ℂ) ^ j) := by
      rw [← intervalIntegral.integral_add hPi (hfi.sub hPi)]
      congr 1; funext u; ring
    have hsum : ∑ k ∈ Finset.range (len + 1), a' k * (s : ℂ) ^ k =
        c + ∑ j ∈ Finset.range len, a j / ((j : ℂ) + 1) * (s : ℂ) ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp [a', add_comm]
    have key : (c + ∫ u in (0 : ℝ)..s, f u) - ∑ k ∈ Finset.range (len + 1), a' k * (s : ℂ) ^ k =
        ∫ u in (0 : ℝ)..s, (f u - ∑ j ∈ Finset.range len, a j * (u : ℂ) ^ j) := by
      rw [hsum, hsplit, integral_poly]; ring
    rw [key]
    have hb2 : ∀ u ∈ Set.uIoc (0 : ℝ) s, ‖f u - ∑ j ∈ Finset.range len, a j * (u : ℂ) ^ j‖ ≤ (A.rem : ℝ) / S := by
      intro u hu
      have hu' : u ∈ Set.uIcc (-(A.h : ℝ) / S) ((A.h : ℝ) / S) := hsub (Set.uIoc_subset_uIcc hu)
      rw [Set.uIcc_of_le hle] at hu'
      apply hb u
      rw [abs_le]
      have e : -(A.h : ℝ) / S = -((A.h : ℝ) / S) := by ring
      rw [e] at hu'
      exact hu'
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb2
    refine h1.trans ?_
    rw [sub_zero]
    have h2 : (A.rem : ℝ) / S * |s| ≤ (A.rem : ℝ) / S * ((A.h : ℝ) / S) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    refine h2.trans ?_
    have h3 := ceilDiv_ge (A.rem * A.h) hS
    push_cast at h3
    calc (A.rem : ℝ) / S * ((A.h : ℝ) / S) = ((A.rem : ℝ) * A.h / S) / S := by field_simp
      _ ≤ _ := by gcongr


end TMAlg3

section TMInv
variable {S : ℕ}

theorem geo_neg (w : ℂ) (K : ℕ) : (1 + w) * ∑ k ∈ Finset.range K, (-w) ^ k = 1 - (-w) ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Widening the remainder. -/
theorem TModel.widen_sound (hS : 0 < S) {T : TModel} {σ g : ℝ → ℂ} (hσ : T.Contains S σ) (e : ℕ)
    (hg : ContinuousOn g (Set.Icc (-(T.h : ℝ) / S) (T.h / S)))
    (hb : ∀ s : ℝ, |s| ≤ T.h / S → ‖g s - σ s‖ ≤ (e : ℝ) / S) :
    ({ T with rem := T.rem + e } : TModel).Contains S g := by
  obtain ⟨hc, a, ha, hb'⟩ := hσ
  refine ⟨hg, a, ha, fun s hs => ?_⟩
  have h1 := hb s hs
  have h2 := hb' s hs
  have : ‖g s - ∑ j ∈ Finset.range T.coeffs.length, a j * (s : ℂ) ^ j‖ ≤
      ‖g s - σ s‖ + ‖σ s - ∑ j ∈ Finset.range T.coeffs.length, a j * (s : ℂ) ^ j‖ := by
    have := norm_add_le (g s - σ s) (σ s - ∑ j ∈ Finset.range T.coeffs.length, a j * (s : ℂ) ^ j)
    simpa using this
  refine this.trans ?_
  show _ ≤ (((T.rem + e : ℕ)) : ℝ) / S
  push_cast
  rw [add_div]
  linarith

theorem TModel.series_sound (hS : 0 < S) {U : TModel} {w : ℝ → ℂ} (hU : U.Contains S w) (h0 : ℕ)
    (hUh : U.h = h0) :
    ∀ m : ℕ, (((List.range m).foldl
        (fun (acc : TModel × TModel) _ => (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg U)))
        (TModel.const h0 FBall.zero, TModel.const h0 (FBall.one S))).1.Contains S
          (fun s => ∑ k ∈ Finset.range m, (-w s) ^ k) ∧
      ((List.range m).foldl
        (fun (acc : TModel × TModel) _ => (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg U)))
        (TModel.const h0 FBall.zero, TModel.const h0 (FBall.one S))).2.Contains S
          (fun s => (-w s) ^ m)) ∧
      ((List.range m).foldl
        (fun (acc : TModel × TModel) _ => (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg U)))
        (TModel.const h0 FBall.zero, TModel.const h0 (FBall.one S))).1.h = h0 := by
  have key : ∀ m : ℕ, (((List.range m).foldl
        (fun (acc : TModel × TModel) _ => (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg U)))
        (TModel.const h0 FBall.zero, TModel.const h0 (FBall.one S))).1.Contains S
          (fun s => ∑ k ∈ Finset.range m, (-w s) ^ k) ∧
      ((List.range m).foldl
        (fun (acc : TModel × TModel) _ => (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg U)))
        (TModel.const h0 FBall.zero, TModel.const h0 (FBall.one S))).2.Contains S
          (fun s => (-w s) ^ m)) ∧
      ((List.range m).foldl
        (fun (acc : TModel × TModel) _ => (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg U)))
        (TModel.const h0 FBall.zero, TModel.const h0 (FBall.one S))).1.h = h0 ∧
      ((List.range m).foldl
        (fun (acc : TModel × TModel) _ => (TModel.add acc.1 acc.2, TModel.mul S acc.2 (TModel.neg U)))
        (TModel.const h0 FBall.zero, TModel.const h0 (FBall.one S))).2.h = h0 := by
    intro m
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, pow_zero]
      exact ⟨⟨TModel.const_sound hS (FBall.zero_sound S), TModel.const_sound hS (FBall.one_sound hS)⟩, rfl, rfl⟩
    | succ m ih =>
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · have := TModel.add_sound' hS i1 i2
        simpa [Finset.sum_range_succ] using this
      · have := TModel.mul_sound' hS i2 (TModel.neg_sound hS hU)
        simpa [pow_succ] using this
      · show min _ _ = h0
        rw [i3, i4, min_self]
      · show min _ _ = h0
        rw [i4]
        show min h0 U.h = h0
        rw [hUh, min_self]
  intro m
  obtain ⟨h1, h3, _⟩ := key m
  exact ⟨h1, h3⟩

theorem inv_finish (hS : 0 < S) {S0 : TModel} {i0 : FBall} {α : ℂ} {uf f : ℝ → ℂ} {K q Ah : ℕ}
    (hα0 : α ≠ 0) (hi0 : i0.Contains S α⁻¹)
    (hS0 : S0.Contains S (fun s => ∑ k ∈ Finset.range K, (-uf s) ^ k)) (hS0h : S0.h = Ah)
    (hfs : ∀ s, f s = α * (1 + uf s))
    (hcont : ContinuousOn uf (Set.Icc (-(Ah : ℝ) / S) (Ah / S)))
    (hρ : ∀ s : ℝ, |s| ≤ (Ah : ℝ) / S → ‖uf s‖ ≤ (q : ℝ) / S) (hq : q < S) (hK : 1 ≤ K) :
    (TModel.scale S i0 { S0 with rem := S0.rem + ceilDiv (q ^ K * S) ((S - q) * S ^ (K - 1)) }).Contains S
      (fun s => (f s)⁻¹) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hρ1 : (q : ℝ) / S < 1 := by rw [div_lt_one hS']; exact_mod_cast hq
  have hρ0 : (0 : ℝ) ≤ (q : ℝ) / S := by positivity
  have hnz1 : ∀ s : ℝ, |s| ≤ (Ah : ℝ) / S → 1 + uf s ≠ 0 := by
    intro s hs h1
    have : uf s = -1 := by linear_combination h1
    have h2 := hρ s hs
    rw [this, norm_neg, norm_one] at h2
    linarith
  have habs : ∀ s ∈ Set.Icc (-(Ah : ℝ) / S) ((Ah : ℝ) / S), |s| ≤ (Ah : ℝ) / S := by
    intro s hs
    rw [abs_le]
    obtain ⟨h1, h2⟩ := hs
    have : -(Ah : ℝ) / S = -((Ah : ℝ) / S) := by ring
    exact ⟨by linarith, h2⟩
  have hcg : ContinuousOn (fun s : ℝ => (1 + uf s)⁻¹) (Set.Icc (-(Ah : ℝ) / S) ((Ah : ℝ) / S)) :=
    (continuousOn_const.add hcont).inv₀ (fun s hs => hnz1 s (habs s hs))
  have hb : ∀ s : ℝ, |s| ≤ (S0.h : ℝ) / S →
      ‖(1 + uf s)⁻¹ - ∑ k ∈ Finset.range K, (-uf s) ^ k‖ ≤
        ((ceilDiv (q ^ K * S) ((S - q) * S ^ (K - 1)) : ℕ) : ℝ) / S := by
    intro s hs
    rw [hS0h] at hs
    have hw := hρ s hs
    have hn := hnz1 s hs
    set w := uf s with hw'
    have hr0 : 0 ≤ ‖w‖ := norm_nonneg _
    have e : (1 + w)⁻¹ - ∑ k ∈ Finset.range K, (-w) ^ k = (-w) ^ K / (1 + w) := by
      have := geo_neg w K
      field_simp
      linear_combination -this
    rw [e, norm_div, norm_pow, norm_neg]
    have h1 : 1 - (q : ℝ) / S ≤ ‖1 + w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-w)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    have h2 : ‖w‖ ^ K / ‖1 + w‖ ≤ ((q : ℝ) / S) ^ K / (1 - (q : ℝ) / S) := by
      have hpos : 0 < 1 - (q : ℝ) / S := by linarith
      calc ‖w‖ ^ K / ‖1 + w‖ ≤ ((q : ℝ) / S) ^ K / ‖1 + w‖ := by
            gcongr
        _ ≤ ((q : ℝ) / S) ^ K / (1 - (q : ℝ) / S) := by
            apply div_le_div_of_nonneg_left (by positivity) hpos h1
    refine h2.trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have hSq : (0 : ℝ) < (S : ℝ) - q := by
      have : (q : ℝ) < S := by exact_mod_cast hq
      linarith
    have hpos2 : 0 < (S - q) * S ^ (m + 1 - 1) := Nat.mul_pos (Nat.sub_pos_of_lt hq) (pow_pos hS _)
    have hc := ceilDiv_ge (q ^ (m + 1) * S) hpos2
    push_cast [Nat.cast_sub hq.le] at hc
    simp only [Nat.add_sub_cancel] at hc ⊢
    have e2 : ((q : ℝ) / S) ^ (m + 1) / (1 - (q : ℝ) / S) =
        ((q : ℝ) ^ (m + 1) * S / (((S : ℝ) - q) * (S : ℝ) ^ m)) / S := by
      rw [div_pow, pow_succ (S : ℝ) m]
      first | (field_simp; done) | (field_simp; ring)
    rw [e2]
    gcongr
  have hW := TModel.widen_sound hS hS0 (ceilDiv (q ^ K * S) ((S - q) * S ^ (K - 1)))
    (by rw [hS0h]; exact hcg) hb
  have hsc := TModel.scale_sound hS hi0 hW
  convert hsc using 2 with s
  rw [hfs s, mul_inv]

theorem TModel.inv?_sound' (hS : 0 < S) {A I : TModel} {f : ℝ → ℂ} (hf : A.Contains S f)
    (h : TModel.inv? S A = some I) :
    (∀ s : ℝ, |s| ≤ A.h / S → f s ≠ 0) ∧ I.Contains S (fun s => (f s)⁻¹) ∧ I.h = A.h := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hf0 := hf
  rw [TModel.contains_iff_pad] at hf0
  obtain ⟨hcont, a, ha, haz, hb⟩ := hf0
  unfold TModel.inv? at h
  rcases hc0 : A.coeffs.head? with _ | a0
  · rw [hc0] at h; simp at h
  · rw [hc0] at h
    dsimp only at h
    rcases hi0 : FBall.inv? S a0 with _ | i0
    · rw [hi0] at h; simp at h
    · rw [hi0] at h
      dsimp only at h
      split_ifs at h with hq
      obtain rfl := Option.some.inj h
      have hA0 : a0 = A.coeffs.getD 0 FBall.zero := by
        cases hl : A.coeffs with
        | nil => rw [hl] at hc0; simp at hc0
        | cons b L => rw [hl] at hc0; simp at hc0 ⊢; first | exact hc0.symm | exact hc0 | simp [hc0]
      have hα : a0.Contains S (a 0) := by rw [hA0]; exact ha 0
      obtain ⟨hα0, hi0'⟩ := FBall.inv?_sound hS hα hi0
      have hconst := TModel.const_sound hS hα (h := A.h)
      have hsub : (TModel.sub A (TModel.const A.h a0)).Contains S (fun s => f s - a 0) := by
        unfold TModel.sub
        have := TModel.add_sound' hS hf (TModel.neg_sound hS hconst)
        simpa [sub_eq_add_neg] using this
      have hU := TModel.scale_sound hS hi0' hsub
      set u := TModel.scale S i0 (TModel.sub A (TModel.const A.h a0)) with hu
      set uf : ℝ → ℂ := fun s => (a 0)⁻¹ * (f s - a 0) with huf
      have huh : u.h = A.h := by simp [hu, TModel.scale, TModel.sub, TModel.add, TModel.neg, TModel.const]
      -- the modulus bound of `uf`
      have hUp := hU
      rw [TModel.contains_iff_pad] at hUp
      obtain ⟨hUc, au, hau, hauz, hbu⟩ := hUp
      have hρ : ∀ s : ℝ, |s| ≤ (A.h : ℝ) / S → ‖uf s‖ ≤ ((u.sup S : ℕ) : ℝ) / S := by
        intro s hs
        have := TModel.norm_le_sup_aux hS u au hau uf s u.h (by rw [huh]; exact hs) (hbu s (by rw [huh]; exact hs))
        simpa using this
      have hqS : ((u.sup S : ℕ) : ℝ) / S < 1 := by
        rw [div_lt_one hS']; exact_mod_cast hq
      have hfs : ∀ s, f s = a 0 * (1 + uf s) := by
        intro s; simp only [huf]; field_simp; ring
      have hnz : ∀ s : ℝ, |s| ≤ (A.h : ℝ) / S → f s ≠ 0 := by
        intro s hs
        rw [hfs s]
        refine mul_ne_zero hα0 ?_
        intro h1
        have : uf s = -1 := by linear_combination h1
        have h2 := hρ s hs
        rw [this, norm_neg, norm_one] at h2
        linarith
      refine ⟨hnz, ?_⟩
      -- the series
      obtain ⟨⟨hs1, hs2⟩, hsh⟩ := TModel.series_sound hS hU A.h huh A.coeffs.length
      have hK1 : 1 ≤ A.coeffs.length := by
        rcases hl : A.coeffs with _ | ⟨b, L⟩
        · rw [hl] at hc0; simp at hc0
        · simp
      exact ⟨inv_finish hS hα0 hi0' hs1 hsh (fun s => by simp only [huf]; field_simp; ring)
        (by rw [← huh]; exact hUc) (by intro s hs; exact hρ s hs) hq hK1, hsh⟩


end TMInv

/-- T12: add and mul are sound; T13: `inv?`; T12b: `pow`; T14: `integrate`; T15: `evalBall`. -/
theorem TModel.add_sound {S : ℕ} (hS : 0 < S) {A B : TModel} {f g : ℝ → ℂ}
    (hf : A.Contains S f) (hg : B.Contains S g) : (A.add B).Contains S (fun s => f s + g s) :=
  TModel.add_sound' hS hf hg

theorem TModel.mul_sound {S : ℕ} (hS : 0 < S) {A B : TModel} {f g : ℝ → ℂ}
    (hf : A.Contains S f) (hg : B.Contains S g) : (TModel.mul S A B).Contains S (fun s => f s * g s) :=
  TModel.mul_sound' hS hf hg

theorem TModel.inv?_sound {S : ℕ} (hS : 0 < S) {A I : TModel} {f : ℝ → ℂ}
    (hf : A.Contains S f) (h : TModel.inv? S A = some I) :
    (∀ s : ℝ, |s| ≤ A.h / S → f s ≠ 0) ∧ I.Contains S (fun s => (f s)⁻¹) :=
  ⟨(TModel.inv?_sound' hS hf h).1, (TModel.inv?_sound' hS hf h).2.1⟩

theorem TModel.pow_sound {S : ℕ} (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f) (k : ℕ) :
    (TModel.pow S A k).Contains S (fun s => f s ^ k) :=
  TModel.pow_sound' hS hf k

theorem TModel.integrate_sound {S : ℕ} (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f)
    {c0 : FBall} {c : ℂ} (hc : c0.Contains S c) :
    (TModel.integrate S A c0).Contains S (fun s => c + ∫ u in (0 : ℝ)..s, f u) :=
  TModel.integrate_sound' hS hf hc

theorem TModel.evalBall_sound {S : ℕ} (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f)
    {sb : FBall} {s : ℝ} (hs : sb.Contains S s) (hsh : |s| ≤ A.h / S) :
    (TModel.evalBall S A sb).Contains S (f s) :=
  TModel.evalBall_sound' hS hf hs hsh

section TMAlg4
variable {S : ℕ}

theorem tmMulI_sound (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f) :
    (tmMulI A).Contains S (fun s => Complex.I * f s) := by
  obtain ⟨hc, a, ha, hb⟩ := hf
  refine ⟨continuousOn_const.mul hc, fun j => Complex.I * a j, fun j hj => ?_, fun s hs => ?_⟩
  · have hj' : j < A.coeffs.length := by simpa [tmMulI] using hj
    have := fballMulI_sound (ha j hj')
    simpa [tmMulI] using this
  · have := hb s hs
    have e : Complex.I * f s - ∑ j ∈ Finset.range (tmMulI A).coeffs.length, Complex.I * a j * (s : ℂ) ^ j =
        Complex.I * (f s - ∑ j ∈ Finset.range A.coeffs.length, a j * (s : ℂ) ^ j) := by
      simp [tmMulI, mul_sub, Finset.mul_sum, mul_assoc]
    rw [e, norm_mul, Complex.norm_I, one_mul]
    simpa [tmMulI] using this

theorem evalPolyTM_sound (hS : 0 < S) {n : ℕ} {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {z : TModel} {zf : ℝ → ℂ} (hz : z.Contains S zf)
    (p : CandidatePolynomial (CandidateKept n)) :
    (evalPolyTM S xs z p).Contains S (fun s => CandidatePolynomial.eval (Rat.castHom ℂ)
      (fun i : CandidateKept n => i.elim (zf s) (fun j => (x j : ℂ))) p) := by
  have key : ∀ (L : List (CandidateMonomial (CandidateKept n))) (acc : TModel) (g : ℝ → ℂ),
      acc.Contains S g →
      (L.foldl (fun acc t =>
        TModel.add acc (TModel.scale S
          ((List.finRange n).foldl
            (fun a j => FBall.mul S a (FBall.pow S (xs j) (t.powers (some j))))
            (FBall.ofFrac S t.coeff.num t.coeff.den)) (TModel.pow S z (t.powers none)))) acc).Contains S
        (fun s => g s + (L.map fun t => CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
          (fun i : CandidateKept n => i.elim (zf s) (fun j => (x j : ℂ))) t).sum) := by
    intro L
    induction L with
    | nil => intro acc g hg; simpa using hg
    | cons t L ih =>
      intro acc g hg
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hc := foldl_mul_sound hS (List.finRange n)
        (fun j => FBall.pow S (xs j) (t.powers (some j)))
        (fun j => ((x j : ℂ)) ^ (t.powers (some j)))
        (fun j => FBall.pow_sound hS (hxs j) _) _ _ (ofFrac_rat_sound hS t.coeff)
      have hsc := TModel.scale_sound hS hc (TModel.pow_sound' hS hz (t.powers none))
      have hadd := TModel.add_sound' hS hg hsc
      have := ih _ _ hadd
      convert this using 2 with s
      have e : CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
          (fun i : CandidateKept n => i.elim (zf s) (fun j => (x j : ℂ))) t =
          (t.coeff : ℂ) * (((List.finRange n).map fun j => ((x j : ℂ)) ^ (t.powers (some j))).prod) *
            (zf s) ^ (t.powers none) := by
        rw [← Fin.prod_univ_def]
        simp only [CandidatePolynomial.evalMonomial, Fintype.prod_option, Rat.coe_castHom,
          Option.elim_none, Option.elim_some]
        ring
      rw [e]; ring
  have h0 := key p (TModel.const z.h FBall.zero) (fun _ => 0) (TModel.const_sound hS (FBall.zero_sound S))
  unfold evalPolyTM
  simpa [CandidatePolynomial.eval] using h0

theorem CurvePoly.evalTM_sound' (hS : 0 < S) {n : ℕ} (P : CurvePoly n) {xs : Fin n → FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {Zm Ym : TModel} {z y : ℝ → ℂ}
    (hz : Zm.Contains S z) (hy : Ym.Contains S y) :
    (P.evalTM S xs Zm Ym).Contains S (fun s => P.eval x (z s) (y s)) := by
  have key : ∀ (L : List (Fin (P.deg + 1))) (acc : TModel) (g : ℝ → ℂ), acc.Contains S g →
      (L.foldl (fun acc k =>
        TModel.add acc (TModel.mul S
          (TModel.add (evalPolyTM S xs Zm (P.coeff k).realCoefficients)
            (tmMulI (evalPolyTM S xs Zm (P.coeff k).imagCoefficients)))
          (TModel.pow S Ym k.val))) acc).Contains S
        (fun s => g s + (L.map fun k => cpolyAt (P.coeff k) x (z s) * (y s) ^ (k : ℕ)).sum) := by
    intro L
    induction L with
    | nil => intro acc g hg; simpa using hg
    | cons k L ih =>
      intro acc g hg
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hcoef := TModel.add_sound' hS (evalPolyTM_sound hS hxs hz (P.coeff k).realCoefficients)
        (tmMulI_sound hS (evalPolyTM_sound hS hxs hz (P.coeff k).imagCoefficients))
      have hm := TModel.mul_sound' hS hcoef (TModel.pow_sound' hS hy k.val)
      have hadd := TModel.add_sound' hS hg hm
      have := ih _ _ hadd
      convert this using 2 with s
      simp only [cpolyAt]
      ring
  have h0 := key (List.finRange (P.deg + 1)) (TModel.const Zm.h FBall.zero) (fun _ => 0)
    (TModel.const_sound hS (FBall.zero_sound S))
  unfold CurvePoly.evalTM CurvePoly.eval
  simp only [← Fin.sum_univ_def] at h0
  simpa using h0


end TMAlg4



section TMH
variable {S : ℕ}

theorem TModel.pow_h (A : TModel) (k : ℕ) : (TModel.pow S A k).h = A.h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show min (TModel.pow S A k).h A.h = A.h
    rw [ih, min_self]

theorem evalPolyTM_h {n : ℕ} (xs : Fin n → FBall) (z : TModel)
    (p : CandidatePolynomial (CandidateKept n)) : (evalPolyTM S xs z p).h = z.h := by
  unfold evalPolyTM
  have key : ∀ (L : List (CandidateMonomial (CandidateKept n))) (acc : TModel), acc.h = z.h →
      (L.foldl (fun acc t =>
        TModel.add acc (TModel.scale S
          ((List.finRange n).foldl
            (fun a j => FBall.mul S a (FBall.pow S (xs j) (t.powers (some j))))
            (FBall.ofFrac S t.coeff.num t.coeff.den)) (TModel.pow S z (t.powers none)))) acc).h = z.h := by
    intro L
    induction L with
    | nil => intro acc h; exact h
    | cons t L ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      show min acc.h (TModel.pow S z (t.powers none)).h = z.h
      rw [h, TModel.pow_h, min_self]
  exact key _ _ rfl

theorem CurvePoly.evalTM_h {n : ℕ} (P : CurvePoly n) (xs : Fin n → FBall) (z y : TModel)
    (hy : y.h = z.h) : (P.evalTM S xs z y).h = z.h := by
  unfold CurvePoly.evalTM
  have key : ∀ (L : List (Fin (P.deg + 1))) (acc : TModel), acc.h = z.h →
      (L.foldl (fun acc k =>
        TModel.add acc (TModel.mul S
          (TModel.add (evalPolyTM S xs z (P.coeff k).realCoefficients)
            (tmMulI (evalPolyTM S xs z (P.coeff k).imagCoefficients)))
          (TModel.pow S y k.val))) acc).h = z.h := by
    intro L
    induction L with
    | nil => intro acc h; exact h
    | cons k L ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      show min acc.h (min (min (evalPolyTM S xs z (P.coeff k).realCoefficients).h
        (evalPolyTM S xs z (P.coeff k).imagCoefficients).h) (TModel.pow S y k.val).h) = z.h
      rw [h, evalPolyTM_h, evalPolyTM_h, TModel.pow_h, hy]
      simp
  exact key _ _ rfl

end TMH

/-- T16, T16': evaluation of `P`, of `F''` on models. -/
theorem CurvePoly.evalTM_sound {n : ℕ} {S : ℕ} (hS : 0 < S) (P : CurvePoly n) {xs : Fin n → FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {Zm Ym : TModel} {z y : ℝ → ℂ}
    (hz : Zm.Contains S z) (hy : Ym.Contains S y) :
    (P.evalTM S xs Zm Ym).Contains S (fun s => P.eval x (z s) (y s)) :=
  CurvePoly.evalTM_sound' hS P hxs hz hy

/-- The tracked root on a piece (D063): Newton in the model ring `st.newtonIters` times, then the remainder
from ONE pointwise Krawczyk of the residual over `s ∈ [-h, h]`. -/
def solveRoot? {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (xs : Fin n → FBall) (known : TModel)
    (start : FBall) : Option TModel :=
  let dP := P.pder .y
  let step := fun (y : Option TModel) =>
    y.bind fun y =>
      ((dP.evalTM S xs known y).inv? S).map fun di =>
        TModel.sub y (TModel.mul S (P.evalTM S xs known y) di)
  let y := (List.range st.newtonIters).foldl (fun acc _ => step acc) (some (TModel.const known.h start))
  y.bind fun y =>
    let r := P.evalTM S xs known y
    let d := dP.evalTM S xs known y
    let d0 := d.coeffs.headD FBall.zero
    let dlow := (max d0.re.natAbs d0.im.natAbs) - d0.rad - (d.sup S - (d0.l1 + d0.rad))
    if dlow = 0 then none else
      let ρ := ceilDiv (2 * r.sup S * S) dlow
      let yw := { y with rem := y.rem + ρ }
      let Dy := dP.evalTM S xs known yw
      match d.inv? S with
      | none => none
      | some di =>
        let w := TModel.sub (TModel.const known.h (FBall.one S)) (TModel.mul S Dy di)
        if ceilDiv (r.sup S * S) dlow + ceilDiv (w.sup S * ρ) S ≤ ρ ∧ w.sup S < S ∧
            (TModel.sub yw (TModel.const known.h ⟨start.re, start.im, 0⟩)).sup S ≤ start.rad then
          some yw else none

theorem abs_le_of_mem_Icc {S H : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (-(H : ℝ) / S) ((H : ℝ) / S)) :
    |s| ≤ (H : ℝ) / S := by
  rw [abs_le]
  obtain ⟨h1, h2⟩ := hs
  have : -(H : ℝ) / S = -((H : ℝ) / S) := by ring
  exact ⟨by linarith, h2⟩


section TMRoot
variable {S : ℕ}

/-- The lower bound of the modulus of a model whose constant coefficient dominates. -/
theorem TModel.norm_ge_dlow (hS : 0 < S) {d : TModel} {D : ℝ → ℂ} (hD : d.Contains S D)
    (hpos : (max (d.coeffs.headD FBall.zero).re.natAbs (d.coeffs.headD FBall.zero).im.natAbs) -
      (d.coeffs.headD FBall.zero).rad - (d.sup S - ((d.coeffs.headD FBall.zero).l1 +
        (d.coeffs.headD FBall.zero).rad)) ≠ 0)
    {s : ℝ} (hs : |s| ≤ (d.h : ℝ) / S) :
    (((max (d.coeffs.headD FBall.zero).re.natAbs (d.coeffs.headD FBall.zero).im.natAbs) -
      (d.coeffs.headD FBall.zero).rad - (d.sup S - ((d.coeffs.headD FBall.zero).l1 +
        (d.coeffs.headD FBall.zero).rad)) : ℕ) : ℝ) / S ≤ ‖D s‖ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [TModel.contains_iff_pad] at hD
  obtain ⟨hc, a, ha, haz, hb⟩ := hD
  set len := d.coeffs.length with hlen
  have hlen1 : 1 ≤ len := by
    by_contra h0
    have h00 : len = 0 := by omega
    have : d.coeffs = [] := List.length_eq_zero_iff.1 h00
    apply hpos
    simp [this, FBall.zero]
  obtain ⟨len', hl'⟩ : ∃ len', len = len' + 1 := ⟨len - 1, by omega⟩
  have hd0 : d.coeffs.headD FBall.zero = d.coeffs.getD 0 FBall.zero := by
    cases hl : d.coeffs <;> simp
  have ha0 := ha 0
  rw [← hd0] at ha0
  set d0 := d.coeffs.headD FBall.zero with hd0def
  -- per-term bounds
  have hterm : ∀ j, j < len → ‖a j * (s : ℂ) ^ j‖ ≤
      ((ceilDiv (((d.coeffs.getD j FBall.zero).l1 + (d.coeffs.getD j FBall.zero).rad) * d.h ^ j) (S ^ j) : ℕ) : ℝ) / S := by
    intro j _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hn := norm_le_l1_add hS (ha j)
    have hp : |s| ^ j ≤ ((d.h : ℝ) / S) ^ j := pow_le_pow_left₀ (abs_nonneg _) hs j
    have hSj : 0 < S ^ j := pow_pos hS j
    have hc := ceilDiv_ge (((d.coeffs.getD j FBall.zero).l1 + (d.coeffs.getD j FBall.zero).rad) * d.h ^ j) hSj
    push_cast at hc
    calc ‖a j‖ * |s| ^ j ≤ ((((d.coeffs.getD j FBall.zero).l1 + (d.coeffs.getD j FBall.zero).rad : ℕ) : ℝ) / S) *
          (((d.h : ℝ) / S) ^ j) := mul_le_mul hn hp (by positivity) (by positivity)
      _ = ((((d.coeffs.getD j FBall.zero).l1 + (d.coeffs.getD j FBall.zero).rad : ℕ) : ℝ) * (d.h : ℝ) ^ j /
            (S : ℝ) ^ j) / S := by
        rw [div_pow]
        first | (field_simp; done) | (field_simp; ring)
      _ ≤ _ := by push_cast; gcongr
  have hsup : d.sup S = ((ceilDiv (((d.coeffs.getD 0 FBall.zero).l1 + (d.coeffs.getD 0 FBall.zero).rad) * d.h ^ 0) (S ^ 0))) +
      (∑ j ∈ Finset.range len', ceilDiv (((d.coeffs.getD (j + 1) FBall.zero).l1 +
        (d.coeffs.getD (j + 1) FBall.zero).rad) * d.h ^ (j + 1)) (S ^ (j + 1)) + d.rem) := by
    have hl'' : d.coeffs.length = len' + 1 := by rw [← hlen, hl']
    simp only [TModel.sup, sum_list_range, hl'']
    rw [Finset.sum_range_succ']
    ring
  have ht0 : ceilDiv (((d.coeffs.getD 0 FBall.zero).l1 + (d.coeffs.getD 0 FBall.zero).rad) * d.h ^ 0) (S ^ 0) =
      d0.l1 + d0.rad := by
    rw [← hd0]; simp [ceilDiv]
  rw [ht0] at hsup
  -- decompose the sum
  have hsum : ∑ j ∈ Finset.range len, a j * (s : ℂ) ^ j =
      a 0 + ∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1) := by
    rw [hl', Finset.sum_range_succ']; simp [add_comm]
  have htail : ‖∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1)‖ ≤
      (∑ j ∈ Finset.range len', ((ceilDiv (((d.coeffs.getD (j + 1) FBall.zero).l1 +
        (d.coeffs.getD (j + 1) FBall.zero).rad) * d.h ^ (j + 1)) (S ^ (j + 1)) : ℕ) : ℝ) / S) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact hterm (j + 1) (by rw [hl']; have := Finset.mem_range.1 hj; omega)
  have h0 : ‖a 0‖ ≥ ((max d0.re.natAbs d0.im.natAbs : ℕ) : ℝ) / S - (d0.rad : ℝ) / S := by
    have h1 := FBall.le_norm_cen hS d0
    have h2 : ‖a 0 - d0.cen S‖ ≤ (d0.rad : ℝ) / S := ha0
    have h3 : ‖d0.cen S‖ ≤ ‖a 0‖ + ‖a 0 - d0.cen S‖ := by
      have := norm_sub_le (a 0) (a 0 - d0.cen S)
      simpa using this
    have : ((FBall.m d0 : ℕ) : ℝ) / S = ((max d0.re.natAbs d0.im.natAbs : ℕ) : ℝ) / S := rfl
    linarith
  have hDs : ‖D s‖ ≥ ‖a 0‖ - ‖∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1)‖ - (d.rem : ℝ) / S := by
    have herr := hb s hs
    have e : D s = (D s - ∑ j ∈ Finset.range len, a j * (s : ℂ) ^ j) +
        (a 0 + ∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1)) := by rw [← hsum]; ring
    have n1 := norm_add_le (D s - ∑ j ∈ Finset.range len, a j * (s : ℂ) ^ j)
        (a 0 + ∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1))
    have n2 : ‖a 0‖ ≤ ‖a 0 + ∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1)‖ +
        ‖∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1)‖ := by
      have := norm_sub_le (a 0 + ∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1))
        (∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1))
      simpa using this
    have n3 : ‖a 0 + ∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1)‖ ≤
        ‖D s‖ + ‖D s - ∑ j ∈ Finset.range len, a j * (s : ℂ) ^ j‖ := by
      have := norm_sub_le (D s) (D s - ∑ j ∈ Finset.range len, a j * (s : ℂ) ^ j)
      have e2 : D s - (D s - ∑ j ∈ Finset.range len, a j * (s : ℂ) ^ j) =
          a 0 + ∑ j ∈ Finset.range len', a (j + 1) * (s : ℂ) ^ (j + 1) := by rw [← hsum]; ring
      rwa [e2] at this
    linarith
  -- the natural-number expression is exact
  set T := ∑ j ∈ Finset.range len', ceilDiv (((d.coeffs.getD (j + 1) FBall.zero).l1 +
        (d.coeffs.getD (j + 1) FBall.zero).rad) * d.h ^ (j + 1)) (S ^ (j + 1)) with hT
  have hsup' : d.sup S - (d0.l1 + d0.rad) = T + d.rem := by omega
  rw [hsup'] at hpos ⊢
  have hle : d0.rad + (T + d.rem) < max d0.re.natAbs d0.im.natAbs := by omega
  have hcast : (((max d0.re.natAbs d0.im.natAbs) - d0.rad - (T + d.rem) : ℕ) : ℝ) =
      ((max d0.re.natAbs d0.im.natAbs : ℕ) : ℝ) - d0.rad - (T : ℝ) - d.rem := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have hTreal : (T : ℝ) / S = ∑ j ∈ Finset.range len', ((ceilDiv (((d.coeffs.getD (j + 1) FBall.zero).l1 +
        (d.coeffs.getD (j + 1) FBall.zero).rad) * d.h ^ (j + 1)) (S ^ (j + 1)) : ℕ) : ℝ) / S := by
    rw [hT]; push_cast; rw [Finset.sum_div]
  have hfin : ((max d0.re.natAbs d0.im.natAbs : ℕ) : ℝ) / S - (d0.rad : ℝ) / S - (T : ℝ) / S -
      (d.rem : ℝ) / S ≤ ‖D s‖ := by
    rw [hTreal]; linarith
  have e3 : (((max d0.re.natAbs d0.im.natAbs : ℕ) : ℝ) - d0.rad - (T : ℝ) - d.rem) / S =
      ((max d0.re.natAbs d0.im.natAbs : ℕ) : ℝ) / S - (d0.rad : ℝ) / S - (T : ℝ) / S - (d.rem : ℝ) / S := by
    ring
  rw [e3]; exact hfin


theorem foldl_step_good {good : TModel → Prop} {step : Option TModel → Option TModel}
    (hnone : step none = none) (hstep : ∀ y y', good y → step (some y) = some y' → good y') :
    ∀ (L : List ℕ) (y0 y : TModel), good y0 →
      L.foldl (fun acc _ => step acc) (some y0) = some y → good y := by
  have hn : ∀ L : List ℕ, L.foldl (fun acc _ => step acc) none = none := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.foldl_cons, hnone]; exact ih
  intro L
  induction L with
  | nil =>
    intro y0 y hg h
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h; exact hg
  | cons a L ih =>
    intro y0 y hg h
    simp only [List.foldl_cons] at h
    rcases hs : step (some y0) with _ | y1
    · rw [hs, hn] at h; simp at h
    · rw [hs] at h
      exact ih y1 y (hstep y0 y1 hg hs) h

theorem pointwise_root {f f' : ℂ → ℂ} (hd : ∀ y, HasDerivAt f (f' y) y) {c₀ D : ℂ}
    {S rsup dlow wsup ρ : ℕ} (hS : 0 < S) (hdl : 0 < dlow) (hq : wsup < S)
    (hρ : ceilDiv (rsup * S) dlow + ceilDiv (wsup * ρ) S ≤ ρ)
    (hf0 : ‖f c₀‖ ≤ (rsup : ℝ) / S) (hD : (dlow : ℝ) / S ≤ ‖D‖)
    (hder : ∀ η : ℂ, ‖η - c₀‖ ≤ (ρ : ℝ) / S → ‖1 - f' η / D‖ ≤ (wsup : ℝ) / S) :
    ∃ r : ℂ, ‖r - c₀‖ ≤ (ρ : ℝ) / S ∧ f r = 0 ∧
      (∀ y : ℂ, ‖y - c₀‖ ≤ (ρ : ℝ) / S → f y = 0 → y = r) ∧
      ∀ y : ℂ, ‖y - c₀‖ ≤ (ρ : ℝ) / S → ‖y - r‖ ≤ ‖f y‖ * ((S : ℝ) / dlow / (1 - (wsup : ℝ) / S)) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hdl' : (0 : ℝ) < dlow := by exact_mod_cast hdl
  have hq1 : (wsup : ℝ) / S < 1 := by rw [div_lt_one hS']; exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ (wsup : ℝ) / S := by positivity
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hD
  have hD0 : D ≠ 0 := norm_pos_iff.1 hDpos
  have hmap : ‖f c₀ / D‖ + (wsup : ℝ) / S * ((ρ : ℝ) / S) ≤ (ρ : ℝ) / S := by
    rw [norm_div]
    have h1 : ‖f c₀‖ / ‖D‖ ≤ (rsup : ℝ) / S / ((dlow : ℝ) / S) := by
      apply div_le_div₀ (by positivity) hf0 (by positivity) hD
    have h2 : (rsup : ℝ) / S / ((dlow : ℝ) / S) = (rsup : ℝ) * S / dlow / S := by
      field_simp
    have hc1 := ceilDiv_ge (rsup * S) hdl
    have hc2 := ceilDiv_ge (wsup * ρ) hS
    push_cast at hc1 hc2
    have h3 : (wsup : ℝ) / S * ((ρ : ℝ) / S) = ((wsup : ℝ) * ρ / S) / S := by field_simp
    have hρ' : (((ceilDiv (rsup * S) dlow + ceilDiv (wsup * ρ) S : ℕ)) : ℝ) ≤ ρ := by exact_mod_cast hρ
    push_cast at hρ'
    have h4 : (rsup : ℝ) * S / dlow / S ≤ (ceilDiv (rsup * S) dlow : ℝ) / S := by gcongr
    have h5 : ((wsup : ℝ) * ρ / S) / S ≤ (ceilDiv (wsup * ρ) S : ℝ) / S := by gcongr
    have h6 : ((ceilDiv (rsup * S) dlow : ℝ) + (ceilDiv (wsup * ρ) S : ℝ)) / S ≤ (ρ : ℝ) / S := by gcongr
    rw [add_div] at h6
    linarith
  obtain ⟨r, hr, hfr, huniq, -, herr⟩ := contraction_disc (f := f) (f' := f') hd (c₀ := c₀) (d := D)
    (R := (ρ : ℝ) / S) (q := (wsup : ℝ) / S) hD0 (by positivity) hq0 hq1
    (fun η hη => hder η (by rwa [Metric.mem_closedBall, dist_eq_norm] at hη)) hmap
  refine ⟨r, by rwa [Metric.mem_closedBall, dist_eq_norm] at hr, hfr, ?_, ?_⟩
  · intro y hy hfy
    exact huniq y (by rwa [Metric.mem_closedBall, dist_eq_norm]) hfy
  · intro y hy
    have := herr y (by rwa [Metric.mem_closedBall, dist_eq_norm])
    refine this.trans ?_
    have h1q : 0 < 1 - (wsup : ℝ) / S := by linarith
    rw [norm_div]
    have : ‖f y‖ / ‖D‖ ≤ ‖f y‖ * ((S : ℝ) / dlow) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [inv_le_comm₀ hDpos (by positivity)]
      have : ((S : ℝ) / dlow)⁻¹ = (dlow : ℝ) / S := by rw [inv_div]
      rw [this]; exact hD
    calc ‖f y‖ / ‖D‖ / (1 - (wsup : ℝ) / S) ≤ ‖f y‖ * ((S : ℝ) / dlow) / (1 - (wsup : ℝ) / S) := by gcongr
      _ = _ := by ring


set_option maxHeartbeats 4000000 in
theorem solveRoot?_sound' (hS : 0 < S) {n : ℕ} {st : Settings} {P : CurvePoly n}
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {known : TModel}
    {z : ℝ → ℂ} (hz : known.Contains S z) {start : FBall} {Y : TModel}
    (h : solveRoot? S st P xs known start = some Y) :
    ∃ y : ℝ → ℂ, Y.Contains S y ∧
      ∀ s : ℝ, |s| ≤ (known.h : ℝ) / S → P.eval x (z s) (y s) = 0 ∧ start.Contains S (y s) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold solveRoot? at h
  dsimp only at h
  obtain ⟨y, hyf, h⟩ := Option.bind_eq_some_iff.1 h
  -- the Newton iterate is a model of some function
  have hgood : y.h = known.h ∧ ∃ f, y.Contains S f := by
    refine foldl_step_good (good := fun y => y.h = known.h ∧ ∃ f, y.Contains S f)
      (step := fun (y : Option TModel) => y.bind fun y =>
        (((P.pder .y).evalTM S xs known y).inv? S).map fun di =>
          TModel.sub y (TModel.mul S (P.evalTM S xs known y) di)) (by simp) ?_
      (List.range st.newtonIters) (TModel.const known.h start) y ⟨rfl, fun _ => start.cen S, ?_⟩ hyf
    · intro y1 y2 ⟨hh, f, hf⟩ hst
      simp only [Option.bind] at hst
      rcases hi : ((P.pder .y).evalTM S xs known y1).inv? S with _ | di
      · rw [hi] at hst; simp at hst
      · rw [hi] at hst
        simp only [Option.map_some, Option.some.injEq] at hst
        subst hst
        have hdev := CurvePoly.evalTM_sound hS (P.pder .y) hxs hz hf
        obtain ⟨hnz, hdi, hdih⟩ := TModel.inv?_sound' hS hdev hi
        have hP := CurvePoly.evalTM_sound hS P hxs hz hf
        have hm := TModel.mul_sound' hS hP hdi
        refine ⟨?_, fun s => f s + -(P.eval x (z s) (f s) * ((P.pder .y).eval x (z s) (f s))⁻¹), ?_⟩
        · show min y1.h (min (P.evalTM S xs known y1).h di.h) = known.h
          rw [hdih, CurvePoly.evalTM_h P xs known y1 hh, CurvePoly.evalTM_h (P.pder .y) xs known y1 hh, hh]
          simp
        · exact TModel.add_sound' hS hf (TModel.neg_sound hS hm)
    · exact TModel.const_sound hS (FBall.contains_cen hS start)
  obtain ⟨hyh, yt, hyt⟩ := hgood
  split_ifs at h with hdl
  generalize hdi : TModel.inv? S ((P.pder .y).evalTM S xs known y) = o at h
  cases o with
  | none => simp at h
  | some di =>
    dsimp only at h
    split_ifs at h with hchk
    obtain rfl := Option.some.inj h
    set d := (P.pder .y).evalTM S xs known y with hd
    set r := P.evalTM S xs known y with hr
    set dlowN : ℕ := max (d.coeffs.headD FBall.zero).re.natAbs (d.coeffs.headD FBall.zero).im.natAbs -
      (d.coeffs.headD FBall.zero).rad - (d.sup S - ((d.coeffs.headD FBall.zero).l1 +
        (d.coeffs.headD FBall.zero).rad)) with hdlowN
    set ρ : ℕ := ceilDiv (2 * r.sup S * S) dlowN with hρ
    set yw : TModel := { y with rem := y.rem + ρ } with hyw
    obtain ⟨hc1, hq, hst⟩ := hchk
    have hrh : r.h = known.h := CurvePoly.evalTM_h P xs known y hyh
    have hdh : d.h = known.h := CurvePoly.evalTM_h (P.pder .y) xs known y hyh
    have hywh : yw.h = known.h := hyh
    set Dy := (P.pder .y).evalTM S xs known yw with hDy
    set W := TModel.sub (TModel.const known.h (FBall.one S)) (TModel.mul S Dy di) with hW
    set Q := TModel.sub yw (TModel.const known.h ⟨start.re, start.im, 0⟩) with hQdef
    have hr_ct : r.Contains S (fun s => P.eval x (z s) (yt s)) := CurvePoly.evalTM_sound hS P hxs hz hyt
    have hd_ct : d.Contains S (fun s => (P.pder .y).eval x (z s) (yt s)) :=
      CurvePoly.evalTM_sound hS (P.pder .y) hxs hz hyt
    obtain ⟨hnz, hdiC, hdih⟩ := TModel.inv?_sound' hS hd_ct hdi
    have hdl' : 0 < dlowN := Nat.pos_of_ne_zero hdl
    -- the bound on the residual
    have hrmod : ∀ s : ℝ, |s| ≤ (known.h : ℝ) / S →
        ‖P.eval x (z s) (yt s)‖ ≤ ((r.sup S : ℕ) : ℝ) / S := by
      intro s hs
      have hrp := hr_ct
      rw [TModel.contains_iff_pad] at hrp
      obtain ⟨_, ar, har, _, hbr⟩ := hrp
      have := TModel.norm_le_sup_aux hS r ar har (fun s => P.eval x (z s) (yt s)) s r.h
        (by rw [hrh]; exact hs) (hbr s (by rw [hrh]; exact hs))
      have e : ({ r with h := r.h } : TModel) = r := rfl
      rw [e] at this
      exact this
    have hDlow : ∀ s : ℝ, |s| ≤ (known.h : ℝ) / S →
        (dlowN : ℝ) / S ≤ ‖(P.pder .y).eval x (z s) (yt s)‖ := by
      intro s hs
      exact TModel.norm_ge_dlow hS hd_ct hdl (by rw [hdh]; exact hs)
    -- shifted candidates
    have hshift : ∀ δ : ℂ, ‖δ‖ ≤ (ρ : ℝ) / S → yw.Contains S (fun s' => yt s' + δ) := by
      intro δ hδ
      refine TModel.widen_sound hS hyt ρ (hyt.1.add continuousOn_const) (fun s hs => ?_)
      simpa using hδ
    have hwC : ∀ δ : ℂ, ‖δ‖ ≤ (ρ : ℝ) / S →
        W.Contains S
          (fun s' => 1 - (P.pder .y).eval x (z s') (yt s' + δ) * ((P.pder .y).eval x (z s') (yt s'))⁻¹) := by
      intro δ hδ
      have hDyC := CurvePoly.evalTM_sound hS (P.pder .y) hxs hz (hshift δ hδ)
      have hm := TModel.mul_sound' hS hDyC hdiC
      have hone := TModel.const_sound hS (FBall.one_sound hS) (h := known.h)
      have := TModel.add_sound' hS hone (TModel.neg_sound hS hm)
      simp only [← sub_eq_add_neg] at this
      exact this
    have hwh : W.h = known.h := by
      show min known.h (min ((P.pder .y).evalTM S xs known yw).h di.h) = known.h
      rw [CurvePoly.evalTM_h (P.pder .y) xs known yw hywh, hdih, hdh]
      simp
    have hwmod : ∀ δ : ℂ, ‖δ‖ ≤ (ρ : ℝ) / S → ∀ s : ℝ, |s| ≤ (known.h : ℝ) / S →
        ‖1 - (P.pder .y).eval x (z s) (yt s + δ) / (P.pder .y).eval x (z s) (yt s)‖ ≤
          ((W.sup S : ℕ) : ℝ) / S := by
      intro δ hδ s hs
      have hwp := hwC δ hδ
      rw [TModel.contains_iff_pad] at hwp
      obtain ⟨_, aw, haw, _, hbw⟩ := hwp
      have := TModel.norm_le_sup_aux hS W aw haw
        (fun s' => 1 - (P.pder .y).eval x (z s') (yt s' + δ) * ((P.pder .y).eval x (z s') (yt s'))⁻¹)
        s W.h (by rw [hwh]; exact hs) (hbw s (by rw [hwh]; exact hs))
      have e : ({ W with h := W.h } : TModel) = W := rfl
      rw [e] at this
      rw [div_eq_mul_inv]
      exact this
    have hstartC : ∀ δ : ℂ, ‖δ‖ ≤ (ρ : ℝ) / S → ∀ s : ℝ, |s| ≤ (known.h : ℝ) / S →
        start.Contains S (yt s + δ) := by
      intro δ hδ s hs
      have hQ : Q.Contains S (fun s' => (yt s' + δ) - start.cen S) := by
        have := TModel.add_sound' hS (hshift δ hδ)
          (TModel.neg_sound hS (TModel.const_sound hS (FBall.contains_cen hS (⟨start.re, start.im, 0⟩ : FBall))
            (h := known.h)))
        simp only [← sub_eq_add_neg] at this
        exact this
      have hQh : Q.h = known.h := by
        show min yw.h known.h = known.h
        rw [hywh, min_self]
      have hQp := hQ
      rw [TModel.contains_iff_pad] at hQp
      obtain ⟨_, aq, haq, _, hbq⟩ := hQp
      have := TModel.norm_le_sup_aux hS Q aq haq (fun s' => (yt s' + δ) - start.cen S) s Q.h (by rw [hQh]; exact hs) (hbq s (by rw [hQh]; exact hs))
      have e : ({ Q with h := Q.h } : TModel) = Q := rfl
      rw [e] at this
      have hle : ((Q.sup S : ℕ) : ℝ) / S ≤ (start.rad : ℝ) / S := by
        have : ((Q.sup S : ℕ) : ℝ) ≤ start.rad := by exact_mod_cast hst
        gcongr
      unfold FBall.Contains
      exact this.trans hle
    -- pointwise roots
    have hpt : ∀ s : ℝ, ∃ rt : ℂ, |s| ≤ (known.h : ℝ) / S →
        (‖rt - yt s‖ ≤ (ρ : ℝ) / S ∧ P.eval x (z s) rt = 0 ∧
          (∀ y' : ℂ, ‖y' - yt s‖ ≤ (ρ : ℝ) / S → P.eval x (z s) y' = 0 → y' = rt) ∧
          ∀ y' : ℂ, ‖y' - yt s‖ ≤ (ρ : ℝ) / S → ‖y' - rt‖ ≤ ‖P.eval x (z s) y'‖ *
            ((S : ℝ) / dlowN / (1 - ((W.sup S : ℕ) : ℝ) / S))) := by
      intro s
      by_cases hs : |s| ≤ (known.h : ℝ) / S
      · obtain ⟨rt, h1, h2, h3, h4⟩ := pointwise_root (f := fun η => P.eval x (z s) η)
          (f' := fun η => (P.pder .y).eval x (z s) η)
          (fun η => CurvePoly.hasDerivAt_eval_y P x (z s) η) (c₀ := yt s)
          (D := (P.pder .y).eval x (z s) (yt s)) hS hdl' hq hc1 (hrmod s hs) (hDlow s hs)
          (fun η hη => by
            have := hwmod (η - yt s) (by simpa using hη) s hs
            rwa [show yt s + (η - yt s) = η by ring] at this)
        exact ⟨rt, fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨0, fun h' => absurd h' hs⟩
    choose rtf hk using hpt
    refine ⟨rtf, ?_, fun s hs => ⟨(hk s hs).2.1, ?_⟩⟩
    · have hKc : y.h = known.h := hyh
      have hcont : ContinuousOn rtf (Set.Icc (-(known.h : ℝ) / S) ((known.h : ℝ) / S)) := by
        intro s₀ hs₀
        have hs₀' := abs_le_of_mem_Icc hs₀
        have hz_cont : ContinuousWithinAt z (Set.Icc (-(known.h : ℝ) / S) ((known.h : ℝ) / S)) s₀ :=
          hz.1 s₀ hs₀
        have hyt_cont : ContinuousWithinAt yt (Set.Icc (-(known.h : ℝ) / S) ((known.h : ℝ) / S)) s₀ := by
          have := hyt.1 s₀ (by rw [hKc]; exact hs₀)
          rwa [hKc] at this
        set C : ℝ := (S : ℝ) / dlowN / (1 - ((W.sup S : ℕ) : ℝ) / S) with hC
        have hyhat_c : ContinuousWithinAt (fun s => rtf s₀ + (yt s - yt s₀))
            (Set.Icc (-(known.h : ℝ) / S) ((known.h : ℝ) / S)) s₀ :=
          continuousWithinAt_const.add (hyt_cont.sub continuousWithinAt_const)
        have hF : ContinuousWithinAt (fun s => P.eval x (z s) (rtf s₀ + (yt s - yt s₀)))
            (Set.Icc (-(known.h : ℝ) / S) ((known.h : ℝ) / S)) s₀ := by
          have hpair : ContinuousWithinAt (fun s => (z s, rtf s₀ + (yt s - yt s₀)))
              (Set.Icc (-(known.h : ℝ) / S) ((known.h : ℝ) / S)) s₀ := by
            first | exact hz_cont.prodMk hyhat_c | exact hz_cont.prod hyhat_c
          exact ContinuousAt.comp_continuousWithinAt
            (g := fun p : ℂ × ℂ => P.eval x p.1 p.2)
            (f := fun s => (z s, rtf s₀ + (yt s - yt s₀)))
            ((P.continuous_eval x).continuousAt) hpair
        have hz0 : P.eval x (z s₀) (rtf s₀) = 0 := (hk s₀ hs₀').2.1
        have hg : ContinuousWithinAt (fun s => ‖P.eval x (z s) (rtf s₀ + (yt s - yt s₀))‖ * C +
            ‖yt s - yt s₀‖) (Set.Icc (-(known.h : ℝ) / S) ((known.h : ℝ) / S)) s₀ :=
          (hF.norm.mul_const C).add (hyt_cont.sub continuousWithinAt_const).norm
        have hg' : Filter.Tendsto (fun s => ‖P.eval x (z s) (rtf s₀ + (yt s - yt s₀))‖ * C + ‖yt s - yt s₀‖)
            (nhdsWithin s₀ (Set.Icc (-(known.h : ℝ) / S) ((known.h : ℝ) / S))) (nhds 0) := by
          have := hg
          rw [ContinuousWithinAt] at this
          simpa [hz0] using this
        rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun s => dist_nonneg) ?_ hg'
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' := abs_le_of_mem_Icc hs
        have hball : ‖(rtf s₀ + (yt s - yt s₀)) - yt s‖ ≤ (ρ : ℝ) / S := by
          have : (rtf s₀ + (yt s - yt s₀)) - yt s = rtf s₀ - yt s₀ := by ring
          rw [this]; exact (hk s₀ hs₀').1
        have herr := (hk s hs').2.2.2 (rtf s₀ + (yt s - yt s₀)) hball
        rw [dist_eq_norm]
        have e : rtf s - rtf s₀ = (rtf s - (rtf s₀ + (yt s - yt s₀))) + (yt s - yt s₀) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_sub_rev] at herr
        linarith
      exact TModel.widen_sound hS hyt ρ (by rw [hKc]; exact hcont)
        (fun s hs => (hk s (by rw [hKc] at hs; exact hs)).1)
    · have := hstartC (rtf s - yt s) (by simpa using (hk s hs).1) s hs
      rwa [show yt s + (rtf s - yt s) = rtf s by ring] at this

end TMRoot

/-- T17: `solveRoot? … = some Y` gives, for every `x` in the box, `Y.Contains` the unique root of
`P(known(s), ·)` in the start disc, as a function of `s`: the root lies in the start disc for every `s`
(the check `solveRoot?` makes), so with the cover's uniqueness in that disc it is the lifted root. -/
theorem solveRoot?_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {st : Settings} {P : CurvePoly n}
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {known : TModel}
    {z : ℝ → ℂ} (hz : known.Contains S z) {start : FBall} {Y : TModel}
    (h : solveRoot? S st P xs known start = some Y) :
    ∃ y : ℝ → ℂ, Y.Contains S y ∧
      ∀ s : ℝ, |s| ≤ known.h / S → P.eval x (z s) (y s) = 0 ∧ start.Contains S (y s) :=
  solveRoot?_sound' hS hxs hz h

/-! ## The leg integral along tube pieces (D064) -/

/-- The integrand of a differential on one piece, as a model in the parameter offset `s`. -/
def integrandTM {n : ℕ} (S : ℕ) (d : ClosedFormDifferential) (Z Fp F : TModel) (v : TModel) :
    Option TModel :=
  match d with
  | .phase => some (TModel.mul S F v)
  | .phaseDerivative => some (TModel.mul S Fp v)
  | .phaseDerivativeMoment k => some (TModel.mul S (TModel.pow S Z k) (TModel.mul S Fp v))
  | .logarithmicPhaseDerivative => (F.inv? S).map fun Fi => TModel.mul S Fp (TModel.mul S Fi v)

/-- `∫_{-h}^{h}` of a model, anchored so that the primitive equals `cStart` at `s = -h`. -/
def anchoredIntegral (S : ℕ) (A : TModel) (cStart : FBall) : TModel :=
  let i0 := TModel.integrate S A FBall.zero
  let atStart := TModel.evalBall S i0 ⟨-(A.h : Int), 0, 0⟩
  TModel.integrate S A (FBall.sub cStart atStart)

-- `pieceIntegral?` (integrated over a ceil-widened interval, wrong anchor: unsound) and its caller
-- `legIntegralEnclosure?` were deleted (pw-assemble-4, 6 Dec); the corrected versions are
-- `pieceIntegral2?` and `legIntegralEnclosure?` in `Eval/RoutePiece.lean`.

/-! ## Soundness of the leg-integral building blocks -/

section TMAlg5
variable {S : ℕ}

theorem TModel.congr_on {T : TModel} {f g : ℝ → ℂ} (hf : T.Contains S f)
    (h : ∀ s : ℝ, |s| ≤ (T.h : ℝ) / S → f s = g s) : T.Contains S g := by
  obtain ⟨hc, a, ha, hb⟩ := hf
  refine ⟨hc.congr (fun s hs => (h s (abs_le_of_mem_Icc hs)).symm), a, ha, fun s hs => ?_⟩
  rw [← h s hs]; exact hb s hs

theorem CurveFun.evalTM?_sound (hS : 0 < S) {n : ℕ} (R : CurveFun n) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {Zm Ym : TModel} {z y : ℝ → ℂ}
    (hz : Zm.Contains S z) (hy : Ym.Contains S y) {T : TModel}
    (h : R.evalTM? S xs Zm Ym = some T) :
    (∀ s : ℝ, |s| ≤ ((R.den.evalTM S xs Zm Ym).h : ℝ) / S → R.den.eval x (z s) (y s) ≠ 0) ∧
      T.Contains S (fun s => R.value x (z s) (y s)) := by
  unfold CurveFun.evalTM? at h
  rcases hi : (R.den.evalTM S xs Zm Ym).inv? S with _ | I
  · rw [hi] at h; simp at h
  · rw [hi] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hnz, hI⟩ := TModel.inv?_sound hS (CurvePoly.evalTM_sound hS R.den hxs hz hy) hi
    refine ⟨hnz, ?_⟩
    have := TModel.mul_sound' hS (CurvePoly.evalTM_sound hS R.num hxs hz hy) hI
    convert this using 2 with s
    simp [CurveFun.value, div_eq_mul_inv]

theorem anchoredIntegral_sound (hS : 0 < S) {A : TModel} {f : ℝ → ℂ} (hf : A.Contains S f)
    {cStart : FBall} {c : ℂ} (hc : cStart.Contains S c) :
    (anchoredIntegral S A cStart).Contains S
      (fun s => c + ∫ u in (-(A.h : ℝ) / S)..s, f u) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold anchoredIntegral
  dsimp only
  have hi0 := TModel.integrate_sound hS hf (FBall.zero_sound S)
  have hs0 : |(-(A.h : ℝ) / S)| ≤ (A.h : ℝ) / S := by
    rw [abs_div, abs_neg, abs_of_pos hS', Nat.abs_cast]
  have hsb : (⟨-(A.h : Int), 0, 0⟩ : FBall).Contains S ((-(A.h : ℝ) / S : ℝ) : ℂ) := by
    have e : ((-(A.h : ℝ) / S : ℝ) : ℂ) - FBall.cen S ⟨-(A.h : Int), 0, 0⟩ = 0 := by
      apply Complex.ext <;> simp [FBall.cen] <;> ring_nf
    unfold FBall.Contains
    rw [e]; simp
  have hh : (TModel.integrate S A FBall.zero).h = A.h := rfl
  have hev := TModel.evalBall_sound hS hi0 hsb hs0
  have hsub := FBall.sub_sound hc hev
  have hfin := TModel.integrate_sound hS hf hsub
  refine TModel.congr_on hfin (fun s hs => ?_)
  have hs' : |s| ≤ (A.h : ℝ) / S := hs
  have hI : ∀ t : ℝ, |t| ≤ (A.h : ℝ) / S → IntervalIntegrable f MeasureTheory.volume 0 t := by
    intro t ht
    apply ContinuousOn.intervalIntegrable
    refine hf.1.mono ?_
    intro u hu
    rw [Set.mem_uIcc] at hu
    rw [abs_le] at ht
    have e : -(A.h : ℝ) / S = -((A.h : ℝ) / S) := by ring
    rw [Set.mem_Icc, e]
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
  have key := intervalIntegral.integral_interval_sub_left (hI s hs') (hI _ hs0)
  rw [← key]
  ring


/-- The integrand of a differential at the values `(z, F', F, v)` of the models. -/
noncomputable def integrandVal (d : ClosedFormDifferential) (z fp f v : ℂ) : ℂ :=
  match d with
  | .phase => f * v
  | .phaseDerivative => fp * v
  | .phaseDerivativeMoment k => z ^ k * (fp * v)
  | .logarithmicPhaseDerivative => fp * (f⁻¹ * v)

theorem integrandTM_sound (hS : 0 < S) {n : ℕ} {d : ClosedFormDifferential} {Z Fp F v : TModel}
    {zf fpf ff vf : ℝ → ℂ} (hZ : Z.Contains S zf) (hFp : Fp.Contains S fpf) (hF : F.Contains S ff)
    (hv : v.Contains S vf) {T : TModel} (h : integrandTM (n := n) S d Z Fp F v = some T) :
    (d = ClosedFormDifferential.logarithmicPhaseDerivative →
      ∀ s : ℝ, |s| ≤ (F.h : ℝ) / S → ff s ≠ 0) ∧
    T.Contains S (fun s => integrandVal d (zf s) (fpf s) (ff s) (vf s)) := by
  cases d with
  | phase =>
    simp only [integrandTM, Option.some.injEq] at h
    subst h
    exact ⟨(fun h' => by cases h'), TModel.mul_sound' hS hF hv⟩
  | phaseDerivative =>
    simp only [integrandTM, Option.some.injEq] at h
    subst h
    exact ⟨(fun h' => by cases h'), TModel.mul_sound' hS hFp hv⟩
  | phaseDerivativeMoment k =>
    simp only [integrandTM, Option.some.injEq] at h
    subst h
    exact ⟨(fun h' => by cases h'), TModel.mul_sound' hS (TModel.pow_sound' hS hZ k)
      (TModel.mul_sound' hS hFp hv)⟩
  | logarithmicPhaseDerivative =>
    simp only [integrandTM] at h
    rcases hi : F.inv? S with _ | Fi
    · rw [hi] at h; simp at h
    · rw [hi] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hnz, hI⟩ := TModel.inv?_sound hS hF hi
      exact ⟨fun _ => hnz, TModel.mul_sound' hS hFp (TModel.mul_sound' hS hI hv)⟩

end TMAlg5

end CatalanCore.Uniform.Decay.Machine
