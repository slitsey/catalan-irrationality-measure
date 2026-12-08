module

public import CatalanCore.Uniform.Measure.Coefficient
public import CatalanCore.Uniform.Measure.Window
public import CatalanCore.Zeta5.Frames.Normalizer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace CatalanCore.Uniform

open Filter Polynomial

noncomputable section

/-- Multiply each member by its positive rational inverse content. The
index, physical scale, admitted members and degree budget are retained. -/
def rescaleContentFamily (Fam : PolyFamily) (c : Fam.ι → ℚ) : PolyFamily :=
  { Fam with Q := fun n => C (c n) * Fam.Q n }

theorem rescaleContentFamily_evalQ (Fam : PolyFamily) (c : Fam.ι → ℚ)
    (n : Fam.ι) (x : ℚ) :
    (rescaleContentFamily Fam c).evalQ n x = c n * Fam.evalQ n x := by
  simp [rescaleContentFamily, PolyFamily.evalQ]

theorem rescaleContentFamily_evalR (Fam : PolyFamily) (c : Fam.ι → ℚ)
    (n : Fam.ι) (x : ℝ) :
    (rescaleContentFamily Fam c).evalR n x = (c n : ℝ) * Fam.evalR n x := by
  simp [rescaleContentFamily, PolyFamily.evalR]

/-- A positive rational coefficient clearer with a finite exponent gives
M01 content, decay and nonvanishing on one rescaled family. The content cap
becomes zero and the decay rate loses the cost of the rational multiplier.
A positive logarithmic counterterm of order N^d log N at this same degree
does not supply the finite exponent hypothesis. -/
theorem rescaleContentFamily_m01 (Fam : PolyFamily) (scale : Fam.ι → ℕ) (d : ℕ)
    (c : Fam.ι → ℚ) {Λ D ρ μ a b : ℝ}
    (hpos : ∀ n, Fam.Adm n → 0 < c n)
    (hdegree : ∀ n, Fam.Adm n → (Fam.Q n).natDegree ≤ Fam.deg n)
    (hint : ∀ n, Fam.Adm n → ∀ k, ∃ z : ℤ, c n * (Fam.Q n).coeff k = z)
    (hlog : ∀ ε > 0, ∃ R : ℕ, ∀ n, Fam.Adm n → R ≤ scale n →
      Real.log (c n : ℝ) ≤ (Λ + ε) * (scale n : ℝ) ^ d)
    (hdecay : HasScaledDecayD Fam scale d D ρ) (hnv : NVWindow Fam scale μ a b) :
    HasScaledContentD (rescaleContentFamily Fam c) scale d 0 ∧
      HasScaledDecayD (rescaleContentFamily Fam c) scale d (D - Λ) ρ ∧
      NVWindow (rescaleContentFamily Fam c) scale μ a b := by
  constructor
  · refine ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos, ?_, ?_⟩
    · intro n hn a b hb
      change ∃ z : ℤ, (b : ℚ) ^ Fam.deg n * (1 : ℕ) *
        ((rescaleContentFamily Fam c).Q n).eval ((a : ℚ) / b) = z
      apply integral_evaluation
      · change (C (c n) * Fam.Q n).natDegree ≤ Fam.deg n
        exact Polynomial.natDegree_mul_le.trans (by simpa using hdegree n hn)
      · refine ⟨Nat.one_pos, fun k ↦ ?_⟩
        simpa [rescaleContentFamily] using hint n hn k
      · exact hb
    · intro ε hε
      refine ⟨0, fun n _ _ ↦ ?_⟩
      simp only [Nat.cast_one, Real.log_one, zero_add]
      positivity
  constructor
  · intro ε hε
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨R₁, h₁⟩ := hlog (ε / 2) hhalf
    obtain ⟨R₂, h₂⟩ := hdecay (ε / 2) hhalf
    refine ⟨max R₁ R₂, fun n hn hR t ht ↦ ?_⟩
    have hc : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast hpos n hn
    have hsize : (c n : ℝ) ≤ Real.exp ((Λ + ε / 2) * (scale n : ℝ) ^ d) :=
      (Real.log_le_iff_le_exp hc).mp (h₁ n hn ((le_max_left _ _).trans hR))
    have ht' : |t| ≤ Real.exp (-(ρ + ε / 2) * (scale n : ℝ)) := by
      refine ht.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hraw := h₂ n hn ((le_max_right _ _).trans hR) t ht'
    change |(rescaleContentFamily Fam c).evalR n (Fam.const + t)| ≤ _
    rw [rescaleContentFamily_evalR Fam c n (Fam.const + t), abs_mul, abs_of_pos hc]
    calc
      _ ≤ Real.exp ((Λ + ε / 2) * (scale n : ℝ) ^ d) *
          Real.exp (-(D - ε / 2) * (scale n : ℝ) ^ d) :=
        mul_le_mul hsize hraw (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · filter_upwards [hnv] with q hq p hp
    obtain ⟨n, hn, ha, hb, hx⟩ := hq p hp
    refine ⟨n, hn, ha, hb, ?_⟩
    rw [rescaleContentFamily_evalQ Fam c n ((p : ℚ) / q)]
    exact mul_ne_zero (hpos n hn).ne' hx


/-- The rational inverse of the signed prime content on a finite window. -/
def signedContentMultiplier (W : Finset ℕ) (v : ℕ → ℤ) : ℚ :=
  ∏ p ∈ W, (p : ℚ) ^ (-v p)

theorem signedContentMultiplier_pos (W : Finset ℕ) (v : ℕ → ℤ)
    (hW : ∀ p ∈ W, Nat.Prime p) : 0 < signedContentMultiplier W v := by
  unfold signedContentMultiplier
  exact Finset.prod_pos fun p hp ↦ zpow_pos (by exact_mod_cast (hW p hp).pos) _

theorem log_signedContentMultiplier (W : Finset ℕ) (v : ℕ → ℤ)
    (hW : ∀ p ∈ W, Nat.Prime p) :
    Real.log (signedContentMultiplier W v : ℝ) = -(∑ p ∈ W, (v p : ℝ) * Real.log p) := by
  unfold signedContentMultiplier
  rw [Rat.cast_prod]
  simp only [Rat.cast_zpow, Rat.cast_natCast]
  rw [Real.log_prod (fun p hp ↦ zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hW p hp).ne_zero))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.log_zpow, Int.cast_neg, neg_mul]

theorem padicValRat_signedContentMultiplier (W : Finset ℕ) (v : ℕ → ℤ)
    (hW : ∀ p ∈ W, Nat.Prime p) (p : ℕ) [hp : Fact p.Prime] :
    padicValRat p (signedContentMultiplier W v) = if p ∈ W then -v p else 0 := by
  classical
  unfold signedContentMultiplier
  rw [Apery.padicValRat_finset_prod _ _ (fun q hq ↦
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hW q hq).ne_zero))]
  simp only [padicValRat.zpow]
  have hv (q : ℕ) (hq : q ∈ W) :
      padicValRat p (q : ℚ) = if q = p then 1 else 0 := by
    letI : Fact q.Prime := ⟨hW q hq⟩
    split_ifs with he
    · subst q
      exact padicValRat.self hp.out.one_lt
    · rw [padicValRat.of_nat, padicValNat_primes (Ne.symm he)]
      rfl
  rw [Finset.sum_congr rfl (fun q hq => by rw [hv q hq])]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

/-- Primewise lower bounds on a coefficient on the window, and
nonnegative valuations away from it, make the scaled coefficient integral. -/
theorem signedContentMultiplier_integral (W : Finset ℕ) (v : ℕ → ℤ) (x : ℚ)
    (hW : ∀ p ∈ W, Nat.Prime p)
    (hcoeff : ∀ p, p.Prime → x ≠ 0 →
      (if p ∈ W then v p else 0) ≤ padicValRat p x) :
    ∃ z : ℤ, signedContentMultiplier W v * x = z := by
  apply Apery.rat_int_of_VG
  intro p hp
  by_cases hx : x = 0
  · exact Or.inl (by simp [hx])
  right
  have hc := (signedContentMultiplier_pos W v hW).ne'
  rw [padicValRat.mul hc hx, padicValRat_signedContentMultiplier W v hW p]
  have h := hcoeff p hp.out hx
  by_cases hm : p ∈ W
  · rw [if_pos hm] at h ⊢
    have hh : 0 ≤ -v p + padicValRat p x := by omega
    exact_mod_cast hh
  · rw [if_neg hm, zero_add] at ⊢
    rw [if_neg hm] at h
    exact_mod_cast h

/-- On the legal progression the exact negative logarithm of the multiplier
is the signed valuation sum. This extracts the eventual bound at the master
formula's own power, including its logarithmic correction. -/
theorem signedContentLog_le_eventually (scale : ℕ → ℕ) (c : ℕ → ℚ)
    (e : ℕ) (A C : ℝ) (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (hlim : (C : EReal) ≤ liminf (fun n : ℕ ↦
      (((-Real.log (c n : ℝ) + A * (scale n : ℝ) ^ e * Real.log (scale n)) /
        (scale n : ℝ) ^ e : ℝ) : EReal)) atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (c n : ℝ) ≤ (-C + ε + A * Real.log (scale n)) * (scale n : ℝ) ^ e := by
  have hb : ((C - ε : ℝ) : EReal) < (C : EReal) :=
    EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
  filter_upwards [hscale, eventually_lt_of_lt_liminf (hb.trans_le hlim)] with n hn h
  rw [EReal.coe_lt_coe_iff] at h
  have hn' : (0 : ℝ) < (scale n : ℝ) ^ e := pow_pos (by exact_mod_cast hn) e
  have h' := (lt_div_iff₀ hn').mp h
  linarith only [h', show
    (-C + ε + A * Real.log (scale n)) * (scale n : ℝ) ^ e =
      A * (scale n : ℝ) ^ e * Real.log (scale n) - (C - ε) * (scale n : ℝ) ^ e by ring]

/-- A logarithmic term at a smaller power disappears at the higher
measure power. At equal powers a positive log term grows without a
constant bound and supplies no finite M01 cap by this estimate. -/
theorem signedContent_log_correction_lt_power {e d : ℕ} (hed : e < d)
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, A * x ^ e * Real.log x ≤ ε * x ^ d := by
  have hde : 0 < ((d - e : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hed
  have hA : 0 < |A| + 1 := by positivity
  have hlittle := (isLittleO_log_rpow_atTop hde).def (div_pos hε hA)
  filter_upwards [hlittle, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx₁
  have hpow : 0 ≤ x ^ (d - e) := pow_nonneg hx₀ _
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hlog, abs_of_nonneg hpow] at hx
  have ht : A * Real.log x ≤ ε * x ^ (d - e) := calc
    _ ≤ (|A| + 1) * Real.log x :=
      mul_le_mul_of_nonneg_right ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)) hlog
    _ ≤ (|A| + 1) * (ε / (|A| + 1) * x ^ (d - e)) :=
      mul_le_mul_of_nonneg_left hx hA.le
    _ = _ := by field_simp
  calc
    A * x ^ e * Real.log x = (A * Real.log x) * x ^ e := by ring
    _ ≤ (ε * x ^ (d - e)) * x ^ e := mul_le_mul_of_nonneg_right ht (pow_nonneg hx₀ _)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hed.le]

theorem signedContentLog_absorb {scale : ℕ → ℕ} (hscale : Tendsto scale atTop atTop)
    {c : ℕ → ℚ} {e d : ℕ} (hed : e < d) {A B : ℝ}
    (hbase : ∀ᶠ n : ℕ in atTop,
      Real.log (c n : ℝ) ≤ (B + A * Real.log (scale n)) * (scale n : ℝ) ^ e)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (c n : ℝ) ≤ ε * (scale n : ℝ) ^ d := by
  have hreal : Tendsto (fun n : ℕ ↦ (scale n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hscale
  have hl := hreal.eventually (eventually_ge_atTop (Real.exp 1))
  have hcorr := hreal.eventually (signedContent_log_correction_lt_power hed (A + |B|) hε)
  filter_upwards [hbase, hl, hcorr] with n hbase hn hcorr
  have hpos : 0 < (scale n : ℝ) := (Real.exp_pos 1).trans_le hn
  have hn₁ := (Real.le_log_iff_exp_le hpos).mpr hn
  have hB : B ≤ |B| * Real.log (scale n) := (le_abs_self B).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn₁ (abs_nonneg B))
  have hp : 0 ≤ (scale n : ℝ) ^ e := by positivity
  calc
    _ ≤ (B + A * Real.log (scale n)) * (scale n : ℝ) ^ e := hbase
    _ ≤ (|B| * Real.log (scale n) + A * Real.log (scale n)) * (scale n : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (add_le_add hB le_rfl) hp
    _ = (A + |B|) * (scale n : ℝ) ^ e * Real.log (scale n) := by ring
    _ ≤ _ := hcorr
end

end CatalanCore.Uniform
