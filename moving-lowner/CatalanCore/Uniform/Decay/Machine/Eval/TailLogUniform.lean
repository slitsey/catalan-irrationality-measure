module

public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireLog
public import CatalanCore.Uniform.Decay.Machine.Eval.TailWireRay

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative, E1: the x-uniform germ data of the computed `dF / F` check

`tailLogOfJet?` certifies `F ≠ 0` on the tail by `lowerBound?` of the germ `AΦ` of `Φ = -F`, with leading index
`i0 ≤ AΦ.q`. The same computed check gives, with constants `(p, m, K)` that depend ONLY on the check (not on the
parameter), for every function represented by `AΦ`:
`m ≤ ‖ρ^p Φ ρ‖` and `‖ρ^p Φ ρ - a‖ ≤ K ρ` on `(0, 1]` for some `a` (the leading coefficient), where
`p = AΦ.q - i0` is the pole order. -/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open CatalanCore.Uniform.Decay.Machine.Eval
open Filter Topology MeasureTheory
open CatalanCore.Uniform.Decay.Machine.Eval.LogLaurent

/-- The rate of convergence of `ρ^p f` to its leading coefficient. -/
theorem lowerBound?_rate {S : ℕ} (hS : 0 < S) {A : LogLaurent} {i0 : ℕ} {m : ℚ}
    (h : lowerBound? S A i0 = some m) (hi0q : i0 ≤ A.q) (hord : (i0 : ℤ) - (A.q : ℤ) + 1 ≤ A.ord) :
    ∃ K : ℚ, 0 ≤ K ∧ ∀ f : ℝ → ℂ, A.Represents S f → ∃ a : ℂ, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      ‖(ρ : ℂ) ^ (A.q - i0) * f ρ - a‖ ≤ (K : ℝ) * ρ := by
  have h' := h
  unfold lowerBound? at h'
  split_ifs at h' with hc
  obtain ⟨hlen1, hi0, hν, hz⟩ := hc
  refine ⟨max (∑ i ∈ Finset.Ico (i0 + 1) (A.ser 0).len, FBall.normUp S ((A.ser 0).get i) + A.rem) 0,
    le_max_right _ _, ?_⟩
  intro f hf
  obtain ⟨a, hEnc, hrem, -, hbd⟩ := hf
  refine ⟨a 0 i0, ?_⟩
  intro ρ hρ
  obtain ⟨hρ0, hρ1⟩ := hρ
  set n := (A.ser 0).len with hn
  have hEn := hEnc 0
  have hzero : ∀ i < i0, a 0 i = 0 := by
    intro i hi
    have hmem := List.all_eq_true.mp hz i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at hmem
    exact zero_ball_contains hmem.1 hmem.2.1 hmem.2.2 (hEn i (lt_trans hi hi0))
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  set P : ℂ := (ρ : ℂ) ^ (A.q - i0) with hP
  have hPz : P = (ρ : ℂ) ^ (((A.q - i0 : ℕ) : ℤ)) := by rw [hP, zpow_natCast]
  have hPn : ‖P‖ = ρ ^ (A.q - i0) := by rw [hP, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hE : A.evalAt a ρ = ∑ i ∈ Finset.range n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) := by
    unfold LogLaurent.evalAt
    rw [hlen1]; simp <;> rfl
  have hsplit : ∑ i ∈ Finset.range n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) =
      a 0 i0 * (ρ : ℂ) ^ ((i0 : ℤ) - (A.q : ℤ)) +
        ∑ i ∈ Finset.Ico (i0 + 1) n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hi0.le, Finset.sum_eq_sum_Ico_succ_bot hi0]
    have : ∑ i ∈ Finset.range i0, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i (Finset.mem_range.mp hi)]; simp
    rw [this, zero_add]
  -- `P ρ^{i - q} = ρ^{i - i0}`
  have hshift : ∀ i : ℕ, P * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) = (ρ : ℂ) ^ ((i : ℤ) - (i0 : ℤ)) := by
    intro i
    rw [hPz, ← zpow_add₀ hρc]
    congr 1
    push_cast [Nat.cast_sub hi0q]
    ring
  have hlead : P * (a 0 i0 * (ρ : ℂ) ^ ((i0 : ℤ) - (A.q : ℤ))) = a 0 i0 := by
    have := hshift i0
    rw [sub_self, zpow_zero] at this
    calc P * (a 0 i0 * (ρ : ℂ) ^ ((i0 : ℤ) - (A.q : ℤ))) =
        a 0 i0 * (P * (ρ : ℂ) ^ ((i0 : ℤ) - (A.q : ℤ))) := by ring
      _ = a 0 i0 := by rw [this, mul_one]
  have hrest : ‖P * ∑ i ∈ Finset.Ico (i0 + 1) n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))‖ ≤
      (∑ i ∈ Finset.Ico (i0 + 1) n, ((FBall.normUp S ((A.ser 0).get i) : ℚ) : ℝ)) * ρ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    have e1 : P * (a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ))) = a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (i0 : ℤ)) := by
      rw [← hshift i]; ring
    rw [e1, norm_mul, norm_czpow hρ0]
    have h1 := FBall.norm_le_normUp hS (hEn i hi2)
    have h2 : ρ ^ ((i : ℤ) - (i0 : ℤ)) ≤ ρ ^ (1 : ℤ) := zpow_mono_le hρ0 hρ1 (by omega)
    rw [zpow_one] at h2
    exact mul_le_mul h1 h2 (zpow_pos hρ0 _).le ((norm_nonneg _).trans h1)
  have hR := hbd ρ ⟨hρ0, hρ1⟩
  have hrem' : ‖P * (f ρ - A.evalAt a ρ)‖ ≤ (A.rem : ℝ) * ρ := by
    rw [norm_mul, hPn]
    have h3 : ρ ^ (A.q - i0) * ρ ^ A.ord ≤ ρ := by
      have hz1 : ρ ^ (A.q - i0) * ρ ^ A.ord = ρ ^ (((A.q - i0 : ℕ) : ℤ) + A.ord) := by
        rw [← zpow_natCast, ← zpow_add₀ hρ0.ne']
      rw [hz1]
      have : ρ ^ (((A.q - i0 : ℕ) : ℤ) + A.ord) ≤ ρ ^ (1 : ℤ) := zpow_mono_le hρ0 hρ1 (by
        push_cast [Nat.cast_sub hi0q]; omega)
      simpa using this
    calc ρ ^ (A.q - i0) * ‖f ρ - A.evalAt a ρ‖ ≤ ρ ^ (A.q - i0) * ((A.rem : ℝ) * ρ ^ A.ord) :=
          mul_le_mul_of_nonneg_left hR (pow_pos hρ0 _).le
      _ = (A.rem : ℝ) * (ρ ^ (A.q - i0) * ρ ^ A.ord) := by ring
      _ ≤ (A.rem : ℝ) * ρ := mul_le_mul_of_nonneg_left h3 (by exact_mod_cast hrem)
  have hid : P * f ρ - a 0 i0 = P * (f ρ - A.evalAt a ρ) +
      P * ∑ i ∈ Finset.Ico (i0 + 1) n, a 0 i * (ρ : ℂ) ^ ((i : ℤ) - (A.q : ℤ)) := by
    have := hlead
    rw [hE, hsplit]
    linear_combination this
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  have hK : ((∑ i ∈ Finset.Ico (i0 + 1) n, ((FBall.normUp S ((A.ser 0).get i) : ℚ) : ℝ)) + (A.rem : ℝ)) ≤
      ((max (∑ i ∈ Finset.Ico (i0 + 1) (A.ser 0).len, FBall.normUp S ((A.ser 0).get i) + A.rem) 0 : ℚ) : ℝ) := by
    have h5 : ((∑ i ∈ Finset.Ico (i0 + 1) n, FBall.normUp S ((A.ser 0).get i) + A.rem : ℚ) : ℝ) ≤
        ((max (∑ i ∈ Finset.Ico (i0 + 1) (A.ser 0).len, FBall.normUp S ((A.ser 0).get i) + A.rem) 0 : ℚ) : ℝ) :=
      by exact_mod_cast le_max_left _ _
    push_cast at h5 ⊢
    exact h5
  nlinarith [hrest, hrem', hK, hρ0]

theorem lowerBound?_pos {S : ℕ} {A : LogLaurent} {i0 : ℕ} {m : ℚ} (h : lowerBound? S A i0 = some m) :
    0 < m := by
  unfold lowerBound? at h
  split_ifs at h with hc
  dsimp only at h
  split_ifs at h with hm
  have h' := Option.some.inj h
  subst h'
  exact hm

/-- The adjoined primitive germ of `Φ = -F` of the log check. -/
def tailAPhi (S : ℕ) (J : TailJet) (f0 : FBall) : LogLaurent :=
  J.A1.primitive (J.A1.endConst S (FBall.neg f0))

/-- The uniform constants of the log check: from the computed result alone. -/
theorem tailLogOfJet_germ {S e : ℕ} (hS : 0 < S) {J : TailJet} {f0 B : FBall}
    (hB : tailLogOfJet? S e J f0 = some B) :
    0 ≤ J.A1.ord ∧ ∃ (p : ℕ) (m K : ℚ), 0 < m ∧ 0 ≤ K ∧ ∀ g : ℝ → ℂ, (tailAPhi S J f0).Represents S g →
      ∃ a : ℂ, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
        (m : ℝ) ≤ ‖(ρ : ℂ) ^ p * g ρ‖ ∧ ‖(ρ : ℂ) ^ p * g ρ - a‖ ≤ (K : ℝ) * ρ := by
  unfold tailLogOfJet? at hB
  obtain ⟨m, hm, hB⟩ := Option.bind_eq_some_iff.1 hB
  obtain ⟨AI, hAI, hB⟩ := Option.bind_eq_some_iff.1 hB
  dsimp only at hB
  split_ifs at hB with hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨hord1, hi0⟩, hordB⟩, hsimp⟩ := hcond
  refine ⟨hord1, ?_⟩
  have hAord : (tailAPhi S J f0).ord = J.A1.ord + 1 := rfl
  have hm' : lowerBound? S (tailAPhi S J f0) (leadIdx (tailAPhi S J f0)) = some m := hm
  have hpos : 0 < m := lowerBound?_pos hm'
  have hi0' : leadIdx (tailAPhi S J f0) ≤ (tailAPhi S J f0).q := hi0
  obtain ⟨K, hK0, hK⟩ := lowerBound?_rate hS hm' hi0' (by rw [hAord]; omega)
  refine ⟨(tailAPhi S J f0).q - leadIdx (tailAPhi S J f0), m, K, hpos, hK0, fun g hg => ?_⟩
  obtain ⟨a, ha⟩ := hK g hg
  refine ⟨a, fun ρ hρ => ⟨?_, ha ρ hρ⟩⟩
  have hlow := (lowerBound?_sound hS hg hm').2 ρ hρ
  have hρ0 := hρ.1
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hone : ρ ^ ((tailAPhi S J f0).q - leadIdx (tailAPhi S J f0)) *
      ρ ^ ((leadIdx (tailAPhi S J f0) : ℤ) - ((tailAPhi S J f0).q : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hρ0.ne']
    have : (((tailAPhi S J f0).q - leadIdx (tailAPhi S J f0) : ℕ) : ℤ) +
        ((leadIdx (tailAPhi S J f0) : ℤ) - ((tailAPhi S J f0).q : ℤ)) = 0 := by
      push_cast [Nat.cast_sub hi0']; ring
    rw [this, zpow_zero]
  calc (m : ℝ) = (m : ℝ) * (ρ ^ ((tailAPhi S J f0).q - leadIdx (tailAPhi S J f0)) *
        ρ ^ ((leadIdx (tailAPhi S J f0) : ℤ) - ((tailAPhi S J f0).q : ℤ))) := by rw [hone, mul_one]
    _ = ρ ^ ((tailAPhi S J f0).q - leadIdx (tailAPhi S J f0)) *
        ((m : ℝ) * ρ ^ ((leadIdx (tailAPhi S J f0) : ℤ) - ((tailAPhi S J f0).q : ℤ))) := by ring
    _ ≤ ρ ^ ((tailAPhi S J f0).q - leadIdx (tailAPhi S J f0)) * ‖g ρ‖ :=
      mul_le_mul_of_nonneg_left hlow (pow_pos hρ0 _).le

/-- E1: the x-uniform germ data of the computed `dF / F` check at a chord end. The constants `(p, m, K)` depend only
on the check; for every parameter `x` of the box and every lift `liftOf` whose junction values lie in `f1, f0`, the
phase satisfies `m ≤ ‖ρ^p F‖` and `‖ρ^p F - a‖ ≤ K ρ` on `(0, 1]` (`ρ` the chart radius, `a` the leading
coefficient, `p` the pole order `AΦ.q - leadIdx`). -/
theorem tailLogBall?_uniform_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) (l : LegSpec n) (tail : TubePiece)
    (zr tauS : FBall) (ch : EndChart n) (htd : TailData S ch l (b.toBalls S) tail zr tauS)
    (htube : krawczykDisc S f.poly (b.toBalls S) (l.pieceBall S (b.toBalls S) tail.t₀ tail.t₁) tail.disc = true)
    {f1 f0 B : FBall}
    (hB : tailLogBall? S st f (b.toBalls S) l ch tail zr tauS cert f1 f0 = some B) :
    ∃ (p : ℕ) (m K : ℚ), 0 < m ∧ 0 ≤ K ∧
      ∀ {x : Fin n → ℝ}, b.Mem x → ∀ {s : SheetLift}, TailWin S f x l tail s →
        f1.Contains S (s.value tail.t₁) →
        f0.Contains S (s.phase tail.t₁) →
        ∃ a : ℂ, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
          (m : ℝ) ≤ ‖(ρ : ℂ) ^ p * s.phase (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ)‖ ∧
          ‖(ρ : ℂ) ^ p * s.phase (tOf ch.e (1 - (tail.t₁ : ℝ)) ρ) - a‖ ≤
            (K : ℝ) * ρ := by
  unfold tailLogBall? at hB
  obtain ⟨J, hJ, hB⟩ := Option.bind_eq_some_iff.1 hB
  obtain ⟨hord1, p, m, K, hm, hK, hgerm⟩ := tailLogOfJet_germ hS hB
  refine ⟨p, m, K, hm, hK, fun {x} hx {s} hw hf1 hf0 => ?_⟩
  obtain ⟨hord2, he, hAV, hzd, hzA, hA1, hlc⟩ :=
    tailJet_sound_win hS f st b cert hx l tail zr tauS ch htd htube hw hJ hf1
  set te : ℝ := (tail.t₁ : ℝ) with hte
  set c : ℝ := 1 - te with hc
  have hc0 : 0 < c := by have := hw.ht1; linarith
  obtain ⟨hΦc, hΦd⟩ := lift_Φ he hc0 (by rw [hc]; ring) s (l.at x).velocity hw.hphc hw.hphd
  have hT1 : tOf ch.e c 1 = te := by simp [tOf, hc]
  have hf0' : (FBall.neg f0).Contains S ((fun ρ => -s.phase (tOf ch.e c ρ)) 1) := by
    simp only [hT1]; exact FBall.neg_sound hf0
  obtain ⟨a1, ha1⟩ := hA1
  have hprim := primitiveOf_of_hasDeriv hS ha1 hord1 hΦc hΦd hf0'
  have hAΦ := represents_primitive hS hprim hord1
  obtain ⟨a, ha⟩ := hgerm _ hAΦ
  refine ⟨-a, fun ρ hρ => ?_⟩
  obtain ⟨h1, h2⟩ := ha ρ hρ
  refine ⟨?_, ?_⟩
  · simpa [mul_neg, norm_neg] using h1
  · have : (ρ : ℂ) ^ p * s.phase (tOf ch.e c ρ) - -a = -((ρ : ℂ) ^ p * -s.phase (tOf ch.e c ρ) - a) := by ring
    rw [this, norm_neg]
    exact h2

/-- E1 at an end at infinity: the same uniform germ data of the computed `dF / F` check. -/
theorem tailLogRay_uniform_win {n S : ℕ} (hS : 0 < S) (f : CurveForm n) (st : Settings) (b : CertifiedParameters n)
    (cert : PrincipalCert n) (l : LegSpec n) (tail tailI : TubePiece)
    (zr tauS : FBall) (ch : EndChart n)
    (hh : rayHand S (b.toBalls S) ch.κ tail = some tailI)
    (htd : TailData S ch (LegSpec.rayChord (1 / tail.t₀)) (b.toBalls S) tailI zr tauS)
    (htube : krawczykDisc S (f.rayInverted l.start l.finish ch.κ).poly (b.toBalls S)
      ((LegSpec.rayChord (n := n) (1 / tail.t₀)).pieceBall S (b.toBalls S) tailI.t₀ tailI.t₁) tailI.disc = true)
    {f1 f0 B : FBall} {J : TailJet}
    (hJ : tailJetRay? S st f (b.toBalls S) l ch tail tailI zr tauS cert f1 = some J)
    (hBJ : tailLogOfJet? S ch.e J f0 = some B) :
    ∃ (p : ℕ) (m K : ℚ), 0 < m ∧ 0 ≤ K ∧
      ∀ {x : Fin n → ℝ}, b.Mem x → ∀ {s : SheetLift}, RayWin S f x l tail s →
        f1.Contains S (s.value tail.t₁) →
        f0.Contains S (s.phase tail.t₁) →
        ∃ a : ℂ, ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
          (m : ℝ) ≤ ‖(ρ : ℂ) ^ p * s.phase (rayT ch.e (tail.t₁ : ℝ) ρ)‖ ∧
          ‖(ρ : ℂ) ^ p * s.phase (rayT ch.e (tail.t₁ : ℝ) ρ) - a‖ ≤
            (K : ℝ) * ρ := by
  obtain ⟨hord1, p, m, K, hm, hK, hgerm⟩ := tailLogOfJet_germ hS hBJ
  refine ⟨p, m, K, hm, hK, fun {x} hx {s} hw hf1 hf0 => ?_⟩
  obtain ⟨hord2, he, hAV, hzd, hzA, hA1, hlc⟩ :=
    tailJetRay_sound_win hS f st b cert hx l tail tailI zr tauS ch hh htd htube hw hJ hf1
  obtain ⟨h0q, h01q, hI0, hI1⟩ := rayHand_spec hh
  set t1 : ℝ := (tail.t₁ : ℝ) with ht1def
  have ht1pos : 0 < t1 := by
    have ht1q : 0 < tail.t₁ := lt_trans h0q h01q
    rw [ht1def]; exact_mod_cast ht1q
  obtain ⟨hΦc, hΦd⟩ := lift_Φ_ray he ht1pos s (l.at x).velocity hw.hphc hw.hphd
  have hf0' : (FBall.neg f0).Contains S ((fun ρ => -s.phase (rayT ch.e t1 ρ)) 1) := by
    simp only [rayT_one]; exact FBall.neg_sound hf0
  obtain ⟨a1, ha1⟩ := hA1
  have hprim := primitiveOf_of_hasDeriv hS ha1 hord1 hΦc hΦd hf0'
  have hAΦ := represents_primitive hS hprim hord1
  obtain ⟨a, ha⟩ := hgerm _ hAΦ
  refine ⟨-a, fun ρ hρ => ?_⟩
  obtain ⟨h1, h2⟩ := ha ρ hρ
  refine ⟨?_, ?_⟩
  · simpa [mul_neg, norm_neg] using h1
  · have : (ρ : ℂ) ^ p * s.phase (rayT ch.e t1 ρ) - -a = -((ρ : ℂ) ^ p * -s.phase (rayT ch.e t1 ρ) - a) := by ring
    rw [this, norm_neg]
    exact h2

end CatalanCore.Uniform.Decay.Machine
