module

public import CatalanCore.Uniform.Content.Generic.UR.DensityTailGeometry
public import CatalanCore.Uniform.Content.Generic.UR.DensityTailTPart

@[expose] public section

/-! Finitely many rational phases capture all structural breaks on the tail. -/

set_option autoImplicit false

open Set Finset

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The structural break phases inside a single integer reciprocal interval. -/
noncomputable def breaksInReciprocalUnit (G : NodeFamily) (k : ℕ) : Finset ℚ := by
  classical
  by_cases hk : 0 < k
  · let a := 1 / ((k : ℚ) + 1)
    let b := 1 / (k : ℚ)
    have hK : 0 < (k : ℚ) := Nat.cast_pos.mpr hk
    exact ((G.breaks_finite (lo := a) (by dsimp [a]; positivity) b).toFinset.image
      (fun x : ℚ => 1 / x - (k : ℚ))).filter (fun t => t ∈ Icc (0 : ℚ) 1)
  · exact ∅

private lemma mem_breaksInReciprocalUnit (G : NodeFamily) {k : ℕ} (hk : 0 < k)
    {t : ℚ} (ht : t ∈ Icc (0 : ℚ) 1) (h : 1 / ((k : ℚ) + t) ∈ G.breaks) :
    t ∈ breaksInReciprocalUnit G k := by
  classical
  unfold breaksInReciprocalUnit
  rw [dif_pos hk]
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨1 / ((k : ℚ) + t), ?_, ?_⟩, ht⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_inter_iff]
    refine ⟨h, ?_⟩
    have hkQ : (0 : ℚ) < k := Nat.cast_pos.mpr hk
    have hkt : 0 < (k : ℚ) + t := add_pos_of_pos_of_nonneg hkQ ht.1
    exact ⟨one_div_le_one_div_of_le hkt (by linarith [ht.2]),
      one_div_le_one_div_of_le hkQ (le_add_of_nonneg_right ht.1)⟩
  · rw [one_div_div, div_one, add_sub_cancel_left]

/-- The phases with structural breaks, taken from a single period of unit intervals. -/
noncomputable def reciprocalPhaseBreaks (G : NodeFamily) (P : ℕ) : Finset ℚ := by
  classical
  exact (Finset.range P).biUnion fun r => breaksInReciprocalUnit G (P + r)

theorem reciprocalPhaseBreaks_subset (G : NodeFamily) (P : ℕ) :
    ∀ t ∈ reciprocalPhaseBreaks G P, t ∈ Icc (0 : ℚ) 1 := by
  classical
  intro t ht
  obtain ⟨r, hr, ht⟩ := Finset.mem_biUnion.mp ht
  have hr' := Finset.mem_range.mp hr
  have hp : 0 < P + r := by omega
  unfold breaksInReciprocalUnit at ht
  rw [dif_pos hp] at ht
  exact (Finset.mem_filter.mp ht).2

/-- Compare an integer part with the corresponding one in the first full period. -/
lemma exists_reciprocal_period_offset {P k : ℕ} (hP : 0 < P) (hk : P ≤ k) :
    ∃ m : ℕ, k = (P + k % P) + m * P := by
  have hq : 1 ≤ k / P := (Nat.le_div_iff_mul_le hP).mpr (by simpa using hk)
  refine ⟨k / P - 1, ?_⟩
  have he : (k / P - 1 + 1) * P = (k / P) * P := by
    rw [Nat.sub_add_cancel hq]
  rw [Nat.add_mul, one_mul] at he
  have hm := Nat.mod_add_div k P
  rw [Nat.mul_comm P] at hm
  omega

/-- Any break at a positive reciprocal with sufficiently large integer part
belongs to the phase set from the first period. -/
theorem mem_reciprocalPhaseBreaks_of_break (G : NodeFamily) {P k : ℕ}
    (hP : 0 < P) (hT : ∀ T ∈ G.thresholdSet, ∃ z : ℤ, T * (P : ℚ) = z)
    (hk : P ≤ k) {t : ℚ} (ht : t ∈ Icc (0 : ℚ) 1)
    (hb : 1 / ((k : ℚ) + t) ∈ G.breaks) :
    t ∈ reciprocalPhaseBreaks G P := by
  classical
  let r := k % P
  have hr : r < P := Nat.mod_lt k hP
  obtain ⟨m, hm⟩ := exists_reciprocal_period_offset hP hk
  have hmQ : (k : ℚ) = ((P + r : ℕ) : ℚ) + (m : ℚ) * P := by exact_mod_cast hm
  have hpos : (0 : ℚ) < (P + r : ℕ) := by exact_mod_cast (show 0 < P + r by omega)
  have hu : 0 < ((P + r : ℕ) : ℚ) + t := add_pos_of_pos_of_nonneg hpos ht.1
  let A : ℚ := (m : ℚ) * P
  have hA : ∀ T ∈ G.thresholdSet, ∃ z : ℤ, T * A = z := by
    intro T hT'
    obtain ⟨z, hz⟩ := hT T hT'
    refine ⟨(m : ℤ) * z, ?_⟩
    dsimp only [A]
    rw [mul_left_comm, hz, Int.cast_mul, Int.cast_natCast]
  have huA : 0 < (((P + r : ℕ) : ℚ) + t) + A := by dsimp [A]; positivity
  have h := (reciprocal_breaks_period G A hA hu huA).1 (by
    have he : ((P + r : ℕ) : ℚ) + t + A = (k : ℚ) + t := by rw [hmQ]; dsimp [A]; ring
    rwa [he])
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, mem_breaksInReciprocalUnit G (by omega) ht h⟩

/-- If the structural phases are among the partition knots, every open
reciprocal cell is free of the family's breaks. -/
theorem reciprocal_interval_break_free (G : NodeFamily) {P k j n : ℕ} {g : ℕ → ℚ}
    (hP : 0 < P) (hT : ∀ T ∈ G.thresholdSet, ∃ z : ℤ, T * (P : ℚ) = z)
    (hzero : g 0 = 0) (hone : g n = 1) (hinc : ∀ j < n, g j < g (j + 1))
    (href : ∀ t ∈ reciprocalPhaseBreaks G P, ∃ i ≤ n, g i = t)
    (hk : P ≤ k) (hj : j < n) :
    ∀ b ∈ G.breaks, (b : ℝ) ∉ Ioo (1 / ((k : ℝ) + (g (j + 1) : ℝ))) (1 / ((k : ℝ) + (g j : ℝ))) := by
  have hmono : ∀ r ≤ n, ∀ s ≤ r, g s ≤ g r := by
    intro r
    induction r with
    | zero =>
      intro _ s hs
      rw [Nat.eq_zero_of_le_zero hs]
    | succ r ih =>
      intro hr s hs
      rcases hs.eq_or_lt with rfl | hs'
      · exact le_rfl
      · exact (ih (by omega) s (by omega)).trans (hinc r (by omega)).le
  have h0 : 0 ≤ g j := by rw [← hzero]; exact hmono j (by omega) 0 (by omega)
  have h1 : g (j + 1) ≤ 1 := by rw [← hone]; exact hmono n le_rfl (j + 1) (by omega)
  have hkQ : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkj : 0 < (k : ℚ) + g j := add_pos_of_pos_of_nonneg hkQ h0
  have hks : 0 < (k : ℚ) + g (j + 1) := by linarith [hinc j hj]
  intro b hb hbx
  have hbQ : b ∈ Ioo (1 / ((k : ℚ) + g (j + 1))) (1 / ((k : ℚ) + g j)) :=
    ⟨by exact_mod_cast hbx.1, by exact_mod_cast hbx.2⟩
  have hb0 : 0 < b := hb.1
  let t := 1 / b - (k : ℚ)
  have hlt : g j < t := by
    have ha := one_div_lt_one_div_of_lt hb0 hbQ.2
    rw [one_div_div, div_one] at ha
    dsimp [t]
    linarith
  have hrt : t < g (j + 1) := by
    have ha := one_div_lt_one_div_of_lt (one_div_pos.mpr hks) hbQ.1
    rw [one_div_div, div_one] at ha
    dsimp [t]
    linarith
  have he : 1 / ((k : ℚ) + t) = b := by dsimp [t]; rw [add_comm, sub_add_cancel, one_div_div, div_one]
  have ht := mem_reciprocalPhaseBreaks_of_break G hP hT hk
    ⟨(h0.trans_lt hlt).le, (hrt.trans_le h1).le⟩ (by rwa [he])
  obtain ⟨i, hi, hi'⟩ := href t ht
  by_cases hij : i ≤ j
  · exact hlt.not_ge (hi' ▸ hmono j (by omega) i hij)
  · exact hrt.not_ge (hi' ▸ hmono i hi (j + 1) (by omega))

private lemma reciprocal_phase_mem {k : ℕ} (hk : 0 < k) {a b : ℚ} (ha : 0 ≤ a)
    {t : ℝ} (ht : t ∈ Ioo (a : ℝ) (b : ℝ)) :
    1 / ((k : ℝ) + t) ∈ Ioo (1 / ((k : ℝ) + (b : ℝ))) (1 / ((k : ℝ) + (a : ℝ))) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have haR : (0 : ℝ) ≤ a := Rat.cast_nonneg.mpr ha
  have hka : (0 : ℝ) < (k : ℝ) + a := by positivity
  have hkt : (0 : ℝ) < (k : ℝ) + t := by linarith [ht.1]
  exact ⟨one_div_lt_one_div_of_lt hkt (by linarith [ht.2]),
    one_div_lt_one_div_of_lt hka (by linarith [ht.1])⟩

private lemma reciprocal_shift_integer {T : ℚ} {P m : ℕ} {z : ℤ}
    (hz : T * (P : ℚ) = z) : T * ((m : ℚ) * P) = ((m : ℤ) * z : ℤ) := by
  rw [mul_left_comm, hz, Int.cast_mul, Int.cast_natCast]

/-- The normalized weight is affine in the phase, with coefficients independent
of the integer part within its residue class. -/
theorem keyWeight_affine_on_reciprocal_phase (G : NodeFamily) {P r : ℕ}
    (hP : 0 < P) (hT : ∀ T ∈ G.thresholdSet, ∃ z : ℤ, T * (P : ℚ) = z)
    {a b : ℚ} (ha : 0 ≤ a) (hab : a < b)
    (hfree : ∀ c ∈ G.breaks, (c : ℝ) ∉
      Ioo (1 / (((P + r : ℕ) : ℝ) + (b : ℝ))) (1 / (((P + r : ℕ) : ℝ) + (a : ℝ))))
    (s : TyBits G) :
    ∃ A B : ℚ, ∀ k : ℕ, P ≤ k → k % P = r → ∀ t ∈ Ioo (a : ℝ) (b : ℝ),
      ((k : ℝ) + t) * (spec G (qvecR G (1 / ((k : ℝ) + t))) s).lenR (1 / ((k : ℝ) + t)) =
        (A : ℝ) + (B : ℝ) * t := by
  let k₀ := P + r
  have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
  let x₀ := 1 / ((k₀ : ℝ) + (((a + b) / 2 : ℚ) : ℝ))
  let l := 1 / ((k₀ : ℝ) + (b : ℝ))
  let u := 1 / ((k₀ : ℝ) + (a : ℝ))
  have haR : (0 : ℝ) ≤ a := Rat.cast_nonneg.mpr ha
  have hbR : (0 : ℝ) < b := Rat.cast_pos.mpr (ha.trans_lt hab)
  have habR : (a : ℝ) < b := Rat.cast_lt.mpr hab
  have hk₀R : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hx₀ : x₀ ∈ Ioo l u := by
    apply reciprocal_phase_mem hk₀ ha
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hcell : l < u := hx₀.1.trans hx₀.2
  obtain ⟨A, B, hlen⟩ := lenR_affine (qvecR G x₀) s hl hcell hfree
  refine ⟨A * k₀ + B, A, ?_⟩
  intro k hkp hkr t ht
  let v := (k₀ : ℝ) + t
  have hv : 0 < v := by dsimp [v]; linarith [ht.1]
  have hxv : 1 / v ∈ Ioo l u := reciprocal_phase_mem hk₀ ha ht
  have hq : qvecR G (1 / v) = qvecR G x₀ := qvecR_eq_of_free hl hfree hxv hx₀
  obtain ⟨m, hm⟩ := exists_reciprocal_period_offset hP hkp
  rw [hkr] at hm
  let p : ℚ := (m : ℚ) * P
  have he : (k : ℝ) + t = v + (p : ℝ) := by
    rw [hm]
    dsimp [v, p, k₀]
    push_cast
    ring
  have hzp (T : G.thresholdSet) : ∃ z : ℤ, T.1 * p = z := by
    obtain ⟨z, hz⟩ := hT T.1 T.2
    exact ⟨(m : ℤ) * z, reciprocal_shift_integer hz⟩
  choose z hz using hzp
  have hvp : 0 < v + (p : ℝ) := by dsimp [p]; positivity
  rw [he, keyWeight_reciprocal_period G p z hz hv hvp s, hq, hlen (1 / v) hxv]
  rw [mul_add, mul_left_comm v (B : ℝ), mul_one_div_cancel hv.ne', mul_one]
  dsimp [v]
  push_cast
  ring

/-- A floor entry on an open phase has the threshold itself as its linear coefficient. -/
theorem reciprocal_floor_affine_on_phase (G : NodeFamily) {P r : ℕ}
    (hP : 0 < P) (T : G.thresholdSet) (hT : ∃ z : ℤ, T.1 * (P : ℚ) = z)
    {a b : ℚ} (ha : 0 ≤ a) (hab : a < b)
    (hfree : ∀ c ∈ G.breaks, (c : ℝ) ∉
      Ioo (1 / (((P + r : ℕ) : ℝ) + (b : ℝ))) (1 / (((P + r : ℕ) : ℝ) + (a : ℝ)))) :
    ∃ B : ℚ, ∀ k : ℕ, P ≤ k → k % P = r → ∀ t ∈ Ioo (a : ℝ) (b : ℝ),
      (qvecR G (1 / ((k : ℝ) + t)) T : ℝ) = (T.1 : ℝ) * k + (B : ℝ) := by
  let k₀ := P + r
  have hk₀ : 0 < k₀ := by dsimp [k₀]; omega
  let t₀ : ℚ := (a + b) / 2
  let x₀ : ℚ := 1 / ((k₀ : ℚ) + t₀)
  let q := qvec G x₀ T
  refine ⟨(q : ℚ) - T.1 * k₀, ?_⟩
  intro k hkp hkr t ht
  let v := (k₀ : ℝ) + t
  have hx₀ := reciprocal_phase_mem hk₀ ha (t := (t₀ : ℝ))
    ⟨by exact_mod_cast (show a < t₀ by dsimp [t₀]; linarith),
      by exact_mod_cast (show t₀ < b by dsimp [t₀]; linarith)⟩
  have hx₀' : ((x₀ : ℚ) : ℝ) = 1 / ((k₀ : ℝ) + (t₀ : ℝ)) := by dsimp [x₀]; push_cast; rfl
  have hx₀mem : (x₀ : ℝ) ∈
      Ioo (1 / ((k₀ : ℝ) + (b : ℝ))) (1 / ((k₀ : ℝ) + (a : ℝ))) := by
    rwa [hx₀']
  have hpos : 0 ≤ (1 : ℝ) / ((k₀ : ℝ) + (b : ℝ)) := by
    have : (0 : ℝ) ≤ b := Rat.cast_nonneg.mpr (ha.trans hab.le)
    positivity
  have hq := congrFun (qvecR_eq_of_free hpos hfree
    (reciprocal_phase_mem hk₀ ha ht) hx₀mem) T
  have hq' : qvecR G (1 / v) T = q := by
    change qvecR G (1 / v) T = _
    rw [hq, qvecR_cast]
  obtain ⟨m, hm⟩ := exists_reciprocal_period_offset hP hkp
  rw [hkr] at hm
  obtain ⟨z, hz⟩ := hT
  have he : (k : ℝ) + t = v + (m : ℝ) * P := by
    rw [hm]
    dsimp [v, k₀]
    push_cast
    ring
  have hZ : (T.1 : ℝ) * ((m : ℝ) * P) = (((m : ℤ) * z : ℤ) : ℝ) := by
    exact_mod_cast reciprocal_shift_integer (m := m) hz
  have hshift : qvecR G (1 / ((k : ℝ) + t)) T =
      qvecR G (1 / v) T + (m : ℤ) * z := by
    rw [he]
    simp only [qvecR, one_div, div_inv_eq_mul, mul_add, hZ, Int.floor_add_intCast]
  have hkEval : (k : ℝ) = (k₀ : ℝ) + (m : ℝ) * P := by exact_mod_cast hm
  rw [hshift, hq', hkEval]
  push_cast
  push_cast at hZ
  rw [← hZ]
  ring

end CatalanCore.Uniform.Content.Generic.UR
