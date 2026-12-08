module

public import CatalanCore.Uniform.Content.Generic.UR.Normaliser
public import CatalanCore.Uniform.Content.Generic.UR.MatSize

@[expose] public section

/-! The normaliser count at the rounded matrix size. -/

set_option autoImplicit false

open Finset

namespace CatalanCore.Uniform.Content.Generic.UR

/-- For a positive step, rounding the row count down adds at most one extra unit of
error per occupied floor layer. -/
theorem normBsum_close_floor {σ H : ℚ} (hσ : 0 < σ) (hH : 0 ≤ H)
    {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    0 ≤ (n : ℚ) / σ * Fint (σ * H) ((p : ℚ) / n) - bsum σ p (matSize H n) ∧
    (n : ℚ) / σ * Fint (σ * H) ((p : ℚ) / n) - bsum σ p (matSize H n) ≤
      2 * (qT (σ * H) ((p : ℚ) / n) : ℚ) := by
  let a : ℚ := H * n
  let h := matSize H n
  let K := ⌊σ * a⌋₊ / p
  let K₀ := ⌊σ * (h : ℚ)⌋₊ / p
  let t (m : ℕ) : ℚ := ((m : ℚ) + 1) * p / σ
  let d (m : ℕ) : ℕ := h - ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊
  have ha : 0 ≤ a := mul_nonneg hH (Nat.cast_nonneg _)
  have hh : (h : ℚ) ≤ a := matSize_le H hH n
  have hh' : a < (h : ℚ) + 1 := lt_matSize_add_one H n
  have hK : K₀ ≤ K := Nat.div_le_div_right (Nat.floor_mono (mul_le_mul_of_nonneg_left hh hσ.le))
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hq : qT (σ * H) ((p : ℚ) / n) = (K : ℤ) := by
    have he : σ * H / ((p : ℚ) / n) = σ * a / p := by unfold a; rw [div_div_eq_mul_div]; ring
    unfold qT
    rw [he]
    change ⌊σ * a / (p : ℚ)⌋ = ((⌊σ * a⌋₊ / p : ℕ) : ℤ)
    rw [← Nat.floor_div_natCast, Int.natCast_floor_eq_floor (by positivity)]
  have hceil (m : ℕ) : ⌈(((m + 1) * p : ℕ) : ℚ) / σ⌉₊ = ⌈t m⌉₊ := by
    unfold t
    push_cast
    rfl
  have hbsum : bsum σ p h = ∑ m ∈ range K, d m := by
    rw [bsum_exact hσ hp]
    refine Finset.sum_subset (Finset.range_mono hK) fun m _ hm₀ => ?_
    have hm : K₀ ≤ m := by exact Nat.le_of_not_gt (fun h => hm₀ (Finset.mem_range.mpr h))
    have hmul : ⌊σ * (h : ℚ)⌋₊ < (m + 1) * p := by
      by_contra! he
      exact (Nat.not_lt_of_ge hm) ((Nat.le_div_iff_mul_le hp).2 he)
    have hmulQ : σ * (h : ℚ) < (((m + 1) * p : ℕ) : ℚ) :=
      (Nat.floor_lt (by positivity)).1 hmul
    have hth : (h : ℚ) < t m := by
      unfold t
      rw [lt_div_iff₀ hσ]
      push_cast at hmulQ
      nlinarith
    have hle : (h : ℚ) ≤ (⌈t m⌉₊ : ℕ) := hth.le.trans (Nat.le_ceil _)
    rw [hceil, Nat.sub_eq_zero_of_le (by exact_mod_cast hle)]
  have hcont : (n : ℚ) / σ * Fint (σ * H) ((p : ℚ) / n) =
      ∑ m ∈ range K, (a - t m) := by
    have hsum : ∑ m ∈ range K, t m = (p : ℚ) / σ * (K * (K + 1) / 2) := by
      rw [← sum_range_succ_cast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by unfold t; ring
    unfold Fint
    rw [hq, Int.cast_natCast, Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold a
    field_simp
    <;> ring
  have hterm (m : ℕ) (hm : m ∈ range K) :
      (d m : ℚ) ≤ a - t m ∧ a - t m ≤ (d m : ℚ) + 2 := by
    have hmul : (m + 1) * p ≤ ⌊σ * a⌋₊ :=
      (Nat.le_div_iff_mul_le hp).1 (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
    have hmulQ : (((m + 1) * p : ℕ) : ℚ) ≤ σ * a :=
      (by exact_mod_cast hmul : (((m + 1) * p : ℕ) : ℚ) ≤ (⌊σ * a⌋₊ : ℕ)).trans
        (Nat.floor_le (mul_nonneg hσ.le ha))
    have hta : t m ≤ a := by
      unfold t
      rw [div_le_iff₀ hσ]
      push_cast at hmulQ
      nlinarith
    have ht0 : 0 ≤ t m := by unfold t; positivity
    have hl := Nat.le_ceil (t m)
    have hu := Nat.ceil_lt_add_one ht0
    unfold d
    rw [hceil]
    by_cases hcl : ⌈t m⌉₊ ≤ h
    · rw [Nat.cast_sub hcl]
      exact ⟨by linarith, by linarith⟩
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hcl)), Nat.cast_zero]
      have hcr : (h : ℚ) ≤ (⌈t m⌉₊ : ℕ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hcl)
      exact ⟨by linarith, by linarith⟩
  have hlow := Finset.sum_le_sum fun m hm => (hterm m hm).1
  have hhigh := Finset.sum_le_sum fun m hm => (hterm m hm).2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hhigh
  rw [hcont, hbsum, Nat.cast_sum, hq, Int.cast_natCast]
  exact ⟨by linarith, by linarith⟩

/-- The higher Legendre layers of a factorial contribute at most (2m/p^2). -/
theorem factorial_higherLayers_le {p : ℕ} [Fact p.Prime] (m : ℕ) :
    0 ≤ (multiplicity p m.factorial : ℚ) - (m / p : ℕ) ∧
    (multiplicity p m.factorial : ℚ) - (m / p : ℕ) ≤ 2 * m / (p : ℚ) ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0 : ℚ) < p := by linarith
  have hrec : multiplicity p m.factorial = multiplicity p (m / p).factorial + m / p := by
    rw [← multiplicity_mul_div_factorial m, multiplicity_factorial_mul]
  let q := m / p
  let v := multiplicity p q.factorial
  have hv₀ : (0 : ℚ) ≤ v := Nat.cast_nonneg _
  have hsub : (p - 1) * v ≤ q := by
    by_cases hz : q = 0
    · simp [v, hz]
    · exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hz).le
  have hsubQ : ((p : ℚ) - 1) * (v : ℚ) ≤ q := by
    have he : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp.one_lt.le
    rw [← he, ← Nat.cast_mul]
    exact_mod_cast hsub
  have hvp : (p : ℚ) * v ≤ 2 * q := by nlinarith [mul_nonneg (sub_nonneg.mpr hp2) hv₀]
  have hq : (q : ℚ) * p ≤ m := by
    exact_mod_cast (Nat.div_mul_le_self m p)
  rw [hrec, Nat.cast_add, add_sub_cancel_right]
  change 0 ≤ (v : ℚ) ∧ (v : ℚ) ≤ 2 * m / (p : ℚ) ^ 2
  refine ⟨hv₀, (le_div_iff₀ (pow_pos hp₀ 2)).2 ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right hvp hp₀.le, hq]

/-- The first Legendre layer of the normaliser at every scale. -/
def normFirstLayer (P : PointForm) (n p : ℕ) : ℚ :=
  (P.norm.map fun np => np.expo n *
    ((∑ i ∈ range (np.rows P.H n), np.arg n i / p : ℕ) : ℚ)).sum

/-- Above the first layer the error is bounded by the total absolute size of
the factorial arguments times (2/p^2). -/
theorem normVal_sub_firstLayer_le (P : PointForm) (n p : ℕ) [Fact p.Prime] :
    |P.normVal n p - normFirstLayer P n p| ≤
      (P.norm.map fun np => |np.expo n| *
        (∑ i ∈ range (np.rows P.H n), 2 * (np.arg n i : ℚ) / (p : ℚ) ^ 2)).sum := by
  unfold PointForm.normVal normFirstLayer
  refine abs_list_sum_sub_le _ _ _ _ (fun np _ => ?_)
  unfold NormPoint.val vsum
  push_cast
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (factorial_higherLayers_le (p := p) (np.arg n i)).1)]
  exact Finset.sum_le_sum fun i _ => (factorial_higherLayers_le (p := p) (np.arg n i)).2

/-- The position of a normaliser point, with the nonnegative arguments used by its
factorial products. -/
def normDensityPos (H : ℚ) (np : NormPoint) : ℚ :=
  match np.kind with
  | .basis => max np.N 0 * max H 0
  | _ => max np.N 0

lemma normDensityPos_nonneg (H : ℚ) (np : NormPoint) : 0 ≤ normDensityPos H np := by
  unfold normDensityPos
  split
  · exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  all_goals exact le_max_right _ _

/-- The continuum value of one normaliser point. -/
def normDensityTerm (H x : ℚ) (np : NormPoint) : ℚ :=
  match np.kind with
  | .fact => np.c * (qT (normDensityPos H np) x : ℚ)
  | .basis => np.c / np.N * Fint (normDensityPos H np) x
  | .basisEndpoint => np.c / 2 * Fint (normDensityPos H np) x

private lemma matSize_nonnegative_part (H : ℚ) (n : ℕ) : matSize (max H 0) n = matSize H n := by
  by_cases hH : 0 ≤ H
  · rw [max_eq_left hH]
  · have hm : H * (n : ℚ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hH) (Nat.cast_nonneg _)
    simp [matSize, max_eq_right (le_of_not_ge hH), Nat.floor_of_nonpos hm]

private lemma normFloor_count {D : ℚ} (hD : 0 ≤ D) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    ((⌊D * (n : ℚ)⌋₊ / p : ℕ) : ℤ) = qT D ((p : ℚ) / n) := by
  unfold qT
  rw [div_div_eq_mul_div]
  rw [← Nat.floor_div_natCast, Int.natCast_floor_eq_floor]
  positivity

private lemma normBsum_error {σ H c : ℚ} (hσ : 0 < σ) (hH : 0 ≤ H)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    |c * (bsum σ p (matSize H n) : ℚ) - n * (c / σ * Fint (σ * H) ((p : ℚ) / n))| ≤
      2 * |c| * (qT (σ * H) ((p : ℚ) / n) : ℚ) := by
  obtain ⟨h0, h1⟩ := normBsum_close_floor hσ hH hp hn
  have he : c * (bsum σ p (matSize H n) : ℚ) - n * (c / σ * Fint (σ * H) ((p : ℚ) / n)) =
      -(c * ((n : ℚ) / σ * Fint (σ * H) ((p : ℚ) / n) - bsum σ p (matSize H n))) := by ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg h0]
  calc
    _ ≤ |c| * (2 * (qT (σ * H) ((p : ℚ) / n) : ℚ)) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 2 * |c| * (qT (σ * H) ((p : ℚ) / n) : ℚ) := by ring

/-- A uniform first-layer comparison for every normaliser point. -/
theorem normPoint_firstLayer_close (H : ℚ) (np : NormPoint) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    |np.expo n * ((∑ i ∈ range (np.rows H n), np.arg n i / p : ℕ) : ℚ) -
        n * normDensityTerm H ((p : ℚ) / n) np| ≤
      2 * |np.c| * (qT (normDensityPos H np) ((p : ℚ) / n) : ℚ) := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : (0 : ℚ) < (p : ℚ) / n := div_pos hpQ hnQ
  have hq : 0 ≤ qT (normDensityPos H np) ((p : ℚ) / n) :=
    Int.floor_nonneg.mpr (div_nonneg (normDensityPos_nonneg H np) hx.le)
  cases hk : np.kind with
  | fact =>
    have harr : ⌊np.N * (n : ℚ)⌋₊ = ⌊max np.N 0 * (n : ℚ)⌋₊ :=
      (matSize_nonnegative_part np.N n).symm
    have hfloor := normFloor_count (D := max np.N 0) (le_max_right _ _) hn hp
    have hfloor' : ((⌊max np.N 0 * (n : ℚ)⌋₊ / p : ℕ) : ℚ) =
        (qT (max np.N 0) ((p : ℚ) / n) : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hfloor
    simp only [NormPoint.expo, NormPoint.rows, NormPoint.arg, normDensityTerm, normDensityPos,
      hk, Finset.sum_range_one, harr, hfloor']
    have hz : np.c * (n : ℚ) * (qT (max np.N 0) ((p : ℚ) / n) : ℚ) -
        n * (np.c * (qT (max np.N 0) ((p : ℚ) / n) : ℚ)) = 0 := by ring
    rw [hz, abs_zero]
    have hq' : (0 : ℚ) ≤ (qT (max np.N 0) ((p : ℚ) / n) : ℚ) := by
      have hp' : 0 ≤ qT (max np.N 0) ((p : ℚ) / n) := by simpa [normDensityPos, hk] using hq
      exact_mod_cast hp'
    positivity
  | basis =>
    by_cases hN : 0 < np.N
    · simp only [NormPoint.expo, NormPoint.rows, NormPoint.arg, normDensityTerm, normDensityPos,
        hk, max_eq_left hN.le]
      rw [← show matSize H n = ⌊H * (n : ℚ)⌋₊ by rfl, ← matSize_nonnegative_part H n]
      exact normBsum_error hN (le_max_right _ _) hn hp
    · have harg (i : ℕ) : ⌊np.N * (i : ℚ)⌋₊ = 0 :=
        Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hN) (Nat.cast_nonneg _))
      simp [NormPoint.expo, NormPoint.rows, NormPoint.arg, normDensityTerm, normDensityPos, hk,
        max_eq_right (le_of_not_gt hN), harg, Fint, qT]
  | basisEndpoint =>
    have hrows : ⌊np.N * (n : ℚ) / 2⌋₊ = matSize (max np.N 0 / 2) n := by
      have he (D : ℚ) : D * n / 2 = (D / 2) * n := by ring
      rw [he]
      by_cases hN : 0 ≤ np.N
      · simp [max_eq_left hN, matSize]
      · have h0 : np.N / 2 * (n : ℚ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hN) (by norm_num))
            (Nat.cast_nonneg _)
        simp [max_eq_right (le_of_not_ge hN), matSize, Nat.floor_of_nonpos h0]
    have hpos : (2 : ℚ) * (max np.N 0 / 2) = max np.N 0 := by ring
    have hh := normBsum_error (σ := 2) (H := max np.N 0 / 2) (c := np.c)
      (by norm_num) (by positivity) hn hp
    rw [hpos] at hh
    simpa only [NormPoint.expo, NormPoint.rows, NormPoint.arg, normDensityTerm, normDensityPos, hk,
      hrows, bsum] using hh

/-- The rounded nonnegative size differs from its continuum target by less than one. -/
theorem matSize_density_close (H : ℚ) (n : ℕ) :
    |(matSize H n : ℚ) - (n : ℚ) * max H 0| ≤ 1 := by
  rw [← matSize_nonnegative_part H n, abs_le, mul_comm (n : ℚ)]
  exact ⟨by linarith [lt_matSize_add_one (max H 0) n],
    by linarith [matSize_le (max H 0) (le_max_right _ _) n]⟩

/-- The normaliser first-layer error has order (1/x), for (x=p/n). -/
theorem normFirstLayer_close (P : PointForm) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) :
    |normFirstLayer P n p - n * (P.norm.map (normDensityTerm P.H ((p : ℚ) / n))).sum| ≤
      (P.norm.map fun np => 2 * |np.c| * normDensityPos P.H np).sum / ((p : ℚ) / n) := by
  have hx : 0 < (p : ℚ) / n := div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
  unfold normFirstLayer
  rw [← List.sum_map_mul_left]
  have he : (P.norm.map fun np => 2 * |np.c| * normDensityPos P.H np).sum / ((p : ℚ) / n) =
      (P.norm.map fun np => 2 * |np.c| * (normDensityPos P.H np / ((p : ℚ) / n))).sum := by
    simp only [div_eq_mul_inv]
    rw [← List.sum_map_mul_right]
    simp only [mul_assoc]
  rw [he]
  refine abs_list_sum_sub_le _ _ _ _ (fun np _ => (normPoint_firstLayer_close P.H np hn hp).trans ?_)
  exact mul_le_mul_of_nonneg_left (Int.floor_le _) (by positivity)

/-- Growth factor for (|mathrm{expo}|) times the number of normaliser rows. -/
def normDensityMass (H : ℚ) (np : NormPoint) : ℚ :=
  |np.c| * match np.kind with
    | .fact => 1
    | .basis => max H 0
    | .basisEndpoint => max np.N 0 / 2

lemma normDensityMass_nonneg (H : ℚ) (np : NormPoint) : 0 ≤ normDensityMass H np := by
  unfold normDensityMass
  apply mul_nonneg (abs_nonneg _)
  split <;> positivity

private lemma normRows_le (H : ℚ) (n : ℕ) (np : NormPoint) :
    |np.expo n| * (np.rows H n : ℚ) ≤ normDensityMass H np * n := by
  cases hk : np.kind with
  | fact => simp [NormPoint.expo, NormPoint.rows, normDensityMass, hk, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) n)]
  | basis =>
    have h := matSize_le (max H 0) (le_max_right _ _) n
    rw [matSize_nonnegative_part] at h
    simpa only [NormPoint.expo, NormPoint.rows, normDensityMass, hk, matSize, mul_assoc] using
      mul_le_mul_of_nonneg_left h (abs_nonneg np.c)
  | basisEndpoint =>
    have h := matSize_le (max (np.N / 2) 0) (le_max_right _ _) n
    rw [matSize_nonnegative_part] at h
    have he : max (np.N / 2) 0 = max np.N 0 / 2 := by
      by_cases hN : 0 ≤ np.N
      · rw [max_eq_left hN, max_eq_left (by positivity)]
      · rw [max_eq_right (le_of_not_ge hN), max_eq_right
          (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hN) (by norm_num))]
        simp
    have he' : (np.N / 2) * (n : ℚ) = np.N * n / 2 := by ring
    simpa only [NormPoint.expo, NormPoint.rows, normDensityMass, hk, mul_assoc, he, matSize, he'] using
      mul_le_mul_of_nonneg_left h (abs_nonneg np.c)

private lemma normArgument_le (H : ℚ) (n : ℕ) (np : NormPoint) {i : ℕ} (hi : i < np.rows H n) :
    (np.arg n i : ℚ) ≤ normDensityPos H np * n := by
  cases hk : np.kind with
  | fact =>
    have h := matSize_le (max np.N 0) (le_max_right _ _) n
    rw [matSize_nonnegative_part] at h
    simpa only [NormPoint.arg, normDensityPos, hk, matSize] using h
  | basis =>
    have h := matSize_le (max H 0) (le_max_right _ _) n
    rw [matSize_nonnegative_part] at h
    have hi' : (i : ℚ) ≤ matSize H n := by
      rw [NormPoint.rows, hk] at hi
      exact_mod_cast hi.le
    have harg := matSize_le (max np.N 0) (le_max_right _ _) i
    rw [matSize_nonnegative_part] at harg
    simp only [NormPoint.arg, normDensityPos, hk, ← mul_assoc]
    exact harg.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hi'.trans h) (le_max_right _ _))
  | basisEndpoint =>
    have h := matSize_le (max (np.N / 2) 0) (le_max_right _ _) n
    rw [matSize_nonnegative_part] at h
    have he' : (np.N / 2) * (n : ℚ) = np.N * n / 2 := by ring
    have hi' : (i : ℚ) ≤ matSize (np.N / 2) n := by
      rw [NormPoint.rows, hk] at hi
      unfold matSize
      rw [he']
      exact_mod_cast hi.le
    have he : max (np.N / 2) 0 = max np.N 0 / 2 := by
      by_cases hN : 0 ≤ np.N
      · rw [max_eq_left hN, max_eq_left (by positivity)]
      · rw [max_eq_right (le_of_not_ge hN), max_eq_right
          (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hN) (by norm_num))]
        simp
    rw [he] at h
    simp only [NormPoint.arg, normDensityPos, hk]
    have hfloor := Nat.floor_le (show (0 : ℚ) ≤ 2 * i by positivity)
    have hb := hi'.trans h
    exact hfloor.trans (by nlinarith)

/-- The higher layers have a uniform (O((n/p)^2)) bound even at fixed primes. -/
theorem normVal_higher_uniform (P : PointForm) (n p : ℕ) [Fact p.Prime] :
    |P.normVal n p - normFirstLayer P n p| ≤
      (P.norm.map fun np => 2 * normDensityMass P.H np * normDensityPos P.H np).sum *
        ((n : ℚ) / p) ^ 2 := by
  refine (normVal_sub_firstLayer_le P n p).trans ?_
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← List.sum_map_mul_right]
  refine List.sum_le_sum fun np _ => ?_
  have hi (i : ℕ) (h : i ∈ range (np.rows P.H n)) :
      2 * (np.arg n i : ℚ) / (p : ℚ) ^ 2 ≤ 2 * (normDensityPos P.H np * n) / (p : ℚ) ^ 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (normArgument_le P.H n np
      (Finset.mem_range.mp h)) (by norm_num)) (by positivity)
  calc
    _ ≤ |np.expo n| * (∑ _i ∈ range (np.rows P.H n), 2 * (normDensityPos P.H np * n) / (p : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) (abs_nonneg _)
    _ = (|np.expo n| * (np.rows P.H n : ℚ)) * (2 * (normDensityPos P.H np * n) / (p : ℚ) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    _ ≤ (normDensityMass P.H np * n) * (2 * (normDensityPos P.H np * n) / (p : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_right (normRows_le P.H n np) (by
        have := normDensityPos_nonneg P.H np
        positivity)
    _ = _ := by ring

end CatalanCore.Uniform.Content.Generic.UR
