module

public import CatalanCore.Decay.ComplexEnergy
public import CatalanCore.Tools.NeutralLogEnergy

@[expose] public section

/-!
# Signed multi-measure logarithmic energy with circle smoothing (Theorem A, steps 1 and 2)

Extends `Decay/ComplexEnergy.lean` (`energy_rawC`, one species, one plane, positive charges) to
signed charges, a finite family of weighted trial measures, and a neutrality defect.

* `Tame μ R C`: support in the ball of radius `R`, no atoms, `log ‖· - w‖` integrable, uniform
  bound `C` of `∫ |log ‖· - w‖|` for `‖w‖ ≤ R`.  Circles and `BallMajA` measures are tame.
* `energy_defect`: a finite family of tame measures with real weights `s` and total mass `δ` has
  `∑ s s ∬ log ≤ δ² log R` (F2, neutral energy, applied after adding the compensating circle
  `circZ 0 R` of weight `-δ`).
* `pair_circZ_circZ_eq`: for centres at distance `≥ 2 ε` the circle-circle energy is exact (F1 (ii)).
* `signed_plane_bound`: for one plane with signed charges `q i` at points `t i`, the pair sum
  `∑_{i ≠ i'} q i q i' log ‖t i - t i'‖` is bounded by the trial potential and the trial energy
  (F1 + F2), under like-sign distinctness and opposite-sign clearance `2 ε`.
-/

open MeasureTheory Set Real Filter Topology CatalanCore.Zeta5.Energy
  CatalanCore.Decay.ComplexEnergy

namespace CatalanCore.Decay.SignedEnergy

local notation "lk" => (fun z w : ℂ => Real.log ‖z - w‖)

/-- Symmetry of the logarithmic pair integral. -/
lemma pairInt_swap' {ι : Type*} (m : ι → Measure ℂ) [∀ k, IsFiniteMeasure (m k)] (k l : ι) :
    pairInt m lk l k = pairInt m lk k l := by
  unfold pairInt
  rw [← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev]

/-! ### Tame measures -/

/-- Regularity class of the measures entering the energy. -/
structure Tame (μ : Measure ℂ) (R C : ℝ) : Prop where
  supp : ∀ᵐ z ∂μ, ‖z‖ ≤ R
  noAtom : ∀ x : ℂ, μ {x} = 0
  intg : ∀ w : ℂ, Integrable (fun z : ℂ => Real.log ‖z - w‖) μ
  bound : ∀ w : ℂ, ‖w‖ ≤ R → ∫ z, |Real.log ‖z - w‖| ∂μ ≤ C

lemma Tame.integrable_prod {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R C C' : ℝ}
    (hμ : Tame μ R C) (hν : Tame ν R C') :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod ν) :=
  integrable_log_prod (C := C) (ae_of_all _ hμ.intg)
    (by filter_upwards [hν.supp] with w hw using hμ.bound w hw)

lemma tame_circZ (c : ℂ) {ε R : ℝ} (hε : 0 < ε) (hcR : ‖c‖ + ε ≤ R) :
    Tame (circZ c ε) R (2 * Real.log (1 + ‖c‖ + ε + R) + |Real.log ε|) where
  supp := by
    filter_upwards [ae_norm_circZ c ε] with z hz
    rw [abs_of_pos hε] at hz
    linarith
  noAtom x := circZ_singleton c hε.ne' x
  intg w := integrable_log_circZ c hε w
  bound w hw := integral_abs_log_circZ_le c hε w hw

lemma tame_ball {σ : Measure ℂ} [IsFiniteMeasure σ] {b A α R : ℝ} (hσ : BallMajA σ b A α)
    (hbR : b ≤ R) :
    Tame σ R (σ.real univ * Real.log (1 + R + b) + A / α) where
  supp := by
    filter_upwards [hσ.ae_mem] with z hz
    linarith
  noAtom x := hσ.singleton_zero x
  intg w := by
    refine (integrable_log_norm_sub hσ w).congr (ae_of_all _ fun u => ?_)
    simp only [norm_sub_rev]
  bound w hw := by
    have h0 := integral_abs_log_le hσ w
    have e : ∀ z : ℂ, |Real.log ‖z - w‖| = |Real.log ‖w - z‖| := fun z => by rw [norm_sub_rev]
    simp_rw [e]
    refine h0.trans ?_
    have hb := hσ.b_pos
    have h1 : Real.log (1 + ‖w‖ + b) ≤ Real.log (1 + R + b) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (measureReal_nonneg : 0 ≤ σ.real univ)
    linarith

/-! ### Circle energies -/

/-- F1 (ii): the energy of two circles whose centres are `≥ 2 ε` apart is exact. -/
lemma pair_circZ_circZ_eq (c c' : ℂ) {ε : ℝ} (hε : 0 < ε) (hd : 2 * ε ≤ ‖c - c'‖)
    (hint : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
      ((circZ c ε).prod (circZ c' ε))) :
    ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂((circZ c ε).prod (circZ c' ε)) =
      Real.log ‖c - c'‖ := by
  rw [integral_prod_symm _ hint]
  have h1 : ∀ᵐ w ∂(circZ c' ε), ∫ z, Real.log ‖z - w‖ ∂(circZ c ε) = Real.log ‖c - w‖ := by
    filter_upwards [ae_dist_circZ c' hε] with w hw
    rw [integral_log_circZ_max c hε w]
    congr 1
    apply max_eq_right
    have h2 : ‖c - c'‖ ≤ ‖c - w‖ + ‖c' - w‖ := by
      calc ‖c - c'‖ = ‖(c - w) - (c' - w)‖ := by congr 1; ring
        _ ≤ ‖c - w‖ + ‖c' - w‖ := norm_sub_le _ _
    linarith
  rw [integral_congr_ae h1]
  have e : ∀ w : ℂ, Real.log ‖c - w‖ = Real.log ‖w - c‖ := fun w => by rw [norm_sub_rev]
  simp_rw [e]
  have hmax : max ε ‖c' - c‖ = ‖c' - c‖ := max_eq_right (by rw [norm_sub_rev]; linarith)
  rw [integral_log_circZ_max c' hε c, hmax, norm_sub_rev c' c]

/-- The pair integral of a centred circle `circZ 0 R` with a tame measure. -/
lemma integral_chi_prod {ν : Measure ℂ} [IsFiniteMeasure ν] {R C : ℝ} (hR : 0 < R)
    (hν : Tame ν R C) :
    ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂((circZ 0 R).prod ν) = ν.real univ * Real.log R := by
  have hint := (tame_circZ (R := R) (ε := R) (0 : ℂ) hR (by simp)).integrable_prod hν
  rw [integral_prod_symm _ hint]
  have h1 : ∀ᵐ w ∂ν, ∫ z, Real.log ‖z - w‖ ∂(circZ 0 R) = Real.log R := by
    filter_upwards [hν.supp] with w hw
    have hmax : max R ‖(0 : ℂ) - w‖ = R := max_eq_left (by simpa using hw)
    rw [integral_log_circZ_max 0 hR w, hmax]
  rw [integral_congr_ae h1, integral_const, smul_eq_mul]

/-! ### Energy with a mass defect -/

/-- F2 with a neutrality defect: for tame measures with support in the ball of radius `R`, the
weighted energy is at most `δ² log R`, `δ = ∑ s a m_a(ℂ)`. -/
lemma energy_defect {ι' : Type*} [Fintype ι'] (m : ι' → Measure ℂ)
    [∀ a, IsFiniteMeasure (m a)] (s : ι' → ℝ) {R : ℝ} (hR : 0 < R) {C : ι' → ℝ}
    (ht : ∀ a, Tame (m a) R (C a)) :
    energy s m lk ≤ (∑ a, s a * (m a).real univ) ^ 2 * Real.log R := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ∑ a, s a * (m a).real univ := ⟨_, rfl⟩
  rw [← hδ]
  let m' : Option ι' → Measure ℂ := fun o => o.elim (circZ 0 R) m
  let s' : Option ι' → ℝ := fun o => o.elim (-δ) s
  have : ∀ o, IsFiniteMeasure (m' o) := fun o => by
    cases o with
    | none => exact (inferInstance : IsFiniteMeasure (circZ 0 R))
    | some a => exact (inferInstance : IsFiniteMeasure (m a))
  have ht' : ∀ o, ∃ C', Tame (m' o) R C' := fun o => by
    cases o with
    | none => exact ⟨_, tame_circZ (R := R) (ε := R) (0 : ℂ) hR (by simp)⟩
    | some a => exact ⟨C a, ht a⟩
  have hs0 : s' none = -δ := rfl
  have hsa : ∀ a, s' (some a) = s a := fun _ => rfl
  have hmass : ∑ o, s' o * (m' o).real univ = 0 := by
    rw [Fintype.sum_option]
    have h1 : (circZ 0 R).real univ = 1 := probReal_univ
    show -δ * (circZ 0 R).real univ + ∑ a, s a * (m a).real univ = 0
    rw [h1, ← hδ]; ring
  have hneg := CatalanCore.Tools.neutral_log_energy_nonneg (m := m') (s := s') (R := R)
    (fun o => by obtain ⟨C', h⟩ := ht' o; exact h.supp) hmass
    (fun o o' => by
      obtain ⟨C1, h1⟩ := ht' o; obtain ⟨C2, h2⟩ := ht' o'; exact h1.integrable_prod h2)
    (fun o o' => by
      obtain ⟨C2, h2⟩ := ht' o'; exact ae_ne_of_noAtoms_right h2.noAtom)
  have hP00 : pairInt m' lk none none = Real.log R := by
    have h := integral_chi_prod (ν := circZ 0 R) hR
      (tame_circZ (R := R) (ε := R) (0 : ℂ) hR (by simp))
    have h1 : (circZ 0 R).real univ = 1 := probReal_univ
    rw [h1, one_mul] at h
    exact h
  have hP0a : ∀ a, pairInt m' lk none (some a) = (m a).real univ * Real.log R := fun a =>
    integral_chi_prod hR (ht a)
  have hPa0 : ∀ a, pairInt m' lk (some a) none = (m a).real univ * Real.log R := fun a => by
    rw [pairInt_swap' m' none (some a)]; exact hP0a a
  have hPab : ∀ a b, pairInt m' lk (some a) (some b) = pairInt m lk a b := fun _ _ => rfl
  have k1 : ∑ a, s' none * s' (some a) * pairInt m' lk none (some a) =
      -δ * Real.log R * (∑ a, s a * (m a).real univ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hs0, hsa, hP0a]; ring
  have k2 : ∑ a, s' (some a) * s' none * pairInt m' lk (some a) none =
      -δ * Real.log R * (∑ a, s a * (m a).real univ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hs0, hsa, hPa0]; ring
  have hE : energy s' m' lk = energy s m lk - δ ^ 2 * Real.log R := by
    unfold energy
    rw [Fintype.sum_option]
    simp only [Fintype.sum_option, Finset.sum_add_distrib]
    rw [k1, k2, ← hδ, hs0, hP00]
    simp only [hsa, hPab]
    ring
  have hneg' : 0 ≤ -energy s' m' lk := hneg
  linarith

/-! ### One plane with signed charges -/

/-- The trial potential `∑ j, w j * potC (ρ j)` (the paper's `-U^τ`, `τ = ∑ w j ρ j`). -/
noncomputable def trialPot {J : Type*} [Fintype J] (w : J → ℝ) (ρ : J → Measure ℂ) (x : ℂ) : ℝ :=
  ∑ j, w j * potC (ρ j) x

/-- The trial energy `∑ j j', w j w j' ∬ log ‖z - u‖ dρ_j dρ_j'` (the paper's `-I(τ)`). -/
noncomputable def trialEnergy {J : Type*} [Fintype J] (w : J → ℝ) (ρ : J → Measure ℂ) : ℝ :=
  ∑ j, ∑ j', w j * w j' * pairInt ρ lk j j'

/-- **Theorem A, steps 1 and 2, one plane.**  Signed charges `q i` at points `t i`, trial measures
`ρ j` with weights `w j` (trial `τ = ∑ w j ρ j`), scale `K`, smoothing `ε`, radius `R`.  If
like-signed points are distinct and opposite-signed points are `2 ε` apart then
`∑_{i ≠ i'} q i q i' log ‖t i - t i'‖ ≤ -(∑ q²) log ε + 2K ∑ q i trialPot (t i) + (smoothing error)
  - K² trialEnergy + K² δ² log R`, with `δ = (∑ q)/K - τ(ℂ)` the mass defect. -/
theorem signed_plane_bound {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
    (t : ι → ℂ) (q : ι → ℝ) (ρ : J → Measure ℂ) [∀ j, IsFiniteMeasure (ρ j)] (w : J → ℝ)
    {b A α R K ε : ℝ} (hρ : ∀ j, BallMajA (ρ j) b A α) (hK : 0 < K) (hε : 0 < ε) (hR : 0 < R)
    (hbR : b ≤ R) (htR : ∀ i, ‖t i‖ + ε ≤ R)
    (hpos : ∀ i i', i ≠ i' → 0 < q i * q i' → t i ≠ t i')
    (hneg : ∀ i i', i ≠ i' → q i * q i' < 0 → 2 * ε ≤ ‖t i - t i'‖) :
    ∑ i, ∑ i' ∈ Finset.univ.erase i, q i * q i' * Real.log ‖t i - t i'‖ ≤
      -(∑ i, q i ^ 2) * Real.log ε + 2 * K * ∑ i, q i * trialPot w ρ (t i)
        + 2 * K * ((∑ i, |q i|) * ((∑ j, |w j|) * (A * ε ^ α / α)))
        - K ^ 2 * trialEnergy w ρ
        + K ^ 2 * ((∑ i, q i) / K - ∑ j, w j * (ρ j).real univ) ^ 2 * Real.log R := by
  classical
  have hK0 : K ≠ 0 := hK.ne'
  let m : ι ⊕ J → Measure ℂ := Sum.elim (fun i => circZ (t i) ε) ρ
  let s : ι ⊕ J → ℝ := Sum.elim (fun i => q i / K) (fun j => -w j)
  have : ∀ a, IsFiniteMeasure (m a) := fun a => by
    rcases a with i | j
    · exact (inferInstance : IsFiniteMeasure (circZ (t i) ε))
    · exact (inferInstance : IsFiniteMeasure (ρ j))
  have ht : ∀ a, ∃ C, Tame (m a) R C := fun a => by
    rcases a with i | j
    · exact ⟨_, tame_circZ (t i) hε (htR i)⟩
    · exact ⟨_, tame_ball (hρ j) hbR⟩
  choose C hC using ht
  have hdef := energy_defect m s hR hC
  have hmassδ : ∑ a, s a * (m a).real univ =
      (∑ i, q i) / K - ∑ j, w j * (ρ j).real univ := by
    rw [Fintype.sum_sum_type]
    show ∑ i, q i / K * (circZ (t i) ε).real univ + ∑ j, -w j * (ρ j).real univ = _
    have h1 : ∀ i, (circZ (t i) ε).real univ = 1 := fun i => probReal_univ
    simp only [h1, mul_one, neg_mul, Finset.sum_neg_distrib, Finset.sum_div]
    ring
  rw [hmassδ] at hdef
  obtain ⟨L, hL⟩ : ∃ L : ι → ι → ℝ, ∀ i i', L i i' =
      ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂((circZ (t i) ε).prod (circZ (t i') ε)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ι → J → ℝ, ∀ i j, X i j =
      ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂((circZ (t i) ε).prod (ρ j)) :=
    ⟨_, fun _ _ => rfl⟩
  have hCC : ∀ i i', pairInt m lk (Sum.inl i) (Sum.inl i') = L i i' := fun i i' => by
    rw [hL]; rfl
  have hCJ : ∀ i j, pairInt m lk (Sum.inl i) (Sum.inr j) = X i j := fun i j => by
    rw [hX]; rfl
  have hJC : ∀ i j, pairInt m lk (Sum.inr j) (Sum.inl i) = X i j := fun i j => by
    rw [pairInt_swap' m (Sum.inl i) (Sum.inr j)]; exact hCJ i j
  have hJJ : ∀ j j', pairInt m lk (Sum.inr j) (Sum.inr j') = pairInt ρ lk j j' := fun _ _ => rfl
  have hsl : ∀ i, s (Sum.inl i) = q i / K := fun _ => rfl
  have hsr : ∀ j, s (Sum.inr j) = -w j := fun _ => rfl
  have hexp : energy s m lk =
      ∑ i, ∑ i', q i / K * (q i' / K) * L i i' + ∑ i, ∑ j, q i / K * (-w j) * X i j
        + ∑ j, ∑ i, -w j * (q i / K) * X i j + ∑ j, ∑ j', w j * w j' * pairInt ρ lk j j' := by
    unfold energy
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, hsl, hsr, hCC, hCJ, hJC, hJJ,
      neg_mul_neg]
    ring
  obtain ⟨SCC, hSCC⟩ : ∃ S : ℝ, S = ∑ i, ∑ i', q i * q i' * L i i' := ⟨_, rfl⟩
  obtain ⟨SCX, hSCX⟩ : ∃ S : ℝ, S = ∑ i, ∑ j, q i * w j * X i j := ⟨_, rfl⟩
  have e1 : ∑ i, ∑ i', q i / K * (q i' / K) * L i i' = 1 / K ^ 2 * SCC := by
    rw [hSCC]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by field_simp
  have e2 : ∑ i, ∑ j, q i / K * (-w j) * X i j + ∑ j, ∑ i, -w j * (q i / K) * X i j =
      -(2 / K) * SCX := by
    rw [hSCX]
    have hc : ∑ j, ∑ i, -w j * (q i / K) * X i j = ∑ i, ∑ j, -w j * (q i / K) * X i j :=
      Finset.sum_comm
    rw [hc, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp; ring
  rw [hexp, e1] at hdef
  have hdef2 : 1 / K ^ 2 * SCC + (∑ i, ∑ j, q i / K * (-w j) * X i j
      + ∑ j, ∑ i, -w j * (q i / K) * X i j) + trialEnergy w ρ ≤
      ((∑ i, q i) / K - ∑ j, w j * (ρ j).real univ) ^ 2 * Real.log R := by
    unfold trialEnergy; linarith
  rw [e2] at hdef2
  have hSCCle : SCC ≤ 2 * K * SCX - K ^ 2 * trialEnergy w ρ +
      K ^ 2 * ((∑ i, q i) / K - ∑ j, w j * (ρ j).real univ) ^ 2 * Real.log R := by
    have h2 := mul_le_mul_of_nonneg_left hdef2 (sq_nonneg K)
    have h3 : K ^ 2 * (1 / K ^ 2 * SCC + -(2 / K) * SCX + trialEnergy w ρ) =
        SCC - 2 * K * SCX + K ^ 2 * trialEnergy w ρ := by
      field_simp; ring
    rw [h3] at h2
    nlinarith [h2]
  -- the pair part
  have hLii : ∀ i, L i i = Real.log ε := fun i => by
    rw [hL]; exact pair_circZ_self (t i) hε (integrable_circZ_circZ _ _ hε)
  have hpair : ∀ i i', i ≠ i' → q i * q i' * Real.log ‖t i - t i'‖ ≤ q i * q i' * L i i' := by
    intro i i' hne
    rcases lt_trichotomy (q i * q i') 0 with hlt | heq | hgt
    · rw [hL]
      refine le_of_eq ?_
      rw [pair_circZ_circZ_eq (t i) (t i') hε (hneg i i' hne hlt)
        (integrable_circZ_circZ _ _ hε)]
    · rw [heq]; simp
    · rw [hL]
      exact mul_le_mul_of_nonneg_left (pair_circZ_circZ_ge (t i) (t i') hε (hpos i i' hne hgt)
        (integrable_circZ_circZ _ _ hε)) hgt.le
  have hsumL : ∑ i, ∑ i' ∈ Finset.univ.erase i, q i * q i' * Real.log ‖t i - t i'‖ ≤
      SCC - (∑ i, q i ^ 2) * Real.log ε := by
    calc ∑ i, ∑ i' ∈ Finset.univ.erase i, q i * q i' * Real.log ‖t i - t i'‖
        ≤ ∑ i, ∑ i' ∈ Finset.univ.erase i, q i * q i' * L i i' :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' hi' =>
            hpair i i' (Finset.ne_of_mem_erase hi').symm
      _ = ∑ i, (∑ i', q i * q i' * L i i' - q i * q i * L i i) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_erase_eq_sub (Finset.mem_univ i)
      _ = SCC - (∑ i, q i ^ 2) * Real.log ε := by
          rw [Finset.sum_sub_distrib, hSCC, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [hLii]; ring
  -- the cross part
  have hXb : ∀ i j, q i * w j * X i j ≤
      q i * w j * potC (ρ j) (t i) + |q i| * |w j| * (A * ε ^ α / α) := by
    intro i j
    have hxe : X i j = potC (ρ j) (t i) + ∫ u, regC (t i) ε u ∂(ρ j) := by
      rw [hX]; exact pair_circZ_sigma_eq (hρ j) (t i) hε
    have h0 : 0 ≤ ∫ u, regC (t i) ε u ∂(ρ j) := integral_nonneg fun u => regC_nonneg _ _ u
    have h1 : ∫ u, regC (t i) ε u ∂(ρ j) ≤ A * ε ^ α / α := integral_regC_le (hρ j) hε (t i)
    have h2 : q i * w j * ∫ u, regC (t i) ε u ∂(ρ j) ≤
        |q i * w j| * ∫ u, regC (t i) ε u ∂(ρ j) := mul_le_mul_of_nonneg_right (le_abs_self _) h0
    have h3 : |q i * w j| * ∫ u, regC (t i) ε u ∂(ρ j) ≤ |q i * w j| * (A * ε ^ α / α) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    rw [abs_mul] at h2 h3
    have h4 : q i * w j * X i j = q i * w j * potC (ρ j) (t i) +
        q i * w j * ∫ u, regC (t i) ε u ∂(ρ j) := by rw [hxe]; ring
    linarith
  have hSCXle : SCX ≤ ∑ i, q i * trialPot w ρ (t i) +
      (∑ i, |q i|) * ((∑ j, |w j|) * (A * ε ^ α / α)) := by
    have h5 : (∑ i, |q i|) * ((∑ j, |w j|) * (A * ε ^ α / α)) =
        ∑ i, ∑ j, |q i| * |w j| * (A * ε ^ α / α) := by
      rw [← mul_assoc, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    have h6 : ∑ i, q i * trialPot w ρ (t i) = ∑ i, ∑ j, q i * w j * potC (ρ j) (t i) := by
      unfold trialPot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h5, h6, hSCX, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hXb i j
  have h7 : 2 * K * SCX ≤ 2 * K * (∑ i, q i * trialPot w ρ (t i) +
      (∑ i, |q i|) * ((∑ j, |w j|) * (A * ε ^ α / α))) :=
    mul_le_mul_of_nonneg_left hSCXle (by positivity)
  nlinarith [hsumL, hSCCle, h7]

end CatalanCore.Decay.SignedEnergy
