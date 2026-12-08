module

public import CatalanCore.Decay.SignedEnergy

@[expose] public section

/-!
# Confluent pairs, the plane bound (DE-P1J, step 1 with the same-site convention)

`signed_plane_bound_conf` is `SignedEnergy.signed_plane_bound` with a relation `conf` of *confluent
pairs*: two particles at the same point whose pair factor is `ε` in place of `‖t i - t i'‖`
(EP-SPEC 2.1, the same-site convention).  The circle mean of two coincident circles of radius `ε`
is exactly `log ε` (the diagonal value `M_ε(a,a)`), so a confluent pair contributes exactly its
smoothed value and the right-hand side is the one of `signed_plane_bound`: no extra cost.
-/

open MeasureTheory Set Real Filter Topology CatalanCore.Zeta5.Energy
  CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy

namespace CatalanCore.Decay.Confluent

local notation "lk" => (fun z w : ℂ => Real.log ‖z - w‖)

open scoped Classical in
/-- **Theorem A, steps 1 and 2, one plane, with confluent pairs.**  Exactly `signed_plane_bound`,
except that the pairs `conf i i'` (two particles at one point) carry the factor `ε` instead of
`‖t i - t i'‖`; the right-hand side is unchanged. -/
theorem signed_plane_bound_conf {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
    (t : ι → ℂ) (q : ι → ℝ) (ρ : J → Measure ℂ) [∀ j, IsFiniteMeasure (ρ j)] (w : J → ℝ)
    {b A α R K ε : ℝ} (hρ : ∀ j, BallMajA (ρ j) b A α) (hK : 0 < K) (hε : 0 < ε) (hR : 0 < R)
    (hbR : b ≤ R) (htR : ∀ i, ‖t i‖ + ε ≤ R)
    (conf : ι → ι → Prop) (hconf : ∀ i i', conf i i' → i ≠ i' ∧ t i = t i')
    (hpos : ∀ i i', i ≠ i' → ¬ conf i i' → 0 < q i * q i' → t i ≠ t i')
    (hneg : ∀ i i', i ≠ i' → ¬ conf i i' → q i * q i' < 0 → 2 * ε ≤ ‖t i - t i'‖) :
    ∑ i, ∑ i' ∈ Finset.univ.erase i, q i * q i' *
        Real.log (if conf i i' then ε else ‖t i - t i'‖) ≤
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
  have hpair : ∀ i i', i ≠ i' → q i * q i' * Real.log (if conf i i' then ε else ‖t i - t i'‖) ≤
      q i * q i' * L i i' := by
    intro i i' hne
    by_cases hc : conf i i'
    · rw [if_pos hc]
      have heq := (hconf i i' hc).2
      have hLc : L i i' = Real.log ε := by rw [← hLii i, hL i i', hL i i, heq]
      rw [hLc]
    rw [if_neg hc]
    rcases lt_trichotomy (q i * q i') 0 with hlt | heq | hgt
    · rw [hL]
      refine le_of_eq ?_
      rw [pair_circZ_circZ_eq (t i) (t i') hε (hneg i i' hne hc hlt)
        (integrable_circZ_circZ _ _ hε)]
    · rw [heq]; simp
    · rw [hL]
      exact mul_le_mul_of_nonneg_left (pair_circZ_circZ_ge (t i) (t i') hε (hpos i i' hne hc hgt)
        (integrable_circZ_circZ _ _ hε)) hgt.le
  have hsumL : ∑ i, ∑ i' ∈ Finset.univ.erase i, q i * q i' *
        Real.log (if conf i i' then ε else ‖t i - t i'‖) ≤
      SCC - (∑ i, q i ^ 2) * Real.log ε := by
    calc ∑ i, ∑ i' ∈ Finset.univ.erase i, q i * q i' *
          Real.log (if conf i i' then ε else ‖t i - t i'‖)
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

end CatalanCore.Decay.Confluent
