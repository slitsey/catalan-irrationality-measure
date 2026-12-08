module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!# DF08 (trial), P3 (iv): one-sided Riemann sums on lattice points

`riemann_upper`: for `g = max(u - ρ·ind, 0)` with `u` continuous on the compact union `U` of the support
intervals and `ind` constant between the break points `P` (the endpoints of the support and of the probe
intervals), the sum of `g` over any lattice points of spacing `1/m` in `U` is `≤ m (∫_U g + δ)` for `m` large.
Cells containing a break point (at most `2 |P|` of them) are bounded by `B`; the other cells lie in `U` and
`g` varies by at most `ε` on them (uniform continuity of `u`). No envelope, no measurability of a supremum. -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Set Filter Function

theorem lattice_sep {o : ℝ} {m : ℕ} (hm : 0 < m) {q q' : ℝ} {j j' : ℤ} (hq : q = o + j / m)
    (hq' : q' = o + j' / m) (hne : q ≠ q') : 1 / (m : ℝ) ≤ |q - q'| := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hjj : j ≠ j' := by
    intro h; apply hne; rw [hq, hq', h]
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
    have : (1 : ℤ) ≤ |j - j'| := Int.one_le_abs (sub_ne_zero.mpr hjj)
    exact_mod_cast this
  have : q - q' = ((j : ℝ) - j') / m := by rw [hq, hq']; ring
  rw [this, abs_div, abs_of_pos hmR, le_div_iff₀ hmR]
  calc 1 / (m : ℝ) * m = 1 := by field_simp
    _ ≤ _ := h1

/-- The lattice points of spacing `1/m` in a window of length `1/m` are at most two. -/
theorem lattice_window {o : ℝ} {m : ℕ} (hm : 0 < m) (p : ℝ) :
    ∃ B : Finset ℝ, B.card ≤ 2 ∧ ∀ (q : ℝ) (j : ℤ), q = o + j / m → q ≤ p → p ≤ q + 1 / m → q ∈ B := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set J : ℤ := ⌊(m : ℝ) * (p - o)⌋ with hJ
  refine ⟨{o + ((J - 1 : ℤ) : ℝ) / m, o + (J : ℝ) / m}, Finset.card_le_two, fun q j hq h1 h2 => ?_⟩
  subst hq
  have e1 : (j : ℝ) ≤ m * (p - o) := by
    have h3 : (j : ℝ) / m ≤ p - o := by linarith
    rw [div_le_iff₀ hmR] at h3
    linarith
  have e2 : (m : ℝ) * (p - o) - 1 ≤ j := by
    have : p ≤ o + j / m + 1 / m := h2
    have h3 : (m : ℝ) * (p - o) ≤ m * (j / m + 1 / m) := by nlinarith [this]
    have : (m : ℝ) * (j / m + 1 / m) = j + 1 := by field_simp
    linarith
  have hj1 : j ≤ J := by
    rw [hJ]; exact Int.le_floor.mpr e1
  have hj2 : J - 1 ≤ j := by
    have : (J : ℝ) ≤ m * (p - o) := Int.floor_le _
    have : ((J - 1 : ℤ) : ℝ) ≤ j := by push_cast; linarith
    exact_mod_cast this
  have : j = J ∨ j = J - 1 := by omega
  rcases this with h | h
  · simp [h]
  · simp [h]



theorem riemann_core (L : List (ℝ × ℝ)) (P : Finset ℝ)
    (hP : ∀ iv ∈ L, iv.1 ∈ P ∧ iv.2 ∈ P) (u ind : ℝ → ℝ) (ρ o : ℝ)
    (hind_meas : Measurable ind) (hind : ∀ a b : ℝ, (∀ p ∈ P, p ∉ Icc a b) → ∀ s ∈ Icc a b,
      ∀ t ∈ Icc a b, ind s = ind t)
    {ε η B : ℝ} (hε : 0 ≤ ε) (hB0 : 0 ≤ B)
    (hUC : ∀ s ∈ (⋃ iv ∈ L, Icc iv.1 iv.2), ∀ t ∈ (⋃ iv ∈ L, Icc iv.1 iv.2),
      |s - t| < η → |u s - u t| ≤ ε)
    (hB : ∀ t ∈ (⋃ iv ∈ L, Icc iv.1 iv.2), max (u t - ρ * ind t) 0 ≤ B)
    (hgint : IntegrableOn (fun t => max (u t - ρ * ind t) 0) (⋃ iv ∈ L, Icc iv.1 iv.2))
    {m : ℕ} (hm : 0 < m) (hmη : 1 / (m : ℝ) < η) (S : Finset ℝ)
    (hS : ∀ q ∈ S, q ∈ (⋃ iv ∈ L, Icc iv.1 iv.2) ∧ ∃ j : ℤ, q = o + j / m) :
    ∑ q ∈ S, max (u q - ρ * ind q) 0 ≤
      m * ((∫ t in (⋃ iv ∈ L, Icc iv.1 iv.2), max (u t - ρ * ind t) 0) +
        ε * (volume (⋃ iv ∈ L, Icc iv.1 iv.2)).toReal) + 2 * P.card * B := by
  classical
  set U : Set ℝ := ⋃ iv ∈ L, Icc iv.1 iv.2 with hU
  set g : ℝ → ℝ := fun t => max (u t - ρ * ind t) 0 with hg
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hUm : MeasurableSet U := (List.finite_toSet L).measurableSet_biUnion fun _ _ => measurableSet_Icc
  have hUfin : volume U ≠ ⊤ := by
    have : IsCompact U := (List.finite_toSet L).isCompact_biUnion fun _ _ => isCompact_Icc
    exact this.measure_lt_top.ne
  have hg0 : ∀ t, 0 ≤ g t := fun t => le_max_right _ _
  set Pr : ℝ → Prop := fun q => ∃ p ∈ P, p ∈ Icc q (q + 1 / (m : ℝ)) with hPr
  rw [← Finset.sum_filter_add_sum_filter_not S Pr]
  -- the cells with a break point
  have hbad : ∑ q ∈ S.filter Pr, g q ≤ 2 * P.card * B := by
    have hwin : ∀ p : ℝ, ∃ Bp : Finset ℝ, Bp.card ≤ 2 ∧ ∀ (q : ℝ) (j : ℤ), q = o + j / m → q ≤ p →
        p ≤ q + 1 / m → q ∈ Bp := fun p => lattice_window hm p
    choose Bp hBp1 hBp2 using hwin
    have hsub : S.filter Pr ⊆ P.biUnion Bp := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqS, p, hp, hpq⟩ := hq
      obtain ⟨-, j, hj⟩ := hS q hqS
      exact Finset.mem_biUnion.mpr ⟨p, hp, hBp2 p q j hj hpq.1 hpq.2⟩
    have hcard : (S.filter Pr).card ≤ 2 * P.card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (by
        calc ∑ p ∈ P, (Bp p).card ≤ ∑ p ∈ P, 2 := Finset.sum_le_sum fun p _ => hBp1 p
          _ = 2 * P.card := by simp [mul_comm]))
    calc ∑ q ∈ S.filter Pr, g q ≤ ∑ q ∈ S.filter Pr, B :=
          Finset.sum_le_sum fun q hq => hB q (hS q (Finset.mem_filter.mp hq).1).1
      _ = (S.filter Pr).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * P.card * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
  -- the good cells
  have hgood : ∑ q ∈ S.filter (fun q => ¬ Pr q), g q ≤
      m * ((∫ t in U, g t) + ε * (volume U).toReal) := by
    set G := S.filter (fun q => ¬ Pr q) with hG
    have hGS : ∀ q ∈ G, q ∈ S ∧ ¬ Pr q := fun q hq => Finset.mem_filter.mp hq
    have hcell_sub : ∀ q ∈ G, Icc q (q + 1 / (m : ℝ)) ⊆ U := by
      intro q hq t ht
      obtain ⟨hqS, hnp⟩ := hGS q hq
      obtain ⟨hqU, -⟩ := hS q hqS
      obtain ⟨iv, hiv, hqiv⟩ := Set.mem_iUnion₂.mp hqU
      have hhi : iv.2 ∈ P := (hP iv hiv).2
      have : ¬ (iv.2 ∈ Icc q (q + 1 / (m : ℝ))) := fun h => hnp ⟨_, hhi, h⟩
      rw [mem_Icc] at this
      have h1 : q + 1 / (m : ℝ) < iv.2 := by
        by_contra hc; push_neg at hc; exact this ⟨hqiv.2, hc⟩
      exact Set.mem_iUnion₂.mpr ⟨iv, hiv, ⟨hqiv.1.trans ht.1, ht.2.trans h1.le⟩⟩
    have hgI : IntegrableOn (fun t => g t + ε) U := hgint.add (integrableOn_const hUfin)
    have hcell : ∀ q ∈ G, g q * (1 / (m : ℝ)) ≤ ∫ t in Ico q (q + 1 / (m : ℝ)), (g t + ε) := by
      intro q hq
      obtain ⟨hqS, hnp⟩ := hGS q hq
      obtain ⟨hqU, -⟩ := hS q hqS
      have hqm : q ∈ Icc q (q + 1 / (m : ℝ)) := ⟨le_rfl, by linarith⟩
      have hno : ∀ p ∈ P, p ∉ Icc q (q + 1 / (m : ℝ)) := fun p hp hpm => hnp ⟨p, hp, hpm⟩
      have hpt : ∀ t ∈ Ico q (q + 1 / (m : ℝ)), g q ≤ g t + ε := by
        intro t ht
        have ht' : t ∈ Icc q (q + 1 / (m : ℝ)) := ⟨ht.1, ht.2.le⟩
        have hind' : ind t = ind q := (hind q (q + 1 / m) hno q hqm t ht').symm
        have hut := hUC q hqU t (hcell_sub q hq ht') (by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
        rw [abs_le] at hut
        have hgt : u t - ρ * ind q ≤ g t := by rw [hg]; simp only; rw [hind']; exact le_max_left _ _
        show max (u q - ρ * ind q) 0 ≤ g t + ε
        refine max_le (by linarith [hut.1, hut.2]) (by linarith [hg0 t])
      have hmeas : MeasurableSet (Ico q (q + 1 / (m : ℝ))) := measurableSet_Ico
      have hfin : volume (Ico q (q + 1 / (m : ℝ))) ≠ ⊤ := by simp
      have hint : IntegrableOn (fun t => g t + ε) (Ico q (q + 1 / (m : ℝ))) :=
        hgI.mono_set (fun t ht => hcell_sub q hq ⟨ht.1, ht.2.le⟩)
      have := setIntegral_ge_of_const_le_real hmeas hfin hpt hint
      simpa [Measure.real, Real.volume_Ico] using this
    have hdisj : Set.Pairwise (↑G : Set ℝ) (Disjoint on fun q => Ico q (q + 1 / (m : ℝ))) := by
      intro q hq q' hq' hne
      show Disjoint _ _
      rw [Set.disjoint_left]
      intro t ht ht'
      obtain ⟨j, hj⟩ := (hS q (hGS q hq).1).2
      obtain ⟨j', hj'⟩ := (hS q' (hGS q' hq').1).2
      have := lattice_sep hm hj hj' hne
      have h1 : |q - q'| < 1 / (m : ℝ) := by
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
      linarith
    have hU1 : ∑ q ∈ G, ∫ t in Ico q (q + 1 / (m : ℝ)), (g t + ε) ≤ ∫ t in U, (g t + ε) := by
      rw [← integral_biUnion_finset G (fun q _ => measurableSet_Ico) hdisj
        (fun q hq => hgI.mono_set (fun t ht => hcell_sub q hq ⟨ht.1, ht.2.le⟩))]
      refine setIntegral_mono_set hgI (Filter.Eventually.of_forall fun t => by
        have := hg0 t; simp only [Pi.zero_apply]; linarith) (Filter.Eventually.of_forall ?_)
      intro t ht
      obtain ⟨q, hq, htq⟩ := Set.mem_iUnion₂.mp ht
      exact hcell_sub q hq ⟨htq.1, htq.2.le⟩
    have hU2 : ∫ t in U, (g t + ε) = (∫ t in U, g t) + ε * (volume U).toReal := by
      rw [integral_add hgint (integrableOn_const hUfin), setIntegral_const, smul_eq_mul, mul_comm]
      simp [Measure.real]
    have hsum : ∑ q ∈ G, g q * (1 / (m : ℝ)) ≤ (∫ t in U, g t) + ε * (volume U).toReal := by
      rw [← hU2]; exact (Finset.sum_le_sum hcell).trans hU1
    have : ∑ q ∈ G, g q = m * ∑ q ∈ G, g q * (1 / (m : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hsum hmR.le
  linarith [hbad, hgood]


/-- **P3 (iv), the Riemann sum.** `g = max(u - ρ·ind, 0)` with `u` continuous on the union `U` of the
support intervals and `ind ∈ [0,1]` constant between the break points `P`: for every `δ > 0`, for `m` large and
every set `S` of lattice points `o + j/m` of `U`, `∑_S g ≤ m (∫_U g + δ)`. -/
theorem riemann_upper (L : List (ℝ × ℝ)) (P : Finset ℝ)
    (hP : ∀ iv ∈ L, iv.1 ∈ P ∧ iv.2 ∈ P) (u ind : ℝ → ℝ) (ρ : ℝ) (o : ℕ → ℝ)
    (hu : ContinuousOn u (⋃ iv ∈ L, Icc iv.1 iv.2))
    (hind_meas : Measurable ind) (hind01 : ∀ t, 0 ≤ ind t ∧ ind t ≤ 1)
    (hind : ∀ a b : ℝ, (∀ p ∈ P, p ∉ Icc a b) → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ind s = ind t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ S : Finset ℝ,
      (∀ q ∈ S, q ∈ (⋃ iv ∈ L, Icc iv.1 iv.2) ∧ ∃ j : ℤ, q = o m + j / m) →
      ∑ q ∈ S, max (u q - ρ * ind q) 0 ≤
        m * ((∫ t in (⋃ iv ∈ L, Icc iv.1 iv.2), max (u t - ρ * ind t) 0) + δ) := by
  classical
  set U : Set ℝ := ⋃ iv ∈ L, Icc iv.1 iv.2 with hU
  have hUc : IsCompact U := (List.finite_toSet L).isCompact_biUnion fun _ _ => isCompact_Icc
  have hUm : MeasurableSet U := (List.finite_toSet L).measurableSet_biUnion fun _ _ => measurableSet_Icc
  have hUfin : volume U ≠ ⊤ := hUc.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn hu
  set B : ℝ := |C| + |ρ| with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ t ∈ U, max (u t - ρ * ind t) 0 ≤ B := by
    intro t ht
    refine max_le ?_ hB0
    have h1 := hC t ht
    have h2 : |ρ * ind t| ≤ |ρ| := by
      rw [abs_mul]
      have : |ind t| ≤ 1 := by rw [abs_of_nonneg (hind01 t).1]; exact (hind01 t).2
      nlinarith [abs_nonneg ρ]
    have h3 : u t ≤ |C| := by
      rw [Real.norm_eq_abs] at h1; exact (le_abs_self _).trans (h1.trans (le_abs_self C))
    have h4 := neg_abs_le (ρ * ind t)
    linarith
  have hgint : IntegrableOn (fun t => max (u t - ρ * ind t) 0) U := by
    have hm1 : AEStronglyMeasurable (fun t => max (u t - ρ * ind t) 0) (volume.restrict U) :=
      ((hu.aestronglyMeasurable hUm).sub (hind_meas.const_mul ρ).aestronglyMeasurable).sup
        aestronglyMeasurable_const
    refine (integrableOn_const hUfin (C := B)).mono' hm1 ?_
    refine (ae_restrict_iff' hUm).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact hB t ht
  set V : ℝ := (volume U).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set ε : ℝ := δ / (2 * (V + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hηU⟩ := Metric.uniformContinuousOn_iff.mp (hUc.uniformContinuousOn_of_continuous hu) ε hε0
  have hUC : ∀ s ∈ U, ∀ t ∈ U, |s - t| < η → |u s - u t| ≤ ε := fun s hs t ht h =>
    (hηU s hs t ht (by rwa [Real.dist_eq])).le.trans_eq' (by rw [Real.dist_eq])
  have hεV : ε * V ≤ δ / 2 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m ≥ M, max (1 / η) (4 * P.card * B / δ) < m :=
    ⟨⌈max (1 / η) (4 * P.card * B / δ)⌉₊ + 1, fun m hm => by
      have := Nat.le_ceil (max (1 / η) (4 * P.card * B / δ))
      have h2 : ((⌈max (1 / η) (4 * P.card * B / δ)⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at h2; linarith⟩
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with m hmM S hS
  have hmM' : M ≤ m := by omega
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbig := hM m hmM'
  have h1 : 1 / η < m := lt_of_le_of_lt (le_max_left _ _) hbig
  have h2 : 4 * P.card * B / δ < m := lt_of_le_of_lt (le_max_right _ _) hbig
  have hmη : 1 / (m : ℝ) < η := by
    rw [div_lt_iff₀ hmR]; rw [div_lt_iff₀ hη] at h1; linarith
  have h2' : 4 * P.card * B < m * δ := by rwa [div_lt_iff₀ hδ] at h2
  have := riemann_core L P hP u ind ρ (o m) hind_meas hind hε0.le hB0 hUC hB hgint hm hmη S hS
  have h5 : m * (ε * V) ≤ m * (δ / 2) := mul_le_mul_of_nonneg_left hεV hmR.le
  nlinarith

end CatalanCore.Uniform.Decay.Machine
