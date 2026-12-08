module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!# DF05 pw-assemble: the substitution `t ↦ ρ = ((1-t)/c)^{1/e}` for the chart tail integral

`∫_{t₁}^{1-ε} ĝ(ρ(t)) ρ'(t) dt = -∫_{δ_ε}^1 ĝ(ρ) dρ`, `δ_ε = (ε/c)^{1/e}`, for `ĝ` continuous on `(0, 1]`.
Proved by the fundamental theorem of calculus on the primitive of `ĝ` (no change-of-variables theorem).
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology MeasureTheory intervalIntegral

noncomputable def tailRho (e : ℕ) (c t : ℝ) : ℝ := ((1 - t) / c) ^ ((e : ℝ)⁻¹)

noncomputable def tailRhoD (e : ℕ) (c t : ℝ) : ℝ :=
  ((-1 : ℝ) / c) * (e : ℝ)⁻¹ * ((1 - t) / c) ^ ((e : ℝ)⁻¹ - 1)

theorem tailRho_hasDerivAt {e : ℕ} (he : 0 < e) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t < 1) :
    HasDerivAt (tailRho e c) (tailRhoD e c t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (1 - s) / c) ((-1 : ℝ) / c) t :=
    ((hasDerivAt_id t).const_sub 1).div_const c
  have hne : (1 - t) / c ≠ 0 := (div_pos (by linarith) hc).ne'
  have := h1.rpow_const (p := (e : ℝ)⁻¹) (Or.inl hne)
  exact this

theorem tailRho_mem {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {t : ℝ} (h1 : t₁ ≤ t)
    (h2 : t < 1) : tailRho e c t ∈ Set.Ioc (0 : ℝ) 1 := by
  have hu : 0 < (1 - t) / c := div_pos (by linarith) hc
  refine ⟨Real.rpow_pos_of_pos hu _, ?_⟩
  refine Real.rpow_le_one hu.le ?_ (by positivity)
  rw [div_le_one hc]; linarith

theorem tail_cov {e : ℕ} (he : 0 < e) {c t₁ : ℝ} (hc : 0 < c) (hct : c = 1 - t₁) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Ioc 0 1)) {G : ℝ → ℂ}
    (hG : ∀ t ∈ Set.Ico t₁ 1, G t = (tailRhoD e c t : ℂ) * g (tailRho e c t)) {ε : ℝ} (hε0 : 0 < ε)
    (hεc : ε < c) :
    ∫ t in t₁..(1 - ε), G t = -∫ ρ in ((ε / c) ^ ((e : ℝ)⁻¹))..1, g ρ := by
  have hint : ∀ a b : ℝ, a ∈ Set.Ioc (0 : ℝ) 1 → b ∈ Set.Ioc (0 : ℝ) 1 → IntervalIntegrable g volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable (hg.mono ?_)
    exact fun r hr => by
      rw [Set.mem_uIcc] at hr
      rcases hr with hr | hr
      · exact ⟨lt_of_lt_of_le ha.1 hr.1, le_trans hr.2 hb.2⟩
      · exact ⟨lt_of_lt_of_le hb.1 hr.1, le_trans hr.2 ha.2⟩
  set δ := (ε / c) ^ ((e : ℝ)⁻¹) with hδ
  have hδpos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε0 hc) _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one (div_pos hε0 hc).le (by rw [div_le_one hc]; linarith) (by positivity)
  have h1mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hδmem : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hδpos, hδ1⟩
  set Ψ : ℝ → ℂ := fun r => ∫ s in (1 : ℝ)..r, g s with hΨ
  have hΨcont : ContinuousOn Ψ (Set.uIcc δ 1) :=
    intervalIntegral.continuousOn_primitive_interval' (hint δ 1 hδmem h1mem) (by simp)
  have hΨd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ψ (g r) r := by
    intro r hr
    have hnh : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 r := Ioo_mem_nhds hr.1 hr.2
    have hcont : ContinuousOn g (Set.Ioo 0 1) := hg.mono Set.Ioo_subset_Ioc_self
    exact intervalIntegral.integral_hasDerivAt_right (hint 1 r h1mem ⟨hr.1, hr.2.le⟩)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hcont.continuousAt hnh)
  have hab : t₁ ≤ 1 - ε := by linarith
  have hρc : ContinuousOn (tailRho e c) (Set.Icc t₁ (1 - ε)) := by
    unfold tailRho
    refine ContinuousOn.rpow_const (by fun_prop) (fun t ht => Or.inl ?_)
    exact (div_pos (by linarith [ht.2]) hc).ne'
  have hρDc : ContinuousOn (tailRhoD e c) (Set.Icc t₁ (1 - ε)) := by
    unfold tailRhoD
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.rpow_const (by fun_prop) (fun t ht => Or.inl ?_)
    exact (div_pos (by linarith [ht.2]) hc).ne'
  have hmaps : ∀ t ∈ Set.Icc t₁ (1 - ε), tailRho e c t ∈ Set.Icc δ 1 := by
    intro t ht
    have hu : 0 < (1 - t) / c := div_pos (by linarith [ht.2]) hc
    refine ⟨?_, (tailRho_mem he hc hct ht.1 (by linarith [ht.2])).2⟩
    refine Real.rpow_le_rpow (div_pos hε0 hc).le ?_ (by positivity)
    rw [div_le_div_iff_of_pos_right hc]; linarith [ht.2]
  have hmapsIoc : ∀ t ∈ Set.Icc t₁ (1 - ε), tailRho e c t ∈ Set.Ioc (0 : ℝ) 1 := fun t ht =>
    tailRho_mem he hc hct ht.1 (by linarith [ht.2])
  have hHc : ContinuousOn (fun t => Ψ (tailRho e c t)) (Set.Icc t₁ (1 - ε)) := by
    refine hΨcont.comp hρc (fun t ht => ?_)
    rw [Set.uIcc_of_le hδ1]; exact hmaps t ht
  have hHd : ∀ t ∈ Set.Ioo t₁ (1 - ε), HasDerivAt (fun t => Ψ (tailRho e c t))
      ((tailRhoD e c t : ℂ) * g (tailRho e c t)) t := by
    intro t ht
    have hlt : tailRho e c t < 1 := by
      have hu : 0 < (1 - t) / c := div_pos (by linarith [ht.2]) hc
      refine Real.rpow_lt_one hu.le ?_ (by positivity)
      rw [div_lt_one hc]; linarith [ht.1]
    have hmem := tailRho_mem he hc hct ht.1.le (by linarith [ht.2])
    have h1 := hΨd (tailRho e c t) ⟨hmem.1, hlt⟩
    have h2 := tailRho_hasDerivAt he hc (t := t) (by linarith [ht.2])
    have := h1.scomp t h2
    rw [Complex.real_smul] at this
    exact this
  have hf'c : ContinuousOn (fun t => (tailRhoD e c t : ℂ) * g (tailRho e c t)) (Set.Icc t₁ (1 - ε)) := by
    refine (Complex.continuous_ofReal.comp_continuousOn hρDc).mul ?_
    exact hg.comp hρc hmapsIoc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hHc hHd
    (hf'c.intervalIntegrable_of_Icc hab)
  have hcongr : ∫ t in t₁..(1 - ε), G t = ∫ t in t₁..(1 - ε), (tailRhoD e c t : ℂ) * g (tailRho e c t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hab] at ht
    exact hG t ⟨ht.1, by linarith [ht.2]⟩
  rw [hcongr, hFTC]
  have e1 : tailRho e c (1 - ε) = δ := by
    unfold tailRho; rw [sub_sub_cancel]
  have e2 : tailRho e c t₁ = 1 := by
    unfold tailRho
    have : (1 - t₁) / c = 1 := by rw [hct]; exact div_self (by rw [← hct]; exact hc.ne')
    rw [this, Real.one_rpow]
  simp only [e1, e2]
  have : Ψ 1 = 0 := by simp [hΨ]
  rw [this, sub_zero, ← intervalIntegral.integral_symm]


/-- The tail integrand identity: `F''(z, y) · velocity = ρ'(t) · ĝ(ρ)` in the chart variable. -/
theorem tail_alg {e Nn Nd q extra : ℕ} (he : 1 ≤ e) (hnat : Nn + (e - 1) + q = Nd + extra)
    {τs κ bn bd : ℂ} {ρ c : ℝ} (hτ : τs ≠ 0) (hρ : 0 < ρ) (hc : 0 < c) (hbd : bd ≠ 0) :
    ((((ρ : ℂ) * τs) ^ Nn * bn) / (((ρ : ℂ) * τs) ^ Nd * bd)) * (-(κ * τs ^ e) / (c : ℂ)) =
      (((-1 / c) * (1 / (e : ℝ)) * (ρ / ρ ^ e) : ℝ) : ℂ) *
        (τs * ((((ρ : ℂ) * τs) ^ q)⁻¹) *
          (((ρ : ℂ) * τs) ^ extra * ((e : ℂ) * κ) * (bn / bd))) := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hX : (ρ : ℂ) * τs ≠ 0 := mul_ne_zero hρc hτ
  have hextra : ((ρ : ℂ) * τs) ^ extra =
      ((ρ : ℂ) * τs) ^ Nn * ((ρ : ℂ) * τs) ^ e' * ((ρ : ℂ) * τs) ^ q / ((ρ : ℂ) * τs) ^ Nd := by
    rw [eq_div_iff (pow_ne_zero _ hX), ← pow_add, ← pow_add, ← pow_add]
    congr 1
    simp at hnat; omega
  rw [hextra]
  push_cast
  have he0 : ((e' + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e'
  push_cast at he0 ⊢
  field_simp
  ring

end CatalanCore.Uniform.Decay.Machine.Eval
