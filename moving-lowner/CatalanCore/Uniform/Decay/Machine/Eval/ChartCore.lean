module

public import CatalanCore.Uniform.Decay.Machine.Period.Lift
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-!# DF05 pw-assemble: the analytic core of the end charts (T8, T41)

Curve-free of the evaluator: two lemmas used by the chart theorems.
* `CurvePoly.branch_eq`: two continuous simple-root branches over a continuous base path that agree at one
  point agree on a connected parameter set (the proof of `lift_unique` without `value`/`phase`).
* `continuousOn_of_unique_root`: the unique root in a compact set of a continuous family is continuous
  (closed graph into a compact set): the chart branch `w(τ)` of a Krawczyk-certified `Q`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology

theorem CurvePoly.branch_eq {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) {z : ℝ → ℂ} (hz : Continuous z)
    {J : Set ℝ} (hJ : IsPreconnected J) {y₁ y₂ : ℝ → ℂ} (c₁ : ContinuousOn y₁ J) (c₂ : ContinuousOn y₂ J)
    (h₁ : ∀ t ∈ J, P.eval x (z t) (y₁ t) = 0) (h₂ : ∀ t ∈ J, P.eval x (z t) (y₂ t) = 0)
    (hs : ∀ t ∈ J, (P.pder .y).eval x (z t) (y₁ t) ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (h0 : y₁ t₀ = y₂ t₀) : ∀ t ∈ J, y₁ t = y₂ t := by
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ
  let g₁ : J → ℂ := fun t => y₁ t
  let g₂ : J → ℂ := fun t => y₂ t
  have hg₁ : Continuous g₁ := continuousOn_iff_continuous_domRestrict.mp c₁
  have hg₂ : Continuous g₂ := continuousOn_iff_continuous_domRestrict.mp c₂
  let S : Set J := {t | g₁ t = g₂ t}
  have hclosed : IsClosed S := isClosed_eq hg₁ hg₂
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U, hU, hinj⟩ := P.locallyInjective_of_dy x (z t) (y₁ t) (h₁ t t.2) (hs t t.2)
    have hc : Continuous fun u : J => ((z (u : ℝ), g₁ u) : ℂ × ℂ) :=
      (hz.comp continuous_subtypeVal).prodMk hg₁
    have hc2 : Continuous fun u : J => ((z (u : ℝ), g₂ u) : ℂ × ℂ) :=
      (hz.comp continuous_subtypeVal).prodMk hg₂
    have e1 : ∀ᶠ u : J in nhds t, ((z (u : ℝ), g₁ u) : ℂ × ℂ) ∈ U := hc.continuousAt.eventually_mem hU
    have e2 : ∀ᶠ u : J in nhds t, ((z (u : ℝ), g₂ u) : ℂ × ℂ) ∈ U :=
      hc2.continuousAt.eventually_mem (by
        have h2 : y₂ t = y₁ t := ht.symm
        show U ∈ nhds (z (t : ℝ), y₂ t)
        rw [h2]; exact hU)
    filter_upwards [e1, e2] with u hu1 hu2
    exact hinj _ _ _ hu1 hu2 (h₁ u u.2) (h₂ u u.2)
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨t₀, ht₀⟩, h0⟩
  intro t ht
  have : (⟨t, ht⟩ : J) ∈ S := by rw [huniv]; trivial
  exact this

/-- The unique root in a compact set of a continuous family is continuous in the parameter. -/
theorem continuousOn_of_unique_root {T D : Set ℂ} (hD : IsCompact D) {G : ℂ → ℂ → ℂ}
    (hG : Continuous fun p : ℂ × ℂ => G p.1 p.2) {w : ℂ → ℂ}
    (hw : ∀ τ ∈ T, w τ ∈ D ∧ G τ (w τ) = 0)
    (huniq : ∀ τ ∈ T, ∀ v ∈ D, G τ v = 0 → v = w τ) : ContinuousOn w T := by
  intro τ₀ hτ₀
  have hmem : ∀ᶠ τ in 𝓝[T] τ₀, w τ ∈ D := eventually_nhdsWithin_of_forall fun τ hτ => (hw τ hτ).1
  refine hD.tendsto_nhds_of_unique_mapClusterPt hmem ?_
  intro c hcD hc
  refine (huniq τ₀ hτ₀ c hcD ?_).symm.symm
  by_contra hne
  have hopen : IsOpen {p : ℂ × ℂ | G p.1 p.2 ≠ 0} := isOpen_ne_fun hG continuous_const
  have hV : {p : ℂ × ℂ | G p.1 p.2 ≠ 0} ∈ 𝓝 (τ₀, c) := hopen.mem_nhds hne
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hV
  have h1 : ∀ᶠ τ in 𝓝[T] τ₀, τ ∈ A := eventually_nhdsWithin_of_eventually_nhds hA
  have h2 : ∃ᶠ τ in 𝓝[T] τ₀, w τ ∈ B := hc.frequently hB
  obtain ⟨τ, hτB, hτ⟩ := (h2.and_eventually (h1.and self_mem_nhdsWithin)).exists
  exact (hAB (Set.mk_mem_prod hτ.1 hτB)) (hw τ hτ.2).2
/-- The analytic core of T8 for a finite chord end. The chart branch `w(τ)` is the unique root of `Q(τ, ·)` in
the compact `W`, for every `τ` in `T ⊇ [0, τ*]`; `Q` is the blow-up (`blowUp_eval`); the leg is
`z(t) = a + κ τ*^e (1-t)/(1-t₁)`; the tracked lift `s` meets the chart branch at `t₁` (the hand-off). Then
`(z, s)` converges, to `(a, y0)` unless `k = 0` and `w(0)` is not known to vanish. -/
theorem end_limit_core {n : ℕ} (P Q : CurvePoly n) (x : Fin n → ℝ) (N e k : ℕ) (he : 1 ≤ e) (a κ y0 : ℂ)
    (hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ N * Q.eval x τ w = P.eval x (a + κ * τ ^ e) (y0 + τ ^ k * w))
    {W T : Set ℂ} (hW : IsCompact W) (hT : ∀ τ ∈ T, ∃! w, w ∈ W ∧ Q.eval x τ w = 0)
    {τs : ℂ} (hτs : τs ≠ 0) (hseg : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → ((r : ℂ) * τs) ∈ T)
    {z : ℝ → ℂ} {t₁ : ℝ} (ht₁ : t₁ < 1)
    (hz : ∀ t, z t = a + κ * τs ^ e * (((1 - t) / (1 - t₁) : ℝ) : ℂ))
    {s : ℝ → ℂ} {t₀ : ℝ} (ht₀ : t₀ < t₁) (hsc : ContinuousOn s (Set.Ioo t₀ 1))
    (hsroot : ∀ t ∈ Set.Ioo t₀ 1, P.eval x (z t) (s t) = 0)
    (hsimple : ∀ t ∈ Set.Ioo t₀ 1, (P.pder .y).eval x (z t) (s t) ≠ 0)
    (hhand : ∃ v ∈ W, Q.eval x τs v = 0 ∧ s t₁ = y0 + τs ^ k * v) :
    ∃ y' : ℂ, Tendsto (fun t => (z t, s t)) (𝓝[<] 1) (𝓝 (a, y')) ∧
      ((1 ≤ k ∨ (0 ∈ W ∧ Q.eval x 0 0 = 0)) → y' = y0) := by
  classical
  have hsub : 0 < 1 - t₁ := by linarith
  -- the chart branch
  let w : ℂ → ℂ := fun τ => if h : ∃ v, v ∈ W ∧ Q.eval x τ v = 0 then Classical.choose h else 0
  have hw : ∀ τ ∈ T, w τ ∈ W ∧ Q.eval x τ (w τ) = 0 := by
    intro τ hτ
    obtain ⟨v, hv, _⟩ := hT τ hτ
    have h : ∃ v, v ∈ W ∧ Q.eval x τ v = 0 := ⟨v, hv⟩
    simp only [w, dif_pos h]
    exact Classical.choose_spec h
  have huniq : ∀ τ ∈ T, ∀ v ∈ W, Q.eval x τ v = 0 → v = w τ := by
    intro τ hτ v hv hq
    obtain ⟨v₀, _, hu⟩ := hT τ hτ
    exact (hu v ⟨hv, hq⟩).trans (hu (w τ) (hw τ hτ)).symm
  have hwc : ContinuousOn w T :=
    continuousOn_of_unique_root hW (G := fun τ v => Q.eval x τ v) (Q.continuous_eval x) hw huniq
  -- the parametrisation
  let u : ℝ → ℝ := fun t => (1 - t) / (1 - t₁)
  let ρ : ℝ → ℝ := fun t => (u t) ^ ((e : ℝ)⁻¹)
  let τ : ℝ → ℂ := fun t => ((ρ t : ℝ) : ℂ) * τs
  have hu0 : ∀ t, t ≤ 1 → 0 ≤ u t := fun t ht => div_nonneg (by linarith) hsub.le
  have hu1 : ∀ t, t₁ ≤ t → u t ≤ 1 := fun t ht => by
    show (1 - t) / (1 - t₁) ≤ 1
    rw [div_le_one hsub]; linarith
  have huc : Continuous u := by
    show Continuous fun t : ℝ => (1 - t) / (1 - t₁)
    fun_prop
  have hρc : Continuous ρ := (Real.continuous_rpow_const (by positivity)).comp huc
  have hρe : ∀ t, t ≤ 1 → (ρ t) ^ e = u t := fun t ht =>
    Real.rpow_inv_natCast_pow (hu0 t ht) (by omega)
  have hρ01 : ∀ t, t₁ ≤ t → t ≤ 1 → ρ t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t h1 h2
    refine ⟨Real.rpow_nonneg (hu0 t h2) _, ?_⟩
    exact Real.rpow_le_one (hu0 t h2) (hu1 t h1) (by positivity)
  have hρpos : ∀ t, t < 1 → 0 < ρ t := fun t ht =>
    Real.rpow_pos_of_pos (div_pos (by linarith) hsub) _
  have hρ1 : ρ 1 = 0 := by
    show (u 1) ^ ((e : ℝ)⁻¹) = 0
    have : u 1 = 0 := by simp [u]
    rw [this]; exact Real.zero_rpow (by positivity)
  have hρt₁ : ρ t₁ = 1 := by
    show (u t₁) ^ ((e : ℝ)⁻¹) = 1
    have : u t₁ = 1 := by show (1 - t₁) / (1 - t₁) = 1; exact div_self hsub.ne'
    rw [this]; exact Real.one_rpow _
  have hτT : ∀ t, t₁ ≤ t → t ≤ 1 → τ t ∈ T := fun t h1 h2 => hseg _ (hρ01 t h1 h2)
  have hzτ : ∀ t, t ≤ 1 → z t = a + κ * (τ t) ^ e := by
    intro t ht
    rw [hz t]
    show _ = a + κ * (((ρ t : ℝ) : ℂ) * τs) ^ e
    rw [mul_pow, ← Complex.ofReal_pow, hρe t ht]; ring
  -- the chart lift
  let yc : ℝ → ℂ := fun t => y0 + (τ t) ^ k * w (τ t)
  let J : Set ℝ := Set.Ico t₁ 1
  have hJsub : J ⊆ Set.Ioo t₀ 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hτc : Continuous τ := (Complex.continuous_ofReal.comp hρc).mul continuous_const
  have hyc : ContinuousOn yc J := by
    have h1 : ContinuousOn (fun t => w (τ t)) J :=
      hwc.comp hτc.continuousOn (fun t ht => hτT t ht.1 ht.2.le)
    exact continuousOn_const.add ((hτc.pow k).continuousOn.mul h1)
  have hycroot : ∀ t ∈ J, P.eval x (z t) (yc t) = 0 := by
    intro t ht
    have hτne : τ t ≠ 0 := mul_ne_zero (by exact_mod_cast (hρpos t ht.2).ne') hτs
    have := hblow (τ t) (w (τ t)) hτne
    rw [(hw _ (hτT t ht.1 ht.2.le)).2, mul_zero] at this
    rw [hzτ t ht.2.le]; exact this.symm
  have hzc : Continuous z := by
    have : z = fun t => a + κ * τs ^ e * (((1 - t) / (1 - t₁) : ℝ) : ℂ) := funext hz
    rw [this]; fun_prop
  have hJc : IsPreconnected J := isPreconnected_Ico
  have h0 : s t₁ = yc t₁ := by
    obtain ⟨v, hv, hq, hs⟩ := hhand
    have hτ₁ : τ t₁ = τs := by simp [τ, hρt₁]
    have hτsT : τs ∈ T := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    have := huniq τs hτsT v hv hq
    simp only [yc, hτ₁]; rw [hs, this]
  have hag := CurvePoly.branch_eq P x hzc hJc (hsc.mono hJsub) hyc
    (fun t ht => hsroot t (hJsub ht)) hycroot (fun t ht => hsimple t (hJsub ht)) (t₀ := t₁)
    ⟨le_rfl, ht₁⟩ h0
  -- limits
  have hnb : 𝓝[<] (1 : ℝ) ≤ 𝓟 (Set.Ioo t₁ 1) := by
    rw [le_principal_iff]; exact Ioo_mem_nhdsLT ht₁
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), s t = yc t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁) fun t ht => hag t ⟨ht.1.le, ht.2⟩
  have hτ0 : Tendsto τ (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto τ (𝓝 1) (𝓝 (τ 1)) := hτc.tendsto 1
    have h1 : τ 1 = 0 := by simp [τ, hρ1]
    rw [h1] at this; exact this.mono_left nhdsWithin_le_nhds
  have hτT' : ∀ᶠ t in 𝓝[<] (1 : ℝ), τ t ∈ T :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁) fun t ht => hτT t ht.1.le ht.2.le
  have hzlim : Tendsto z (𝓝[<] 1) (𝓝 a) := by
    have : Tendsto z (𝓝 1) (𝓝 (z 1)) := hzc.tendsto 1
    have h1 : z 1 = a := by simp [hz]
    rw [h1] at this; exact this.mono_left nhdsWithin_le_nhds
  have hw0 : (0 : ℂ) ∈ T := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hwlim : Tendsto (fun t => w (τ t)) (𝓝[<] 1) (𝓝 (w 0)) := by
    have hc : ContinuousWithinAt w T 0 := hwc 0 hw0
    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hτ0, hτT'⟩)
  obtain ⟨B, hB⟩ := hW.isBounded.exists_norm_le
  by_cases hk : 1 ≤ k
  · refine ⟨y0, ?_, fun _ => rfl⟩
    have hyl : Tendsto yc (𝓝[<] 1) (𝓝 y0) := by
      have hp : Tendsto (fun t => (τ t) ^ k) (𝓝[<] 1) (𝓝 0) := by
        have := ((continuous_pow k).tendsto (0 : ℂ)).comp hτ0
        simpa [Function.comp_def, zero_pow (by omega : k ≠ 0)] using this
      have hbd : ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖w (τ t)‖ ≤ B :=
        hτT'.mono fun t ht => hB _ (hw _ ht).1
      have : Tendsto (fun t => (τ t) ^ k * w (τ t)) (𝓝[<] 1) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : Tendsto (fun t => ‖(τ t) ^ k‖ * B) (𝓝[<] 1) (𝓝 0) := by
          simpa using hp.norm.mul_const B
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hbd.mono fun t ht => ?_) h2
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      simpa using tendsto_const_nhds.add this
    exact (hzlim.prodMk_nhds (hyl.congr' (hev.mono fun t ht => ht.symm)))
  · have hk0 : k = 0 := by omega
    refine ⟨y0 + w 0, ?_, ?_⟩
    · have hyl : Tendsto yc (𝓝[<] 1) (𝓝 (y0 + w 0)) := by
        simp only [yc, hk0, pow_zero, one_mul]
        exact tendsto_const_nhds.add hwlim
      exact hzlim.prodMk_nhds (hyl.congr' (hev.mono fun t ht => ht.symm))
    · rintro (h | ⟨hW0, hq0⟩)
      · omega
      · have := huniq 0 hw0 0 hW0 hq0
        simp [← this]
/-- The chart branch as a lift over `[t₁, 1)` (T41 core): continuous, a simple root of `P` over the leg, and
of the form `y0 + τ^k w` with `τ` in the `τ`-disc and `w` in the `w`-disc; at `t₁` it is the hand-off value. -/
theorem chart_branch {n : ℕ} (P Q : CurvePoly n) (x : Fin n → ℝ) (N e k : ℕ) (he : 1 ≤ e) (a κ y0 : ℂ)
    (hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ N * Q.eval x τ w = P.eval x (a + κ * τ ^ e) (y0 + τ ^ k * w))
    {W T : Set ℂ} (hW : IsCompact W) (hT : ∀ τ ∈ T, ∃! w, w ∈ W ∧ Q.eval x τ w = 0)
    (hsimple : ∀ τ ∈ T, ∀ w ∈ W, Q.eval x τ w = 0 → (Q.pder .y).eval x τ w ≠ 0)
    {τs : ℂ} (hτs : τs ≠ 0) (hseg : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → ((r : ℂ) * τs) ∈ T)
    {z : ℝ → ℂ} {t₁ : ℝ} (ht₁ : t₁ < 1)
    (hz : ∀ t, z t = a + κ * τs ^ e * (((1 - t) / (1 - t₁) : ℝ) : ℂ)) :
    ∃ yc : ℝ → ℂ, ContinuousOn yc (Set.Ico t₁ 1) ∧
      (∀ t ∈ Set.Ico t₁ 1, P.eval x (z t) (yc t) = 0) ∧
      (∀ t ∈ Set.Ico t₁ 1, (P.pder .y).eval x (z t) (yc t) ≠ 0) ∧
      (∀ t ∈ Set.Ico t₁ 1, ∃ τ ∈ T, τ ≠ 0 ∧ z t = a + κ * τ ^ e ∧ (∃ r : ℝ, 0 < r ∧ τ = (r : ℂ) * τs) ∧
        ∃ w ∈ W, Q.eval x τ w = 0 ∧ yc t = y0 + τ ^ k * w) ∧
      (∃ v ∈ W, Q.eval x τs v = 0 ∧ yc t₁ = y0 + τs ^ k * v) := by
  classical
  have hsub : 0 < 1 - t₁ := by linarith
  let w : ℂ → ℂ := fun τ => if h : ∃ v, v ∈ W ∧ Q.eval x τ v = 0 then Classical.choose h else 0
  have hw : ∀ τ ∈ T, w τ ∈ W ∧ Q.eval x τ (w τ) = 0 := by
    intro τ hτ
    obtain ⟨v, hv, _⟩ := hT τ hτ
    have h : ∃ v, v ∈ W ∧ Q.eval x τ v = 0 := ⟨v, hv⟩
    simp only [w, dif_pos h]
    exact Classical.choose_spec h
  have huniq : ∀ τ ∈ T, ∀ v ∈ W, Q.eval x τ v = 0 → v = w τ := by
    intro τ hτ v hv hq
    obtain ⟨v₀, _, hu⟩ := hT τ hτ
    exact (hu v ⟨hv, hq⟩).trans (hu (w τ) (hw τ hτ)).symm
  have hwc : ContinuousOn w T :=
    continuousOn_of_unique_root hW (G := fun τ v => Q.eval x τ v) (Q.continuous_eval x) hw huniq
  let u : ℝ → ℝ := fun t => (1 - t) / (1 - t₁)
  let ρ : ℝ → ℝ := fun t => (u t) ^ ((e : ℝ)⁻¹)
  let τ : ℝ → ℂ := fun t => ((ρ t : ℝ) : ℂ) * τs
  have hu0 : ∀ t, t ≤ 1 → 0 ≤ u t := fun t ht => div_nonneg (by linarith) hsub.le
  have hu1 : ∀ t, t₁ ≤ t → u t ≤ 1 := fun t ht => by
    show (1 - t) / (1 - t₁) ≤ 1
    rw [div_le_one hsub]; linarith
  have huc : Continuous u := by
    show Continuous fun t : ℝ => (1 - t) / (1 - t₁)
    fun_prop
  have hρc : Continuous ρ := (Real.continuous_rpow_const (by positivity)).comp huc
  have hρe : ∀ t, t ≤ 1 → (ρ t) ^ e = u t := fun t ht =>
    Real.rpow_inv_natCast_pow (hu0 t ht) (by omega)
  have hρ01 : ∀ t, t₁ ≤ t → t ≤ 1 → ρ t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t h1 h2
    refine ⟨Real.rpow_nonneg (hu0 t h2) _, ?_⟩
    exact Real.rpow_le_one (hu0 t h2) (hu1 t h1) (by positivity)
  have hρpos : ∀ t, t < 1 → 0 < ρ t := fun t ht =>
    Real.rpow_pos_of_pos (div_pos (by linarith) hsub) _
  have hρt₁ : ρ t₁ = 1 := by
    show (u t₁) ^ ((e : ℝ)⁻¹) = 1
    have : u t₁ = 1 := by show (1 - t₁) / (1 - t₁) = 1; exact div_self hsub.ne'
    rw [this]; exact Real.one_rpow _
  have hτT : ∀ t, t₁ ≤ t → t ≤ 1 → τ t ∈ T := fun t h1 h2 => hseg _ (hρ01 t h1 h2)
  have hzτ : ∀ t, t ≤ 1 → z t = a + κ * (τ t) ^ e := by
    intro t ht
    rw [hz t]
    show _ = a + κ * (((ρ t : ℝ) : ℂ) * τs) ^ e
    rw [mul_pow, ← Complex.ofReal_pow, hρe t ht]; ring
  have hτc : Continuous τ := (Complex.continuous_ofReal.comp hρc).mul continuous_const
  refine ⟨fun t => y0 + (τ t) ^ k * w (τ t), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun t => w (τ t)) (Set.Ico t₁ 1) :=
      hwc.comp hτc.continuousOn (fun t ht => hτT t ht.1 ht.2.le)
    exact continuousOn_const.add ((hτc.pow k).continuousOn.mul h1)
  · intro t ht
    have hτne : τ t ≠ 0 := mul_ne_zero (by exact_mod_cast (hρpos t ht.2).ne') hτs
    have := hblow (τ t) (w (τ t)) hτne
    rw [(hw _ (hτT t ht.1 ht.2.le)).2, mul_zero] at this
    rw [hzτ t ht.2.le]; exact this.symm
  · intro t ht
    have hτne : τ t ≠ 0 := mul_ne_zero (by exact_mod_cast (hρpos t ht.2).ne') hτs
    have hTt := hτT t ht.1 ht.2.le
    obtain ⟨hwW, hwq⟩ := hw _ hTt
    have hQw := hsimple _ hTt _ hwW hwq
    -- differentiate `blowUp_eval` in `w`
    set τt := τ t with hτt
    set y1 := y0 + τt ^ k * w τt with hy1
    have hd1 : HasDerivAt (fun v : ℂ => τt ^ N * Q.eval x τt v) (τt ^ N * (Q.pder .y).eval x τt (w τt)) (w τt) :=
      (Q.hasDerivAt_eval_y x τt (w τt)).const_mul _
    have hd2 : HasDerivAt (fun v : ℂ => P.eval x (a + κ * τt ^ e) (y0 + τt ^ k * v))
        ((P.pder .y).eval x (a + κ * τt ^ e) y1 * τt ^ k) (w τt) := by
      have hin : HasDerivAt (fun v : ℂ => y0 + τt ^ k * v) (τt ^ k) (w τt) := by
        simpa using ((hasDerivAt_id (w τt)).const_mul (τt ^ k)).const_add y0
      exact (P.hasDerivAt_eval_y x (a + κ * τt ^ e) y1).comp (w τt) hin
    have heq : (fun v : ℂ => τt ^ N * Q.eval x τt v) =
        fun v : ℂ => P.eval x (a + κ * τt ^ e) (y0 + τt ^ k * v) :=
      funext fun v => hblow τt v hτne
    rw [heq] at hd1
    have := hd1.unique hd2
    intro hP
    rw [hzτ t ht.2.le, ← hτt] at hP
    rw [hP, zero_mul] at this
    exact mul_ne_zero (pow_ne_zero _ hτne) hQw this
  · intro t ht
    have hτne : τ t ≠ 0 := mul_ne_zero (by exact_mod_cast (hρpos t ht.2).ne') hτs
    exact ⟨τ t, hτT t ht.1 ht.2.le, hτne, hzτ t ht.2.le, ⟨ρ t, hρpos t ht.2, rfl⟩, w (τ t),
      (hw _ (hτT t ht.1 ht.2.le)).1, (hw _ (hτT t ht.1 ht.2.le)).2, rfl⟩
  · have hτ₁ : τ t₁ = τs := by simp [τ, hρt₁]
    have hτsT : τs ∈ T := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨w τs, (hw τs hτsT).1, (hw τs hτsT).2, by simp only [hτ₁]⟩

end CatalanCore.Uniform.Decay.Machine
