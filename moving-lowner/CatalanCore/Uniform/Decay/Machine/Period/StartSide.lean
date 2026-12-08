module

public import CatalanCore.Uniform.Decay.Machine.Period
public import CatalanCore.Uniform.Decay.Machine.Eval.Poly

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 side: which sheet leaves an integrable branch start (SIDE.md, analytic core)

Abstract in the chart datum. For a lift of a leg `z(t) = a + κ t` whose root `y(t) = y₀ + τ^k w(t)` (`τ = t^{1/e}`),
the blown-up polynomial `Q(τ, w)` has nominal leading coefficient `≠ 0` at `τ = 0` (`RootCover.check`), so `w` is
bounded; its limit points are roots of `Q(0, ·)`, which are simple, so `w` converges to one root `w₀`; and the
increment of `F'`, `H(τ) = value(τ^e)`, has the derivative `G(τ, w(τ)) → G(0, w₀)`, so `H = C + g τ + o(τ)`.
No analytic branches `w_j(τ)`, no root counting: completeness is the nominal degree.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open Filter Topology

/-! ## Calculus: a function whose derivative has a limit -/

/-- If `H' = G` on `(0, δ)` and `G → g` at `0⁺`, then `H` has a limit `C` and `H = C + g τ + o(τ)`. -/
theorem expansion_of_deriv_tendsto {H G : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) {g : ℂ}
    (hd : ∀ τ ∈ Set.Ioo (0 : ℝ) δ, HasDerivAt H (G τ) τ)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 g)) :
    ∃ C : ℂ, Tendsto H (𝓝[>] 0) (𝓝 C) ∧ Tendsto (fun τ => (H τ - C) / (τ : ℂ)) (𝓝[>] 0) (𝓝 g) := by
  set K : ℝ → ℂ := fun τ => H τ - g * (τ : ℂ) with hK
  have hKd : ∀ τ ∈ Set.Ioo (0 : ℝ) δ, HasDerivAt K (G τ - g) τ := by
    intro τ hτ
    have h1 := hd τ hτ
    have h2 : HasDerivAt (fun τ : ℝ => g * (τ : ℂ)) g τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul g
    exact h1.sub h2
  -- the Lipschitz estimate near zero
  have hlip : ∀ ε : ℝ, 0 < ε → ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ a ∈ Set.Ioo (0 : ℝ) δ', ∀ b ∈ Set.Ioo (0 : ℝ) δ',
      ‖K b - K a‖ ≤ ε * ‖b - a‖ := by
    intro ε hε
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖G τ - g‖ ≤ ε := by
      have := hG.sub_const g
      have h0 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖G τ - g‖ < ε := by
        have := (Metric.tendsto_nhds.1 (hG)) ε hε
        filter_upwards [this] with τ hτ using by simpa [dist_eq_norm] using hτ
      exact h0.mono fun τ h => h.le
    obtain ⟨d1, hd1, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    refine ⟨min d1 δ, lt_min (by simpa using hd1) hδ, min_le_right _ _, fun a ha b hb => ?_⟩
    have hs : Set.Ioo (0 : ℝ) (min d1 δ) ⊆ Set.Ioo (0 : ℝ) δ := Set.Ioo_subset_Ioo_right (min_le_right _ _)
    have hconv : Convex ℝ (Set.Ioo (0 : ℝ) (min d1 δ)) := convex_Ioo _ _
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := K) (f' := fun τ => G τ - g) (C := ε)
      (fun τ hτ => (hKd τ (hs hτ)).hasDerivWithinAt)
      (fun τ hτ => hsub ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩) ha hb
  -- Cauchy at 0
  have hcau : Cauchy (map K (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ', hδ', -, hl⟩ := hlip 1 one_pos
    set η : ℝ := min δ' (ε / 2) with hη
    have hηpos : 0 < η := lt_min hδ' (by positivity)
    refine ⟨K '' Set.Ioo 0 η, ?_, ?_⟩
    · exact Filter.mem_map.2 (mem_of_superset (Ioo_mem_nhdsGT hηpos) (fun τ hτ => ⟨τ, hτ, rfl⟩))
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have ha' : a ∈ Set.Ioo (0 : ℝ) δ' := ⟨ha.1, lt_of_lt_of_le ha.2 (min_le_left _ _)⟩
      have hb' : b ∈ Set.Ioo (0 : ℝ) δ' := ⟨hb.1, lt_of_lt_of_le hb.2 (min_le_left _ _)⟩
      have h1 := hl a ha' b hb'
      have h2 : ‖b - a‖ < ε / 2 := by
        rw [Real.norm_eq_abs, abs_lt]
        have := min_le_right δ' (ε / 2)
        constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      rw [dist_eq_norm]
      calc ‖K a - K b‖ = ‖K b - K a‖ := norm_sub_rev _ _
        _ ≤ 1 * ‖b - a‖ := h1
        _ < ε := by linarith
  obtain ⟨C, hC⟩ := cauchy_map_iff_exists_tendsto.1 hcau
  have hHC : Tendsto H (𝓝[>] 0) (𝓝 C) := by
    have h2 : Tendsto (fun τ : ℝ => g * (τ : ℂ)) (𝓝[>] 0) (𝓝 (g * ((0 : ℝ) : ℂ))) :=
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    have := hC.add h2
    simp only [Complex.ofReal_zero, mul_zero, add_zero] at this
    refine this.congr (fun τ => ?_)
    simp [hK]
  refine ⟨C, hHC, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ', hδ', -, hl⟩ := hlip (ε / 2) (by positivity)
  have hbound : ∀ b ∈ Set.Ioo (0 : ℝ) δ', ‖K b - C‖ ≤ ε / 2 * b := by
    intro b hb
    have hle : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖K b - K a‖ ≤ ε / 2 * ‖b - a‖ := by
      filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
      have := hl a ⟨ha.1, ha.2.trans hb.2⟩ b hb
      exact this
    have hlim : Tendsto (fun a => ‖K b - K a‖) (𝓝[>] 0) (𝓝 ‖K b - C‖) :=
      (tendsto_const_nhds.sub hC).norm
    have hlim2 : Tendsto (fun a : ℝ => ε / 2 * ‖b - a‖) (𝓝[>] 0) (𝓝 (ε / 2 * ‖b - 0‖)) :=
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub tendsto_id).norm)).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto hlim hlim2 hle
    simpa [abs_of_pos hb.1] using this
  filter_upwards [Ioo_mem_nhdsGT hδ'] with b hb
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  have e1 : (H b - C) / (b : ℂ) - g = (K b - C) / (b : ℂ) := by
    simp only [hK]; field_simp; ring
  rw [dist_eq_norm, e1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb.1,
    div_lt_iff₀ hb.1]
  have := hbound b hb
  nlinarith [hb.1]


/-! ## The blown-up polynomial: bounded roots, convergence to a root of `Q(0, ·)` -/

namespace CurvePoly

variable {n : ℕ}

/-- The reversed polynomial `u^D Q(τ, 1/u)`, as a polynomial in `u`. -/
noncomputable def revEval (Q : CurvePoly n) (x : Fin n → ℝ) (p : ℂ × ℂ) : ℂ :=
  ∑ k : Fin (Q.deg + 1), cpolyAt (Q.coeff k) x p.1 * p.2 ^ (Q.deg - (k : ℕ))

theorem continuous_revEval (Q : CurvePoly n) (x : Fin n → ℝ) : Continuous (Q.revEval x) :=
  continuous_finsetSum _ fun k _ =>
    ((continuous_cpolyAt_z _ x).comp continuous_fst).mul (continuous_snd.pow _)

theorem eval_eq_revEval (Q : CurvePoly n) (x : Fin n → ℝ) (τ w : ℂ) (hw : w ≠ 0) :
    Q.eval x τ w = w ^ Q.deg * Q.revEval x (τ, w⁻¹) := by
  unfold CurvePoly.eval revEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ Q.deg := Nat.lt_succ_iff.1 k.2
  have h1 : w ^ Q.deg = w ^ (k : ℕ) * w ^ (Q.deg - (k : ℕ)) := by rw [← pow_add]; congr 1; omega
  simp only [inv_pow]
  rw [h1]
  field_simp

theorem revEval_zero (Q : CurvePoly n) (x : Fin n → ℝ) : Q.revEval x (0, 0) = cpolyAt Q.lead x 0 := by
  unfold revEval
  rw [Finset.sum_eq_single (Fin.last Q.deg)]
  · simp [CurvePoly.lead]
  · intro k _ hk
    have : (k : ℕ) < Q.deg := by
      have := k.2
      have h2 : (k : ℕ) ≠ Q.deg := fun h => hk (Fin.ext (by simpa using h))
      omega
    simp [Nat.sub_ne_zero_of_lt this]
  · simp

/-- All roots of `Q(τ, ·)` are bounded for `τ` near `0` when the nominal leading coefficient is `≠ 0` at `τ = 0`. -/
theorem eventually_roots_bounded (Q : CurvePoly n) (x : Fin n → ℝ) (hlead : cpolyAt Q.lead x 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ τ in 𝓝 (0 : ℂ), ∀ w : ℂ, R ≤ ‖w‖ → Q.eval x τ w ≠ 0 := by
  have hne : Q.revEval x (0, 0) ≠ 0 := by rw [revEval_zero]; exact hlead
  have hev : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), Q.revEval x p ≠ 0 :=
    (Q.continuous_revEval x).continuousAt.eventually_ne hne
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨2 / r, by positivity, ?_⟩
  filter_upwards [hA] with τ hτ w hw
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    have : 0 < 2 / r := by positivity
    linarith
  rw [eval_eq_revEval Q x τ w hw0]
  refine mul_ne_zero (pow_ne_zero _ hw0) (hAB (Set.mk_mem_prod hτ (hrB ?_)))
  rw [Metric.mem_ball, dist_zero_right, norm_inv]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [inv_lt_comm₀ hwpos hr]
  calc r⁻¹ < 2 / r := by
        rw [div_eq_mul_inv]; have : 0 < r⁻¹ := inv_pos.2 hr; linarith
    _ ≤ ‖w‖ := hw

/-- The tube lemma: `Q(0, ·) ≠ 0` on a compact set gives `Q(τ, ·) ≠ 0` there for `τ` near `0`. -/
theorem eventually_ne_zero_on_compact (Q : CurvePoly n) (x : Fin n → ℝ) {K : Set ℂ} (hK : IsCompact K)
    (h0 : ∀ w ∈ K, Q.eval x 0 w ≠ 0) : ∀ᶠ τ in 𝓝 (0 : ℂ), ∀ w ∈ K, Q.eval x τ w ≠ 0 := by
  refine hK.eventually_forall_of_forall_eventually (P := fun τ w => Q.eval x τ w ≠ 0) fun w hw => ?_
  exact ((Q.continuous_eval x).continuousAt (x := ((0 : ℂ), w))).eventually_ne (h0 w hw)

/-- A continuous family of roots of `Q(τ(t), ·)`, `τ(t) → 0`, converges to a root of `Q(0, ·)` (the roots of `Q(0, ·)`
are finitely many: the nominal leading coefficient is `≠ 0`). -/
theorem tendsto_root_of_roots {Q : CurvePoly n} {x : Fin n → ℝ} (hlead : cpolyAt Q.lead x 0 ≠ 0)
    {τ w : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hτ : Tendsto τ (𝓝[>] 0) (𝓝 0))
    (hwc : ContinuousOn w (Set.Ioo 0 δ)) (hroot : ∀ t ∈ Set.Ioo (0 : ℝ) δ, Q.eval x (τ t) (w t) = 0) :
    ∃ w₀ : ℂ, Q.eval x 0 w₀ = 0 ∧ Tendsto w (𝓝[>] 0) (𝓝 w₀) := by
  classical
  set p : Polynomial ℂ := Q.polyAt x 0 with hp
  have hp0 : p ≠ 0 := by
    intro h
    have := polyAt_coeff_deg Q x 0
    rw [← hp, h] at this
    simp only [Polynomial.coeff_zero] at this
    exact hlead this.symm
  set Zs : Finset ℂ := p.roots.toFinset with hZs
  have hZ : ∀ z, z ∈ Zs ↔ Q.eval x 0 z = 0 := by
    intro z
    rw [hZs, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp, polyAt_eval]
  obtain ⟨ε, hε, hsep⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Zs, ∀ z' ∈ Zs, z ≠ z' → 3 * ε ≤ dist z z' := by
    by_cases h : Zs.offDiag.Nonempty
    · refine ⟨(Zs.offDiag.inf' h fun q => dist q.1 q.2) / 3, ?_, ?_⟩
      · have : 0 < Zs.offDiag.inf' h fun q => dist q.1 q.2 := by
          rw [Finset.lt_inf'_iff]
          intro q hq
          exact dist_pos.2 (Finset.mem_offDiag.1 hq).2.2
        positivity
      · intro z hz z' hz' hne
        have := Finset.inf'_le (fun q : ℂ × ℂ => dist q.1 q.2) (b := (z, z')) (Finset.mem_offDiag.2 ⟨hz, hz', hne⟩)
        linarith
    · exact ⟨1, one_pos, fun z hz z' hz' hne => absurd ⟨(z, z'), Finset.mem_offDiag.2 ⟨hz, hz', hne⟩⟩ h⟩
  obtain ⟨R, hR, hRb⟩ := eventually_roots_bounded Q x hlead
  have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 δ ∧ ‖w t‖ < R := by
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v : ℂ, R ≤ ‖v‖ → Q.eval x (τ t) v ≠ 0 := hτ.eventually hRb
    filter_upwards [Ioo_mem_nhdsGT hδ, h2] with t ht h2t
    refine ⟨ht, ?_⟩
    by_contra hge
    exact h2t (w t) (not_lt.1 hge) (hroot t ht)
  -- eventually near a root, at every scale
  have hnear : ∀ r : ℝ, 0 < r → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 δ ∧ ∃ z ∈ Zs, dist (w t) z < r := by
    intro r hr
    set K : Set ℂ := Metric.closedBall 0 R \ ⋃ z ∈ Zs, Metric.ball z r with hK
    have hKc : IsCompact K :=
      (isCompact_closedBall 0 R).diff (isOpen_biUnion fun z _ => Metric.isOpen_ball)
    have hK0 : ∀ v ∈ K, Q.eval x 0 v ≠ 0 := by
      intro v hv h0
      exact hv.2 (Set.mem_biUnion ((hZ v).2 h0) (Metric.mem_ball_self hr))
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ K, Q.eval x (τ t) v ≠ 0 :=
      hτ.eventually (eventually_ne_zero_on_compact Q x hKc hK0)
    filter_upwards [hbd, h3] with t ht h3t
    refine ⟨ht.1, ?_⟩
    by_contra hno
    push Not at hno
    refine h3t (w t) ⟨Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact ht.2.le), ?_⟩ (hroot t ht.1)
    intro hmem
    obtain ⟨z, hz, hzb⟩ := Set.mem_iUnion₂.1 hmem
    exact absurd (hno z hz) (not_le.2 (Metric.mem_ball.1 hzb))
  -- one root: connectedness
  obtain ⟨δ', hδ', hδ'sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hnear ε hε)
  have hnonempty : ∃ z₀ ∈ Zs, dist (w (δ' / 2)) z₀ < ε :=
    (hδ'sub ⟨half_pos hδ', half_lt_self hδ'⟩).2
  obtain ⟨z₀, hz₀, hz₀d⟩ := hnonempty
  have hconn : ∀ t ∈ Set.Ioo (0 : ℝ) δ', dist (w t) z₀ < ε := by
    set J : Set ℝ := Set.Ioo 0 δ' with hJ
    have hJsub : J ⊆ Set.Ioo 0 δ := fun t ht => (hδ'sub ht).1
    have hpre : IsPreconnected (w '' J) :=
      (isPreconnected_Ioo (a := (0 : ℝ)) (b := δ')).image w (hwc.mono hJsub)
    have hopenU : IsOpen (Metric.ball z₀ ε) := Metric.isOpen_ball
    have hopenV : IsOpen (⋃ z ∈ Zs.erase z₀, Metric.ball z ε) := isOpen_biUnion fun z _ => Metric.isOpen_ball
    have hdisj : Disjoint (Metric.ball z₀ ε) (⋃ z ∈ Zs.erase z₀, Metric.ball z ε) := by
      rw [Set.disjoint_left]
      intro y hy hy'
      obtain ⟨z, hz, hzb⟩ := Set.mem_iUnion₂.1 hy'
      have hzne : z ≠ z₀ := (Finset.mem_erase.1 hz).1
      have := hsep z (Finset.mem_erase.1 hz).2 z₀ hz₀ hzne
      have h1 := Metric.mem_ball.1 hy
      have h2 := Metric.mem_ball.1 hzb
      have h3 : dist z z₀ ≤ dist z y + dist y z₀ := dist_triangle z y z₀
      rw [dist_comm z y] at h3
      linarith
    have hsub : w '' J ⊆ Metric.ball z₀ ε ∪ ⋃ z ∈ Zs.erase z₀, Metric.ball z ε := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨z, hz, hzd⟩ := (hδ'sub ht).2
      by_cases hzz : z = z₀
      · left; rw [← hzz]; exact hzd
      · right; exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hzz, hz⟩) hzd
    have hne : (w '' J ∩ Metric.ball z₀ ε).Nonempty :=
      ⟨w (δ' / 2), ⟨_, ⟨half_pos hδ', half_lt_self hδ'⟩, rfl⟩, hz₀d⟩
    have := hpre.subset_left_of_subset_union hopenU hopenV hdisj hsub hne
    intro t ht
    exact Metric.mem_ball.1 (this ⟨t, ht, rfl⟩)
  refine ⟨z₀, (hZ z₀).1 hz₀, ?_⟩
  rw [Metric.tendsto_nhds]
  intro r hr
  filter_upwards [hnear (min r ε) (lt_min hr hε), Ioo_mem_nhdsGT hδ'] with t ht htδ
  obtain ⟨z, hz, hzd⟩ := ht.2
  have hzz : z = z₀ := by
    by_contra hne
    have h1 := hsep z hz z₀ hz₀ hne
    have h2 := hconn t htδ
    have h3 := lt_of_lt_of_le hzd (min_le_right r ε)
    have : dist z z₀ ≤ dist (w t) z + dist (w t) z₀ := by
      calc dist z z₀ ≤ dist z (w t) + dist (w t) z₀ := dist_triangle _ _ _
        _ = dist (w t) z + dist (w t) z₀ := by rw [dist_comm z]
    linarith
  rw [← hzz]
  exact lt_of_lt_of_le hzd (min_le_left r ε)

end CurvePoly


/-! ## The branch class and the increment of `F'` of a lift of the leg `z(t) = a + κ t` -/

/-- The uniformiser of the leg parameter: `τ = t^{1/e}`. -/
noncomputable def tauOf (e : ℕ) (t : ℝ) : ℝ := t ^ ((e : ℝ)⁻¹)

theorem tauOf_pow {e : ℕ} (he : 0 < e) {t : ℝ} (ht : 0 ≤ t) : (tauOf e t) ^ e = t :=
  Real.rpow_inv_natCast_pow ht he.ne'

theorem tauOf_pos (e : ℕ) {t : ℝ} (ht : 0 < t) : 0 < tauOf e t := Real.rpow_pos_of_pos ht _

theorem tendsto_tauOf {e : ℕ} (he : 0 < e) : Tendsto (tauOf e) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const (0 : ℝ) ((e : ℝ)⁻¹) (Or.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by positivity)] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact tauOf_pos e ht

/-- The datum of a start chart, abstract: the blow-up `Q` of the curve `P` at `(a, y₀)` with `z = a + κ τ^e`,
`y = y₀ + τ^k w` (`τ^N Q = P`), with a nonzero nominal leading coefficient at `τ = 0`; the differential `Rv` and the
blown-up integrand `Gf(τ, w) = Rv · e κ τ^{e-1}`, continuous at every root of `Q(0, ·)`. -/
structure StartChartData {n : ℕ} (P Q : CurvePoly n) (x : Fin n → ℝ) (N e k : ℕ) (a κ y0 : ℂ)
    (Rv Gf : ℂ → ℂ → ℂ) : Prop where
  he : 1 ≤ e
  hblow : ∀ τ w : ℂ, τ ≠ 0 → τ ^ N * Q.eval x τ w = P.eval x (a + κ * τ ^ e) (y0 + τ ^ k * w)
  hlead : cpolyAt Q.lead x 0 ≠ 0
  hGf : ∀ τ w : ℂ, τ ≠ 0 → Rv (a + κ * τ ^ e) (y0 + τ ^ k * w) * ((e : ℂ) * κ * τ ^ (e - 1)) = Gf τ w
  hGc : ∀ w : ℂ, Q.eval x 0 w = 0 → ContinuousAt (fun p : ℂ × ℂ => Gf p.1 p.2) (0, w)

/-- Every lift of the leg (a continuous root over the open leg, with `F'' dz` as the derivative of the value) has
`w(t) = (y(t) - y₀)/τ^k → w₀`, a root of `Q(0, ·)`, and `F'(t) = C + (Gf(0, w₀) + o(1)) τ`. -/
theorem StartChartData.branch {n : ℕ} {P Q : CurvePoly n} {x : Fin n → ℝ} {N e k : ℕ} {a κ y0 : ℂ}
    {Rv Gf : ℂ → ℂ → ℂ} (D : StartChartData P Q x N e k a κ y0 Rv Gf) {s : SheetLift} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn s.y (Set.Ioo 0 δ))
    (hroot : ∀ t ∈ Set.Ioo (0 : ℝ) δ, P.eval x (a + κ * (t : ℂ)) (s.y t) = 0)
    (hval : ∀ t ∈ Set.Ioo (0 : ℝ) δ, HasDerivAt s.value (Rv (a + κ * (t : ℂ)) (s.y t) * κ) t) :
    ∃ w₀ : ℂ, Q.eval x 0 w₀ = 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) δ, Q.eval x ((tauOf e t : ℝ) : ℂ) ((s.y t - y0) / ((tauOf e t : ℝ) : ℂ) ^ k) = 0) ∧
      Tendsto (fun t => (s.y t - y0) / ((tauOf e t : ℝ) : ℂ) ^ k) (𝓝[>] 0) (𝓝 w₀) ∧
      ∃ C : ℂ, Tendsto s.value (𝓝[>] 0) (𝓝 C) ∧
        Tendsto (fun t => (s.value t - C) / ((tauOf e t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (Gf 0 w₀)) := by
  have he : 0 < e := D.he
  set δ1 := tauOf e δ with hδ1def
  have hδ1 : 0 < δ1 := tauOf_pos e hδ
  have hmap : ∀ u ∈ Set.Ioo (0 : ℝ) δ1, u ^ e ∈ Set.Ioo (0 : ℝ) δ := by
    intro u hu
    refine ⟨pow_pos hu.1 e, ?_⟩
    calc u ^ e < δ1 ^ e := pow_lt_pow_left₀ hu.2 hu.1.le he.ne'
      _ = δ := tauOf_pow he hδ.le
  set w : ℝ → ℂ := fun u => (s.y (u ^ e) - y0) / (u : ℂ) ^ k with hw
  have hne : ∀ u ∈ Set.Ioo (0 : ℝ) δ1, (u : ℂ) ≠ 0 := fun u hu => by exact_mod_cast hu.1.ne'
  have hwc : ContinuousOn w (Set.Ioo 0 δ1) := by
    have h1 : ContinuousOn (fun u : ℝ => s.y (u ^ e)) (Set.Ioo 0 δ1) :=
      hc.comp (continuous_pow e).continuousOn hmap
    exact (h1.sub continuousOn_const).div (Complex.continuous_ofReal.pow k).continuousOn
      (fun u hu => pow_ne_zero k (hne u hu))
  have hy : ∀ u ∈ Set.Ioo (0 : ℝ) δ1, y0 + (u : ℂ) ^ k * w u = s.y (u ^ e) := by
    intro u hu
    have := pow_ne_zero k (hne u hu)
    simp only [hw]
    field_simp
    ring
  have hz : ∀ u : ℝ, a + κ * (u : ℂ) ^ e = a + κ * (((u ^ e : ℝ)) : ℂ) := fun u => by push_cast; ring
  have hwroot : ∀ u ∈ Set.Ioo (0 : ℝ) δ1, Q.eval x (u : ℂ) (w u) = 0 := by
    intro u hu
    have hb := D.hblow (u : ℂ) (w u) (hne u hu)
    rw [hy u hu, hz u, hroot _ (hmap u hu)] at hb
    exact (mul_eq_zero.1 hb).resolve_left (pow_ne_zero _ (hne u hu))
  have hofReal : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := Complex.continuous_ofReal.tendsto (0 : ℝ)
    rw [Complex.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨w₀, hw₀, hlim⟩ := CurvePoly.tendsto_root_of_roots (τ := fun u : ℝ => (u : ℂ)) (w := w) D.hlead hδ1
    hofReal hwc hwroot
  set H : ℝ → ℂ := fun u => s.value (u ^ e) with hH
  set G : ℝ → ℂ := fun u => Gf (u : ℂ) (w u) with hG
  have hHd : ∀ u ∈ Set.Ioo (0 : ℝ) δ1, HasDerivAt H (G u) u := by
    intro u hu
    have h1 := (hval (u ^ e) (hmap u hu)).scomp u (hasDerivAt_pow e u)
    have h2 := D.hGf (u : ℂ) (w u) (hne u hu)
    rw [hy u hu, hz u] at h2
    have h3 : G u = ((e : ℝ) * u ^ (e - 1)) • (Rv (a + κ * (((u ^ e : ℝ)) : ℂ)) (s.y (u ^ e)) * κ) := by
      show Gf (u : ℂ) (w u) = _
      rw [Complex.real_smul, ← h2]
      push_cast
      ring
    rw [h3]
    exact h1
  have hGlim : Tendsto G (𝓝[>] 0) (𝓝 (Gf 0 w₀)) := by
    have hpair : Tendsto (fun u : ℝ => ((u : ℂ), w u)) (𝓝[>] 0) (𝓝 ((0 : ℂ), w₀)) :=
      hofReal.prodMk_nhds hlim
    exact (D.hGc w₀ hw₀).tendsto.comp hpair
  obtain ⟨C, hHC, hHC'⟩ := expansion_of_deriv_tendsto hδ1 hHd hGlim
  have hρ := tendsto_tauOf he
  have hallroot : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      Q.eval x ((tauOf e t : ℝ) : ℂ) ((s.y t - y0) / ((tauOf e t : ℝ) : ℂ) ^ k) = 0 := by
    intro t ht
    have hu0 : 0 < tauOf e t := tauOf_pos e ht.1
    have hupow : (tauOf e t) ^ e = t := tauOf_pow he ht.1.le
    have hu1 : tauOf e t < δ1 := by
      refine lt_of_pow_lt_pow_left₀ e hδ1.le ?_
      rw [hupow, show δ1 ^ e = δ from tauOf_pow he hδ.le]
      exact ht.2
    have := hwroot (tauOf e t) ⟨hu0, hu1⟩
    simpa only [hw, hupow] using this
  refine ⟨w₀, hw₀, hallroot, ?_, C, ?_, ?_⟩
  · refine (hlim.comp hρ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp, hw, tauOf_pow he (le_of_lt (Set.mem_Ioi.1 ht))]
  · refine (hHC.comp hρ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp, hH, tauOf_pow he (le_of_lt (Set.mem_Ioi.1 ht))]
  · refine (hHC'.comp hρ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp, hH, tauOf_pow he (le_of_lt (Set.mem_Ioi.1 ht))]

/-! ## The sign clause -/

theorem SheetLift.startSide_of_expansion {s : SheetLift} {aF g : ℂ} {ε σ : ℝ} {τf : ℝ → ℝ}
    (hτ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < τf t)
    (hexp : Tendsto (fun t => (s.value t - aF) / (τf t : ℂ)) (𝓝[>] 0) (𝓝 g)) :
    (0 < ε * σ * g.im → s.StartSide aF ε σ) ∧ (s.StartSide aF ε σ → 0 ≤ ε * σ * g.im) ∧
      (ε * σ * g.im < 0 → ¬ s.StartSide aF ε σ) := by
  have hlim : Tendsto (fun t => ε * σ * ((s.value t - aF) / (τf t : ℂ)).im) (𝓝[>] 0) (𝓝 (ε * σ * g.im)) :=
    ((Complex.continuous_im.tendsto g).comp hexp).const_mul (ε * σ)
  have heq : ∀ t, 0 < τf t → ε * σ * (s.value t - aF).im = τf t * (ε * σ * ((s.value t - aF) / (τf t : ℂ)).im) := by
    intro t ht
    rw [Complex.div_ofReal_im]
    field_simp
  have h2 : s.StartSide aF ε σ → 0 ≤ ε * σ * g.im := by
    intro hS
    refine ge_of_tendsto hlim ?_
    filter_upwards [hS, hτ] with t h1 h2
    rw [heq t h2] at h1
    exact ((mul_pos_iff_of_pos_left h2).1 h1).le
  refine ⟨fun hg => ?_, h2, fun hneg hS => absurd (h2 hS) (not_le.2 (by linarith))⟩
  filter_upwards [hlim.eventually (lt_mem_nhds hg), hτ] with t h1 h2
  rw [heq t h2]
  exact mul_pos h2 h1

/-- Uniqueness of the lift with a given start clause (SIDE.md Theorem U): if the roots of `Q(0, ·)` are simple, the
sign of `ε σ Im Gf(0, w)` is nonzero at each of them and positive at no two, then any two admissible lifts of the
leg `z(t) = a + κ t` whose `F'` has the finite part `aF` and whose increment satisfies `StartSide` meet. -/
theorem StartChartData.sheetAtStart {n : ℕ} {f : CurveForm n} {x : Fin n → ℝ} {Q : CurvePoly n} {N e k : ℕ}
    {a κ y0 : ℂ} {Gf : ℂ → ℂ → ℂ}
    (D : StartChartData f.poly Q x N e k a κ y0 (fun z y => f.secondDerivative.value x z y) Gf)
    (hsimple0 : ∀ w, Q.eval x 0 w = 0 → (Q.pder .y).eval x 0 w ≠ 0) (aF : ℂ) (ε σ : ℝ)
    (hnz : ∀ w, Q.eval x 0 w = 0 → ε * σ * (Gf 0 w).im ≠ 0)
    (hsel : ∀ w₁ w₂, Q.eval x 0 w₁ = 0 → Q.eval x 0 w₂ = 0 → 0 < ε * σ * (Gf 0 w₁).im →
      0 < ε * σ * (Gf 0 w₂).im → w₁ = w₂)
    {l : Leg} (hshape : l.shape ≠ LegShape.ray) (hpt : ∀ t : ℝ, l.point t = a + κ * (t : ℂ))
    (hvel : l.velocity = κ) :
    ∀ y₁ : ℂ, f.SheetAtStart x l y₁ (fun s => HasFinitePartAt s.value aF ∧ s.StartSide aF ε σ) := by
  have hint : l.interior = Set.Ioo 0 1 := by
    unfold Leg.interior
    cases hs : l.shape <;> simp_all
  have he : 0 < e := D.he
  -- every such lift lies on the branch of one root with positive sign
  have key : ∀ s : SheetLift, f.LiftAdmissible x l s → HasFinitePartAt s.value aF → s.StartSide aF ε σ →
      ∃ w₀, Q.eval x 0 w₀ = 0 ∧ 0 < ε * σ * (Gf 0 w₀).im ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, Q.eval x ((tauOf e t : ℝ) : ℂ)
          ((s.y t - y0) / ((tauOf e t : ℝ) : ℂ) ^ k) = 0) ∧
        Tendsto (fun t => (s.y t - y0) / ((tauOf e t : ℝ) : ℂ) ^ k) (𝓝[>] 0) (𝓝 w₀) := by
    intro s hadm hfp hS
    obtain ⟨hc, hk, hd, -⟩ := hadm
    rw [hint] at hc hk hd
    obtain ⟨w₀, hw₀, hall, hlim, C, hC, hexp⟩ := D.branch one_pos hc
      (fun t ht => by rw [← hpt t]; exact (hk t ht).1)
      (fun t ht => by have := hd t ht; rwa [hpt t, hvel] at this)
    have hCa : aF = C := hfp.unique (HasFinitePartAt.of_tendsto hC)
    rw [← hCa] at hexp
    have hτ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < tauOf e t := by
      filter_upwards [self_mem_nhdsWithin] with t ht using tauOf_pos e ht
    have hge := (SheetLift.startSide_of_expansion (ε := ε) (σ := σ) hτ hexp).2.1 hS
    exact ⟨w₀, hw₀, lt_of_le_of_ne hge (Ne.symm (hnz w₀ hw₀)), hall, hlim⟩
  intro y₁ s₁ s₂ h₁ h₂ _ _ ⟨hf₁, hS₁⟩ ⟨hf₂, hS₂⟩
  obtain ⟨w₁, hw₁, hp₁, hr₁, hl₁⟩ := key s₁ h₁ hf₁ hS₁
  obtain ⟨w₂, hw₂, hp₂, hr₂, hl₂⟩ := key s₂ h₂ hf₂ hS₂
  have hww : w₁ = w₂ := hsel w₁ w₂ hw₁ hw₂ hp₁ hp₂
  subst hww
  obtain ⟨U, hU, hinj⟩ := Q.locallyInjective_aux x 0 w₁ (hsimple0 w₁ hw₁)
  have hτc : Tendsto (fun t : ℝ => ((tauOf e t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (tauOf e) (𝓝[>] 0) (𝓝 0) := (tendsto_tauOf he).mono_right nhdsWithin_le_nhds
    have h1 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h0
    rw [Complex.ofReal_zero] at h1
    exact h1
  have hev₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), (((tauOf e t : ℝ) : ℂ), (s₁.y t - y0) / ((tauOf e t : ℝ) : ℂ) ^ k) ∈ U :=
    (hτc.prodMk_nhds hl₁).eventually hU
  have hev₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), (((tauOf e t : ℝ) : ℂ), (s₂.y t - y0) / ((tauOf e t : ℝ) : ℂ) ^ k) ∈ U :=
    (hτc.prodMk_nhds hl₂).eventually hU
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev₁.and (hev₂.and (Ioo_mem_nhdsGT one_pos)))
  have hmid : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  obtain ⟨u₁, u₂, ht1⟩ := hsub hmid
  have ht : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ht1
  have hw := hinj _ _ _ u₁ u₂ (hr₁ _ ht) (hr₂ _ ht)
  have hτ0 : ((tauOf e (δ / 2) : ℝ) : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (by exact_mod_cast (tauOf_pos e ht.1).ne')
  refine ⟨δ / 2, by rw [hint]; exact ht, ?_⟩
  have := (div_left_inj' hτ0).1 hw
  linear_combination this

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.StartChartData.branch
#print axioms CatalanCore.Uniform.Decay.Machine.StartChartData.sheetAtStart
