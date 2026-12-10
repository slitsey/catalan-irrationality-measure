module

public import CatalanCore.Uniform.Decay.Machine.Eval.LogLaurent

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 end derivative: expansions at the end of a tail in the chart radius

`Exp f c d r` : `f δ = ∑ (c m + d m log δ) δ^m + O(δ^r)` on `(0, 1]` with finitely many integer powers `m`. The
class is closed under sums, scalars and multiplication by a power `δ^j`; a function of the cut-off `ε = c δ^e` with
an expansion with `r ≥ 1` has a finite part in the sense of `HasFinitePartLogE`, whose constant term is
`c 0 - (d 0 / e) log c`. -/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Filter Topology Finset

/-- The expansion `f δ = ∑ᶠ m, (c m + d m log δ) δ^m + O(δ^r)` on `(0, 1]` (finitely many nonzero coefficients). -/
def Exp (f : ℝ → ℂ) (c d : ℤ → ℂ) (r : ℤ) : Prop :=
  (Function.support c).Finite ∧ (Function.support d).Finite ∧
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ‖f δ - ∑ᶠ m : ℤ, (c m + d m * (Real.log δ : ℂ)) * ((δ : ℂ) ^ m)‖ ≤ C * δ ^ r

/-- The summand family has finite support. -/
theorem exp_summand_support {c d : ℤ → ℂ} (hc : (Function.support c).Finite) (hd : (Function.support d).Finite)
    (L δ : ℂ) : (Function.support fun m : ℤ => (c m + d m * L) * δ ^ m).Finite := by
  refine (hc.union hd).subset ?_
  intro m hm
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  apply hm
  simp [h.1, h.2]

theorem exp_add {f₁ f₂ : ℝ → ℂ} {c₁ d₁ c₂ d₂ : ℤ → ℂ} {r₁ r₂ : ℤ} (h₁ : Exp f₁ c₁ d₁ r₁) (h₂ : Exp f₂ c₂ d₂ r₂) :
    Exp (fun δ => f₁ δ + f₂ δ) (fun m => c₁ m + c₂ m) (fun m => d₁ m + d₂ m) (min r₁ r₂) := by
  obtain ⟨hc₁, hd₁, C₁, hC₁⟩ := h₁
  obtain ⟨hc₂, hd₂, C₂, hC₂⟩ := h₂
  refine ⟨?_, ?_, |C₁| + |C₂|, ?_⟩
  · refine (hc₁.union hc₂).subset ?_
    intro m hm
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hm (by simp [h.1, h.2])
  · refine (hd₁.union hd₂).subset ?_
    intro m hm
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hm (by simp [h.1, h.2])
  · intro δ hδ hδ1
    have hs1 := exp_summand_support hc₁ hd₁ (Real.log δ : ℂ) (δ : ℂ)
    have hs2 := exp_summand_support hc₂ hd₂ (Real.log δ : ℂ) (δ : ℂ)
    have hsplit : ∑ᶠ m : ℤ, ((c₁ m + c₂ m) + (d₁ m + d₂ m) * (Real.log δ : ℂ)) * (δ : ℂ) ^ m =
        ∑ᶠ m : ℤ, (c₁ m + d₁ m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m +
          ∑ᶠ m : ℤ, (c₂ m + d₂ m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m := by
      rw [← finsum_add_distrib hs1 hs2]
      refine finsum_congr fun m => by ring
    rw [hsplit]
    have e : f₁ δ + f₂ δ - (∑ᶠ m : ℤ, (c₁ m + d₁ m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m +
          ∑ᶠ m : ℤ, (c₂ m + d₂ m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m) =
        (f₁ δ - ∑ᶠ m : ℤ, (c₁ m + d₁ m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m) +
          (f₂ δ - ∑ᶠ m : ℤ, (c₂ m + d₂ m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hδ0 : 0 < δ := hδ
    have k1 : δ ^ r₁ ≤ δ ^ (min r₁ r₂) := zpow_le_zpow_right_of_le_one₀ hδ0 hδ1 (min_le_left _ _)
    have k2 : δ ^ r₂ ≤ δ ^ (min r₁ r₂) := zpow_le_zpow_right_of_le_one₀ hδ0 hδ1 (min_le_right _ _)
    have p1 := hC₁ δ hδ hδ1
    have p2 := hC₂ δ hδ hδ1
    have hzp : 0 ≤ δ ^ (min r₁ r₂) := (zpow_pos hδ0 _).le
    have q1 : C₁ * δ ^ r₁ ≤ |C₁| * δ ^ (min r₁ r₂) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (zpow_pos hδ0 _).le).trans
        (mul_le_mul_of_nonneg_left k1 (abs_nonneg _))
    have q2 : C₂ * δ ^ r₂ ≤ |C₂| * δ ^ (min r₁ r₂) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) (zpow_pos hδ0 _).le).trans
        (mul_le_mul_of_nonneg_left k2 (abs_nonneg _))
    nlinarith

theorem exp_smul {f : ℝ → ℂ} {c d : ℤ → ℂ} {r : ℤ} (h : Exp f c d r) (a : ℂ) :
    Exp (fun δ => a * f δ) (fun m => a * c m) (fun m => a * d m) r := by
  obtain ⟨hc, hd, C, hC⟩ := h
  refine ⟨?_, ?_, ‖a‖ * C, ?_⟩
  · refine hc.subset ?_
    intro m hm
    by_contra h
    exact hm (by simp [Function.notMem_support.1 h])
  · refine hd.subset ?_
    intro m hm
    by_contra h
    exact hm (by simp [Function.notMem_support.1 h])
  · intro δ hδ hδ1
    have e : ∑ᶠ m : ℤ, (a * c m + a * d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m =
        a * ∑ᶠ m : ℤ, (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m := by
      rw [mul_finsum]
      exact finsum_congr fun m => by ring
    rw [e, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hC δ hδ hδ1) (norm_nonneg _)).trans (by rw [mul_assoc])

theorem exp_mono {f : ℝ → ℂ} {c d : ℤ → ℂ} {r r' : ℤ} (h : Exp f c d r) (hr : r' ≤ r) : Exp f c d r' := by
  obtain ⟨hc, hd, C, hC⟩ := h
  refine ⟨hc, hd, |C|, fun δ hδ hδ1 => ?_⟩
  refine (hC δ hδ hδ1).trans ?_
  have k : δ ^ r ≤ δ ^ r' := zpow_le_zpow_right_of_le_one₀ hδ hδ1 hr
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (zpow_pos hδ _).le).trans
    (mul_le_mul_of_nonneg_left k (abs_nonneg _))

/-- Multiplication by a power `δ^j` shifts the coefficients and the remainder exponent. -/
theorem exp_mul_zpow {f : ℝ → ℂ} {c d : ℤ → ℂ} {r : ℤ} (h : Exp f c d r) (j : ℤ) :
    Exp (fun δ => (δ : ℂ) ^ j * f δ) (fun m => c (m - j)) (fun m => d (m - j)) (r + j) := by
  obtain ⟨hc, hd, C, hC⟩ := h
  refine ⟨?_, ?_, C, ?_⟩
  · have : (Function.support fun m : ℤ => c (m - j)) = (fun m => m + j) '' Function.support c := by
      ext m
      simp only [Function.mem_support, Set.mem_image]
      constructor
      · intro hm; exact ⟨m - j, hm, by ring⟩
      · rintro ⟨m', hm', rfl⟩; simpa using hm'
    rw [this]; exact hc.image _
  · have : (Function.support fun m : ℤ => d (m - j)) = (fun m => m + j) '' Function.support d := by
      ext m
      simp only [Function.mem_support, Set.mem_image]
      constructor
      · intro hm; exact ⟨m - j, hm, by ring⟩
      · rintro ⟨m', hm', rfl⟩; simpa using hm'
    rw [this]; exact hd.image _
  · intro δ hδ hδ1
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have e : ∑ᶠ m : ℤ, (c (m - j) + d (m - j) * (Real.log δ : ℂ)) * (δ : ℂ) ^ m =
        (δ : ℂ) ^ j * ∑ᶠ m : ℤ, (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m := by
      rw [mul_finsum]
      have h1 : ∑ᶠ m : ℤ, (δ : ℂ) ^ j * ((c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m) =
          ∑ᶠ m : ℤ, (c (m - j) + d (m - j) * (Real.log δ : ℂ)) * (δ : ℂ) ^ m := by
        rw [← finsum_comp_equiv (Equiv.subRight j)]
        refine finsum_congr fun m => ?_
        simp only [Equiv.subRight_apply]
        have hm : (δ : ℂ) ^ m = (δ : ℂ) ^ (m - j) * (δ : ℂ) ^ j := by
          rw [← zpow_add₀ hδc]; simp
        rw [hm]; ring
      exact h1.symm
    rw [e, ← mul_sub, norm_mul]
    have : ‖(δ : ℂ) ^ j‖ = δ ^ j := by
      rw [norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    rw [this, zpow_add₀ hδ.ne']
    have := mul_le_mul_of_nonneg_left (hC δ hδ hδ1) (zpow_pos hδ j).le
    calc δ ^ j * ‖f δ - ∑ᶠ m : ℤ, (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m‖ ≤ δ ^ j * (C * δ ^ r) := this
      _ = C * (δ ^ r * δ ^ j) := by ring

/-- A function bounded by `C δ^r` has the zero expansion. -/
theorem exp_of_bound {f : ℝ → ℂ} {r : ℤ} {C : ℝ} (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ‖f δ‖ ≤ C * δ ^ r) :
    Exp f (fun _ => 0) (fun _ => 0) r := by
  refine ⟨by simp, by simp, C, fun δ hδ hδ1 => ?_⟩
  simpa using h δ hδ hδ1

/-- A constant has the expansion with one coefficient. -/
theorem exp_const (a : ℂ) : Exp (fun _ => a) (fun m => if m = 0 then a else 0) (fun _ => 0) 1 := by
  refine ⟨?_, by simp, 0, fun δ hδ hδ1 => ?_⟩
  · refine (Set.finite_singleton (0 : ℤ)).subset fun m hm => ?_
    by_contra h
    exact hm (if_neg (by simpa using h))
  · have : ∑ᶠ m : ℤ, ((if m = 0 then a else 0) + (0 : ℂ) * (Real.log δ : ℂ)) * (δ : ℂ) ^ m = a := by
      rw [finsum_eq_single _ 0 (fun m hm => by simp [hm])]
      simp
    rw [this]; simp

/-- The expansion is a statement on `(0, 1]` only. -/
theorem exp_congr {f g : ℝ → ℂ} {c d c' d' : ℤ → ℂ} {r : ℤ} (hfg : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → f δ = g δ)
    (hc : ∀ m, c m = c' m) (hd : ∀ m, d m = d' m) (h : Exp f c d r) : Exp g c' d' r := by
  have e1 : c = c' := funext hc
  have e2 : d = d' := funext hd
  subst e1 e2
  obtain ⟨h1, h2, C, hC⟩ := h
  exact ⟨h1, h2, C, fun δ hδ hδ1 => by rw [← hfg δ hδ hδ1]; exact hC δ hδ hδ1⟩

/-- A monomial `v δ^m₀` has the one-term expansion (exactly). -/
theorem exp_monomial (m₀ : ℤ) (v : ℂ) (r : ℤ) :
    Exp (fun δ => v * (δ : ℂ) ^ m₀) (Pi.single m₀ v) (fun _ => 0) r := by
  refine ⟨(Set.finite_singleton m₀).subset (Pi.support_single_subset), by simp, 0, fun δ hδ hδ1 => ?_⟩
  have : ∑ᶠ m : ℤ, ((Pi.single m₀ v : ℤ → ℂ) m + (0 : ℂ) * (Real.log δ : ℂ)) * (δ : ℂ) ^ m = v * (δ : ℂ) ^ m₀ := by
    rw [finsum_eq_single _ m₀ (fun m hm => by simp [Pi.single_eq_of_ne hm])]
    simp
  rw [this]; simp

/-- `v log δ` has the one-term expansion (exactly). -/
theorem exp_logmono (v : ℂ) (r : ℤ) :
    Exp (fun δ => v * (Real.log δ : ℂ)) (fun _ => 0) (Pi.single (0 : ℤ) v) r := by
  refine ⟨by simp, (Set.finite_singleton (0 : ℤ)).subset (Pi.support_single_subset), 0, fun δ hδ hδ1 => ?_⟩
  have : ∑ᶠ m : ℤ, ((0 : ℂ) + (Pi.single (0 : ℤ) v : ℤ → ℂ) m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m = v * (Real.log δ : ℂ) := by
    rw [finsum_eq_single _ (0 : ℤ) (fun m hm => by simp [Pi.single_eq_of_ne hm])]
    simp
  rw [this]; simp

theorem exp_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (c d : ι → ℤ → ℂ) (r : ℤ)
    (h : ∀ i ∈ s, Exp (f i) (c i) (d i) r) :
    Exp (fun δ => ∑ i ∈ s, f i δ) (fun m => ∑ i ∈ s, c i m) (fun m => ∑ i ∈ s, d i m) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using exp_of_bound (f := fun _ => (0 : ℂ)) (r := r) (C := 0) (fun δ _ _ => by simp)
  | insert a s ha ih =>
    have h1 := exp_add (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    rw [min_self] at h1
    refine exp_congr (fun δ _ _ => ?_) (fun m => ?_) (fun m => ?_) h1
    · rw [Finset.sum_insert ha]
    · rw [Finset.sum_insert ha]
    · rw [Finset.sum_insert ha]

/-! ### From an expansion to the finite part -/

/-- the terms of positive degree tend to `0`. -/
theorem tendsto_pos_term (cm dm : ℂ) {m : ℤ} (hm : 0 < m) :
    Tendsto (fun δ : ℝ => (cm + dm * (Real.log δ : ℂ)) * (δ : ℂ) ^ m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
  have hk : 0 < k := by exact_mod_cast hm
  have h0 : Tendsto (fun δ : ℝ => (δ : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => ((δ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    simpa [hk.ne'] using this.pow k
  have h1 : Tendsto (fun δ : ℝ => (Real.log δ : ℂ) * (δ : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_log_mul_rpow_nhdsGT_zero (r := (k : ℝ)) (by exact_mod_cast hk)
    have h := (Complex.continuous_ofReal.tendsto 0).comp this
    rw [Complex.ofReal_zero] at h
    refine h.congr (fun δ => ?_)
    simp [Function.comp, Real.rpow_natCast]
  have h2 : Tendsto (fun δ : ℝ => (cm : ℂ) * (δ : ℂ) ^ k) (𝓝[>] 0) (𝓝 0) := by simpa using h0.const_mul cm
  have h3 : Tendsto (fun δ : ℝ => dm * ((Real.log δ : ℂ) * (δ : ℂ) ^ k)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.const_mul dm
  have h4 := h2.add h3
  simp only [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simp only [zpow_natCast]
  ring

/-- `δ`-level: the expansion gives the constant term. -/
theorem exp_tendsto {f : ℝ → ℂ} {c d : ℤ → ℂ} {r : ℤ} (h : Exp f c d r) (hr : 1 ≤ r)
    (S : Finset ℤ) (hS : Function.support c ∪ Function.support d ⊆ ↑S) :
    Tendsto (fun δ : ℝ => f δ - ∑ m ∈ S.filter (· < 0), (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m -
      d 0 * (Real.log δ : ℂ)) (𝓝[>] 0) (𝓝 (c 0)) := by
  obtain ⟨hc, hd, C, hC⟩ := h
  have hsupp : ∀ δ : ℝ, Function.support (fun m : ℤ => (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m) ⊆ ↑S := by
    intro δ m hm
    apply hS
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hm (by simp [h.1, h.2])
  have hfin : ∀ δ : ℝ, ∑ᶠ m : ℤ, (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m =
      ∑ m ∈ S, (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m := fun δ =>
    finsum_eq_sum_of_support_subset _ (hsupp δ)
  -- the three parts of the sum
  have hsplit : ∀ δ : ℝ, ∑ m ∈ S, (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m =
      ∑ m ∈ S.filter (· < 0), (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m +
        ((if (0 : ℤ) ∈ S then (c 0 + d 0 * (Real.log δ : ℂ)) else 0) +
          ∑ m ∈ S.filter (0 < ·), (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m) := by
    intro δ
    classical
    have h1 : S = S.filter (· < 0) ∪ (S.filter (· = 0) ∪ S.filter (0 < ·)) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm
        rcases lt_trichotomy m 0 with h | h | h
        · exact Or.inl ⟨hm, h⟩
        · exact Or.inr (Or.inl ⟨hm, h⟩)
        · exact Or.inr (Or.inr ⟨hm, h⟩)
      · rintro (h | h | h) <;> exact h.1
    have hd1 : Disjoint (S.filter (· = 0)) (S.filter (0 < ·)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_filter] at hm1 hm2; omega
    have hd2 : Disjoint (S.filter (· < 0)) (S.filter (· = 0) ∪ S.filter (0 < ·)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_filter, Finset.mem_union] at hm1 hm2; omega
    conv_lhs => rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
    congr 2
    by_cases h0 : (0 : ℤ) ∈ S
    · have : S.filter (· = 0) = {0} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
        · intro hm; exact hm.2
        · intro hm; subst hm; exact ⟨h0, rfl⟩
      rw [this, if_pos h0]; simp
    · have : S.filter (· = 0) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hm hm0; subst hm0; exact h0 hm
      rw [this, if_neg h0]; simp
  have hc0 : 0 ∈ S ∨ (c 0 = 0 ∧ d 0 = 0) := by
    by_cases h0 : (0 : ℤ) ∈ S
    · exact Or.inl h0
    · right
      by_contra hne
      apply h0
      apply hS
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      exact hne hn
  have hR : Tendsto (fun δ : ℝ => f δ - ∑ᶠ m : ℤ, (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun δ : ℝ => |C| * δ) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
      have h1 := hC δ hδ.1 hδ.2.le
      have : δ ^ r ≤ δ := by
        have : δ ^ r ≤ δ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hδ.1 hδ.2.le hr
        simpa using this
      exact h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (zpow_pos hδ.1 _).le).trans
        (mul_le_mul_of_nonneg_left this (abs_nonneg _)))
    · have : Tendsto (fun δ : ℝ => |C| * δ) (𝓝[>] 0) (𝓝 (|C| * 0)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using this
  have hpos : Tendsto (fun δ : ℝ => ∑ m ∈ S.filter (0 < ·), (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m)
      (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (S.filter (0 < ·)) (fun m hm => tendsto_pos_term (c m) (d m)
      (Finset.mem_filter.1 hm).2)
    simpa using this
  have hsum := (hR.add hpos)
  simp only [add_zero] at hsum
  have hG0 : ∀ δ : ℝ, (if (0 : ℤ) ∈ S then (c 0 + d 0 * (Real.log δ : ℂ)) else 0) =
      c 0 + d 0 * (Real.log δ : ℂ) := by
    intro δ
    rcases hc0 with h | ⟨h1, h2⟩
    · simp [h]
    · split_ifs <;> simp [h1, h2]
  have := hsum.const_add (c 0)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
  rw [hfin δ, hsplit δ, hG0 δ]
  ring

/-- The finite part from an expansion in the chart radius: `I ε = f ((ε / κ)^{1/e})`. -/
theorem exp_hasFinitePartLogE {f : ℝ → ℂ} {c d : ℤ → ℂ} {r : ℤ} (h : Exp f c d r) (hr : 1 ≤ r)
    {e : ℕ} (he : 0 < e) {κ : ℝ} (hκ : 0 < κ) {I : ℝ → ℂ}
    (hI : ∀ ε : ℝ, 0 < ε → ε < κ → I ε = f ((ε / κ) ^ ((e : ℝ)⁻¹))) :
    ∃ Q : List (Polynomial ℂ), HasFinitePartLogE e I Q (c 0 - (d 0 / e) * (Real.log κ : ℂ)) := by
  classical
  have h' := h
  obtain ⟨hc, hd, C, hC⟩ := h'
  set S : Finset ℤ := (hc.union hd).toFinset with hSdef
  have hS : Function.support c ∪ Function.support d ⊆ ↑S := by
    rw [hSdef, Set.Finite.coe_toFinset]
  have hlim := exp_tendsto h hr S hS
  set kap : ℝ := κ ^ ((e : ℝ)⁻¹) with hkap
  have he' : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  have hkap0 : 0 < kap := Real.rpow_pos_of_pos hκ _
  set P₀ : Polynomial ℂ := ∑ m ∈ S.filter (· < 0),
    Polynomial.C ((c m - (d m / e) * (Real.log κ : ℂ)) * ((kap : ℝ) : ℂ) ^ (-m).toNat) *
      Polynomial.X ^ (-m).toNat with hP₀
  set P₁ : Polynomial ℂ := (∑ m ∈ S.filter (· < 0),
    Polynomial.C ((d m / e) * ((kap : ℝ) : ℂ) ^ (-m).toNat) * Polynomial.X ^ (-m).toNat) +
      Polynomial.C (d 0 / e) with hP₁
  refine ⟨[P₀, P₁], ?_, ?_⟩
  · simp only [List.headD_cons, hP₀, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : m < 0 := (Finset.mem_filter.1 hm).2
    have : (-m).toNat ≠ 0 := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this, Ne.symm this]
  · -- the limit
    have hδ : Tendsto (fun ε : ℝ => (ε / κ) ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun ε : ℝ => ε / κ) (𝓝[>] 0) (𝓝 0) := by
          have := ((continuous_id.div_const κ).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using this
        have h2 := (Real.continuousAt_rpow_const (0 : ℝ) ((e : ℝ)⁻¹) (Or.inr he'.le)).tendsto.comp h1
        rw [Real.zero_rpow he'.ne'] at h2
        exact h2
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Real.rpow_pos_of_pos (div_pos hε hκ) _
    have h2 := (hlim.comp hδ).sub_const ((d 0 / e) * (Real.log κ : ℂ))
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hκ] with ε hε
    have hε0 : 0 < ε := hε.1
    set δ : ℝ := (ε / κ) ^ ((e : ℝ)⁻¹) with hδdef
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos (div_pos hε0 hκ) _
    have hK1 : ((δ : ℝ) : ℂ)⁻¹ = ((kap : ℝ) : ℂ) * (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) := by
      have : (δ : ℝ)⁻¹ = kap * (ε ^ ((e : ℝ)⁻¹))⁻¹ := by
        rw [hδdef, Real.div_rpow hε0.le hκ.le, hkap, inv_div, div_eq_mul_inv]
      rw [← Complex.ofReal_inv, this]; push_cast; ring
    have hK2 : (Real.log δ : ℂ) = ((Real.log ε : ℂ) - (Real.log κ : ℂ)) / e := by
      rw [hδdef, Real.log_rpow (div_pos hε0 hκ), Real.log_div hε0.ne' hκ.ne']
      push_cast; ring
    have hneg : ∀ m ∈ S.filter (· < 0), (δ : ℂ) ^ m = (((kap : ℝ) : ℂ) * (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ)) ^
        (-m).toNat := by
      intro m hm
      have hm0 : m < 0 := (Finset.mem_filter.1 hm).2
      have : m = -((-m).toNat : ℤ) := by omega
      rw [← hK1, inv_pow, ← zpow_natCast, ← zpow_neg, ← this]
    show f δ - ∑ m ∈ S.filter (· < 0), (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m - d 0 * (Real.log δ : ℂ) -
      (d 0 / e) * (Real.log κ : ℂ) =
        I ε - ∑ l ∈ Finset.range [P₀, P₁].length, Complex.log (ε : ℂ) ^ l *
          ([P₀, P₁].getD l 0).eval (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ)
    rw [hI ε hε0 hε.2]
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, one_mul, hP₀, hP₁, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add]
    rw [← Complex.ofReal_log hε0.le]
    have hsum : ∑ m ∈ S.filter (· < 0), (c m + d m * (Real.log δ : ℂ)) * (δ : ℂ) ^ m =
        ∑ m ∈ S.filter (· < 0), ((c m - d m / e * (Real.log κ : ℂ)) * ((kap : ℝ) : ℂ) ^ (-m).toNat *
          (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) ^ (-m).toNat +
          (Real.log ε : ℂ) * (d m / e * ((kap : ℝ) : ℂ) ^ (-m).toNat * (((ε ^ ((e : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) ^ (-m).toNat)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hneg m hm, hK2, mul_pow]
      ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, hK2]
    ring

end CatalanCore.Uniform.Decay.Machine.Eval
