module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientStability

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Set Filter Topology

noncomputable def perturbedBranch (L : Layout) (x : Fin L.parameterCount→ℝ) (y : ℝ→ℂ)
    (u : Fin L.parameterCount→ℝ) (t : ℝ) : ℂ :=
  y t*Complex.sqrt (blockValue L .radicand u t/blockValue L .radicand x t)

 theorem Regular.radicand_ne {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : blockValue L .radicand x t≠0 := by
  rw [← h.square t ht]
  exact mul_ne_zero (pow_ne_zero 2 h.normalizer_ne) (pow_ne_zero 2 (h.nonzero t ht))

 theorem Regular.perturbedBranch_self {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : perturbedBranch L x y x t=y t := by
  simp [perturbedBranch,div_self (h.radicand_ne t ht),Complex.sqrt]

 theorem Regular.eventually_denominator_lower {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) : ∃c>0,∀ᶠu in 𝓝 x,∀t∈Icc (0 : ℝ) 1,c≤‖blockValue L .denominator u t‖ := by
  obtain ⟨c,hc,hcD⟩ := exists_norm_lower (blockValue_continuous_t L .denominator x).continuousOn h.denominator_ne
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [uniform_block_changes L .denominator x (c/2) (half_pos hc)] with u hu
  intro t ht
  have hn := norm_sub_norm_le (blockValue L .denominator x t) (blockValue L .denominator u t)
  rw [norm_sub_rev] at hn
  have hd := hu t ht
  have hl := hcD t ht
  linarith

 theorem Regular.eventually_branch_lower {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) : ∃c>0,∀ᶠu in 𝓝 x,∀t∈Icc (0 : ℝ) 1,c≤‖perturbedBranch L x y u t‖ := by
  obtain ⟨c,hc,hcy⟩ := exists_norm_lower h.continuous h.nonzero
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [uniform_radical_ratio L M x y h] with u hu
  intro t ht
  unfold perturbedBranch
  rw [norm_mul]
  have hr := (hu t ht).2
  have hy := hcy t ht
  calc
    c/2=c*(1/2) := by ring
    _ ≤ ‖y t‖*‖Complex.sqrt (blockValue L .radicand u t/blockValue L .radicand x t)‖ :=
      mul_le_mul hy hr (by norm_num) (norm_nonneg _)

 theorem eventually_numerator_upper (L : Layout) (x : Fin L.parameterCount→ℝ) :
    ∃c>0,∀ᶠu in 𝓝 x,∀t∈Icc (0 : ℝ) 1,‖blockValue L .numerator u t‖≤c := by
  obtain ⟨c,hc,hcB⟩ := exists_norm_upper (blockValue_continuous_t L .numerator x).continuousOn
  refine ⟨c+1,by linarith,?_⟩
  filter_upwards [uniform_block_changes L .numerator x 1 (by norm_num)] with u hu
  intro t ht
  have hn := norm_sub_norm_le (blockValue L .numerator u t) (blockValue L .numerator x t)
  have hd := hu t ht
  have hl := hcB t ht
  linarith

 theorem Regular.eventually_regular {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount→ℝ} {y : ℝ→ℂ}
    (h : Regular L M x y) : ∀ᶠu in 𝓝 x,Regular L M u (perturbedBranch L x y u) := by
  have hhalf : (1/2 : ℝ)∈Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hratio : ContinuousAt (fun u=>blockValue L .radicand u (1/2)/blockValue L .radicand x (1/2)) x :=
    (blockValue_continuous_parameters L .radicand (1/2)).continuousAt.div_const _
  have hsqrt : ContinuousAt (fun u=>Complex.sqrt (blockValue L .radicand u (1/2)/blockValue L .radicand x (1/2))) x :=
    (Complex.continuousAt_sqrt (by rw [div_self (h.radicand_ne (1/2) hhalf)]; left; norm_num)).comp hratio
  have hmid : ContinuousAt (fun u=>(perturbedBranch L x y u (1/2)).re) x :=
    by
      change ContinuousAt (fun u=>(y (1/2)*Complex.sqrt (blockValue L .radicand u (1/2)/blockValue L .radicand x (1/2))).re) x
      exact Complex.continuous_re.continuousAt.comp (continuousAt_const.fun_mul hsqrt)
  have hmidpos : 0<(perturbedBranch L x y x (1/2)).re := by
    rw [h.perturbedBranch_self (1/2) hhalf]
    exact h.sheet
  obtain ⟨c,hc,hDen⟩ := h.eventually_denominator_lower
  filter_upwards [uniform_radical_ratio L M x y h,hDen,hmid.eventually (lt_mem_nhds hmidpos)] with u hu hDu hSheet
  have hR0 := h.radicand_ne
  refine ⟨h.normalizer_ne,?_,?_,?_,?_,hSheet⟩
  · have hr : ContinuousOn (fun t=>blockValue L .radicand u t/blockValue L .radicand x t) (Icc 0 1) :=
      (blockValue_continuous_t L .radicand u).continuousOn.div
        (blockValue_continuous_t L .radicand x).continuousOn hR0
    have hs : ContinuousOn (fun t=>Complex.sqrt (blockValue L .radicand u t/blockValue L .radicand x t)) (Icc 0 1) := by
      intro t ht
      have hs := (Complex.continuousAt_sqrt (Or.inl (hu t ht).1.le)).comp_continuousWithinAt
        (f := fun s : ℝ=>blockValue L .radicand u s/blockValue L .radicand x s) (x := t) (hr t ht)
      simpa only [Function.comp_def] using hs
    exact h.continuous.fun_mul hs
  · intro t ht
    have hs : Complex.sqrt (blockValue L .radicand u t/blockValue L .radicand x t)^2=
        blockValue L .radicand u t/blockValue L .radicand x t := by simp [Complex.sqrt]
    unfold perturbedBranch
    calc
      normalizer M^2*(y t*Complex.sqrt (blockValue L .radicand u t/blockValue L .radicand x t))^2 =
          (normalizer M^2*(y t)^2)*Complex.sqrt (blockValue L .radicand u t/blockValue L .radicand x t)^2 := by ring
      _ = blockValue L .radicand x t*(blockValue L .radicand u t/blockValue L .radicand x t) := by rw [h.square t ht,hs]
      _ = blockValue L .radicand u t := by field_simp [hR0 t ht]
  · intro t ht
    apply mul_ne_zero (h.nonzero t ht)
    have hn : 0<‖Complex.sqrt (blockValue L .radicand u t/blockValue L .radicand x t)‖ :=
      lt_of_lt_of_le (by norm_num) (hu t ht).2
    exact norm_pos_iff.mp hn
  · intro t ht
    exact norm_pos_iff.mp (lt_of_lt_of_le hc (hDu t ht))

end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients


