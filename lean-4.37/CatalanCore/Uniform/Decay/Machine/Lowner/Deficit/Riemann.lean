module

public import CatalanCore.Uniform.Decay.Machine.EP
public import CatalanCore.Uniform.Decay.Machine.TrialRiemann

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter

/-- One generic coset Riemann upper bound, with its offset and its actual positive step.
This is `riemann_upper` after the change of variable q ↦ q/d. -/
theorem lattice_sum_upper (a b offset d : ℝ) (hab : a ≤ b) (hd : 0 < d)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ t, 0 ≤ f t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ,
      (∀ q ∈ S, a ≤ q ∧ q ≤ b ∧ ∃ j : ℤ, q = (offset+d*j)/n) →
        ∑ q ∈ S, f q ≤ n * (d⁻¹ * (∫ t in a..b, f t) + δ) := by
  classical
  let L : List (ℝ × ℝ) := [(a/d,b/d)]
  let P : Finset ℝ := {a/d,b/d}
  have hU : (⋃ iv ∈ L, Icc iv.1 iv.2) = Icc (a/d) (b/d) := by simp [L]
  have hscaled : ContinuousOn (fun t => f (d*t)) (⋃ iv ∈ L, Icc iv.1 iv.2) := by
    rw [hU]
    apply hf.comp (continuous_const.mul continuous_id).continuousOn
    intro t ht
    change a ≤ d*t ∧ d*t ≤ b
    constructor
    · have hh := (div_le_iff₀ hd).mp ht.1
      nlinarith
    · have hh := (le_div_iff₀ hd).mp ht.2
      nlinarith
  have hvd (q : ℝ) : d*(q/d) = q := by field_simp
  have hInt : (∫ t in ⋃ iv ∈ L, Icc iv.1 iv.2, max (f (d*t) - (0 : ℝ)*0) 0) =
      d⁻¹ * (∫ t in a..b, f t) := by
    rw [hU]
    simp only [zero_mul,sub_zero,max_eq_left (hf0 _)]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
      (div_le_div_of_nonneg_right hab hd.le),intervalIntegral.integral_comp_mul_left _ hd.ne',hvd,hvd,smul_eq_mul]
  have hP : ∀ iv ∈ L, iv.1 ∈ P ∧ iv.2 ∈ P := by
    intro iv hiv
    have he : iv = (a/d,b/d) := by simpa [L] using hiv
    subst iv
    simp [P]
  have hbound := riemann_upper L P hP
    (fun t => f (d*t)) (fun _ => (0 : ℝ)) 0 (fun n => offset/(d*n)) hscaled
    measurable_const (fun _ => ⟨le_rfl,zero_le_one⟩) (by intros; rfl) hδ
  filter_upwards [hbound,eventually_gt_atTop (0 : ℕ)] with n hn hn0 S hS
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn0
  have hh := hn (S.image fun q => q/d) (by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hqa,hqb,j,hj⟩ := hS q hq
    refine ⟨?_,j,?_⟩
    · rw [hU]
      exact ⟨div_le_div_of_nonneg_right hqa hd.le,div_le_div_of_nonneg_right hqb hd.le⟩
    · rw [hj]
      field_simp
      <;> ring)
  rw [hInt,Finset.sum_image] at hh
  · simpa only [hvd,zero_mul,sub_zero,max_eq_left (hf0 _)] using hh
  · intro q hq q' hq' h
    have he := congrArg (fun t : ℝ => d*t) h
    simpa only [hvd] using he

/-- The preceding bound applies to the implemented sites, including their truncation and filtering. -/
theorem coset_sum_upper (cs : Coset) (pt : ℕ → ℝ) (a b : Endpoint)
    (hsupport : cs.support = [(a,b)]) (hstep : 0 < cs.step) (hab : a.val pt ≤ b.val pt)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (a.val pt) (b.val pt))) (hf0 : ∀ t, 0 ≤ f t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∑ q ∈ cs.sites pt n, f q ≤
      n * ((cs.step : ℝ)⁻¹ * (∫ t in a.val pt..b.val pt, f t) + δ) := by
  classical
  have hd : (0 : ℝ) < cs.step := by exact_mod_cast hstep
  filter_upwards [lattice_sum_upper (a.val pt) (b.val pt) cs.offset cs.step hab hd f hf hf0 hδ]
    with n hn
  have hh := hn ((cs.sites pt n).image fun q : ℚ => (q : ℝ)) (by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    unfold Coset.sites at hq
    split at hq
    · simp at hq
    · obtain ⟨himage,hfilter⟩ := Finset.mem_filter.mp hq
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp himage
      obtain ⟨iv,hiv,hlo,hhi⟩ := hfilter
      have hiv' : iv = (a,b) := by simpa [hsupport] using hiv
      subst iv
      refine ⟨hlo,hhi,j,?_⟩
      push_cast
      rfl)
  rwa [Finset.sum_image (fun q _ q' _ he => Rat.cast_injective he)] at hh

#print axioms lattice_sum_upper
#print axioms coset_sum_upper
end CatalanCore.Uniform.Decay.Machine.Lowner


