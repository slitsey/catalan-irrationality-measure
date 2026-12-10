module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.FactorLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.EndpointLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Nonzero

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem simple_root_is_pair_limit {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1) (k l : Fin 4)
    {A B : ℂ → ℂ} (hA : AnalyticAt ℂ A (a : ℂ)) (hB : AnalyticAt ℂ B (a : ℂ))
    (hform : ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
      y k z = A z + B z * (z-a) ^ (1/2 : ℂ) ∧ y l z = A z - B z * (z-a) ^ (1/2 : ℂ))
    (hrest : ∀ q : Fin 4, q ≠ k → q ≠ l → PoleAt 0 a (y q))
    {r : ℂ} (hr : d.G r a = 0) (hGy : d.Gy r a = 0) (hGt : d.Gt r a ≠ 0) : r = A a := by
  classical
  haveI := upperReal_neBot a
  have hpair := pair_upper_limits hA hB hform
  have hex (q : Fin 4) : ∃ v : ℂ, Tendsto (y q) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 v) := by
    by_cases hqk : q = k
    · subst q
      exact ⟨A a,hpair.1⟩
    by_cases hql : q = l
    · subst q
      exact ⟨A a,hpair.2⟩
    obtain ⟨F,hF,he,ht⟩ := poleAt_zero_upper_limit (hrest q hqk hql)
    exact ⟨F a,ht⟩
  choose V hV using hex
  have hf := quartic_factorization_at_limit h hy V hV r
  have hlead : (a : ℂ) ^ 3 * (a - 1) ^ 3 * (a + 1) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact pow_ne_zero _ (by exact_mod_cast ha0)
      · exact pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast ha1))
    · have hh : (a : ℂ) ≠ -1 := by exact_mod_cast ham
      intro he
      apply hh
      linear_combination he
  rw [hr] at hf
  have hp : (∏ q : Fin 4, (r - V q)) = 0 := (mul_eq_zero.mp hf.symm).resolve_left hlead
  obtain ⟨q,hq,hq0⟩ := Finset.prod_eq_zero_iff.mp hp
  have hqV : r = V q := sub_eq_zero.mp hq0
  by_cases hqk : q = k
  · subst q
    exact hqV.trans (tendsto_nhds_unique (hV k) hpair.1)
  by_cases hql : q = l
  · subst q
    exact hqV.trans (tendsto_nhds_unique (hV l) hpair.2)
  obtain ⟨F,hF,he,ht⟩ := poleAt_zero_upper_limit (hrest q hqk hql)
  have hFr : F a = r := (tendsto_nhds_unique ht (hV q)).trans hqV.symm
  have hroot : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), d.G (F z) z = 0 := by
    filter_upwards [he,self_mem_nhdsWithin] with z hz him
    rw [← hz]
    exact hy.quartic q z him
  have hgt0 := Gt_zero_of_differentiable_upper_root d hF.differentiableAt.hasDerivAt
    (by simpa only [hFr] using hGy) hroot
  exact (hGt (by simpa only [hFr] using hgt0)).elim

theorem simple_branch_meet {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1) (k l : Fin 4)
    (hform : ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (a : ℂ) ∧ AnalyticAt ℂ B (a : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (a : ℂ), 0 ≤ z.im →
        y k z = A z + B z * (z-a) ^ (1/2 : ℂ) ∧ y l z = A z - B z * (z-a) ^ (1/2 : ℂ))
    (hrest : ∀ q : Fin 4, q ≠ k → q ≠ l → PoleAt 0 a (y q))
    (hbranch : ∃ r : ℂ, d.G r a = 0 ∧ d.Gy r a = 0 ∧ d.Gt r a ≠ 0) :
    MeetAt (1/2) a (y k) (y l) := by
  obtain ⟨A,B,hA,hB,he⟩ := hform
  obtain ⟨r,hr,hGy,hGt⟩ := hbranch
  have hrA := simple_root_is_pair_limit h hy ha0 ha1 ham k l hA hB he hrest hr hGy hGt
  have hroot : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ),
      d.G (A z + B z * Complex.sqrt (z-a)) z = 0 := by
    filter_upwards [he.filter_mono (upper_le_punctured_real a),self_mem_nhdsWithin] with z hz him
    have hyz := hy.quartic k z him
    rw [(hz him.le).1] at hyz
    simpa only [Complex.sqrt,one_div] using hyz
  have hB0 := coefficient_ne_zero_of_Gt d hA hB
    (by simpa only [hrA] using hGy) (by simpa only [hrA] using hGt) hroot
  exact ⟨A,B,hA,hB,hB0,he⟩

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
