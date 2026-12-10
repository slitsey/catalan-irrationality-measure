/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

The finite root enumeration and local distinctness argument are adapted from
TauCeti/Analysis/Polynomial/SimpleRoots/{Basic,Covering}.lean.
-/
module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Basic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem upper_separable {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {z : ℂ} (hz : 0 < z.im) (hw : z ≠ d.w) :
    (d.GPolynomial z).Separable := by
  rw [Polynomial.separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ) _ _).mpr
  intro y
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hy : d.G y z = 0
  · exact Or.inr (upper_simple h hz hw hy)
  · exact Or.inl hy

theorem local_enumeration_of_separable {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm : z ≠ -1)
    (hsep : (d.GPolynomial z).Separable) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ f : Fin 4 → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (f i) U) ∧ ∀ t ∈ U,
        Function.Injective (fun i => f i t) ∧ ∀ y : ℂ, d.G y t = 0 ↔ ∃ i, f i t = y := by
  classical
  have hdeg : (d.GPolynomial z).natDegree = 4 := h.degree z hz0 hz1 hzm
  have hcard : (d.GPolynomial z).roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, hdeg]
  let E := (d.GPolynomial z).roots.toFinset.equivFinOfCardEq hcard
  let r : Fin 4 → ℂ := fun i => E.symm i
  have hr : Function.Injective r := Subtype.val_injective.comp E.symm.injective
  have hroot (i : Fin 4) : d.G (r i) z = 0 :=
    (mem_roots hsep.ne_zero).mp (Multiset.mem_toFinset.mp (E.symm i).property)
  have hsimple (i : Fin 4) : d.Gy (r i) z ≠ 0 := by
    have he := hsep.aeval_derivative_ne_zero (show Polynomial.aeval (r i) (d.GPolynomial z) = 0 by
      simpa only [Polynomial.coe_aeval_eq_eval, AlgebraicData.G] using hroot i)
    simpa only [Polynomial.coe_aeval_eq_eval, AlgebraicData.Gy] using he
  choose f hfa hfz hfr _ using fun i => quartic_local_root d (hroot i) (hsimple i)
  have hInj : ∀ᶠ t in 𝓝 z, Function.Injective (fun i => f i t) := by
    simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, eventually_all]
    intro i a hia
    exact ((hfa i).continuousAt.ne_iff_eventually_ne (hfa a).continuousAt).mp
      (by simpa only [hfz] using hr.ne hia)
  have hRoots : ∀ᶠ t in 𝓝 z, ∀ i, d.G (f i t) t = 0 := eventually_all.mpr hfr
  have hAnalytic : ∀ᶠ t in 𝓝 z, ∀ i, AnalyticAt ℂ (f i) t :=
    eventually_all.mpr (fun i => (hfa i).eventually_analyticAt)
  have hDegree : ∀ᶠ t in 𝓝 z, (d.GPolynomial t).natDegree = 4 := by
    filter_upwards [eventually_ne_nhds hz0,eventually_ne_nhds hz1,eventually_ne_nhds hzm] with t ht0 ht1 htm
    exact h.degree t ht0 ht1 htm
  have hall := hAnalytic.and (hInj.and (hRoots.and hDegree))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine ⟨ball z R, isOpen_ball, mem_ball_self hR, f, ?_, ?_⟩
  · intro i t ht
    exact (hball t ht).1 i
  · intro t ht
    obtain ⟨_, hi, hroots, hd⟩ := hball t ht
    refine ⟨hi, ?_⟩
    let S : Finset ℂ := Finset.univ.image (fun i => f i t)
    have hS : S.card = 4 := by
      rw [Finset.card_image_of_injective _ hi]
      simp
    have hSn : ∀ y ∈ S, (d.GPolynomial t).eval y = 0 := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hroots i
    have hp : d.GPolynomial t ≠ 0 := by intro he; rw [he, natDegree_zero] at hd; norm_num at hd
    have heq := roots_eq_of_natDegree_le_card_of_ne_zero hSn (by rw [hd, hS]) hp
    intro y
    change (d.GPolynomial t).IsRoot y ↔ _
    rw [← mem_roots hp, heq]
    simp only [S, Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]

theorem local_enumeration {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {z : ℂ} (hz : 0 < z.im) (hw : z ≠ d.w) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ f : Fin 4 → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (f i) U) ∧ ∀ t ∈ U,
        Function.Injective (fun i => f i t) ∧ ∀ y : ℂ, d.G y t = 0 ↔ ∃ i, f i t = y := by
  exact local_enumeration_of_separable h (upper_ne_real hz 0) (upper_ne_real hz 1)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using upper_ne_real hz (-1))
    (upper_separable h hz hw)

#print axioms local_enumeration

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

