module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDCarrier
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmMeasureGeneric
public import CatalanCore.Uniform.Content.Machine.M01Bridge
import all CatalanCore.Uniform.Content.Machine.M01Bridge
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDMeasureBase
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Content.Generic.UR
open Filter Finset HOL
open CatalanCore.Uniform CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Support
open scoped Polynomial Topology -- kernel-ok: proof-only polynomial notation, no evaluated formula

private theorem translated_carrier_measure (D : TranslatedArmDesign) (F : ClassDDesign)
    (A : ClassDArmBinding D F) (hD : D.Covers) (hStep : F.LownerStep)
    {e : ClosedExpr}
    (he : classIntegrateC (translatedType.conductor D)
      (translatedType.template D.compile) (translatedType.window D) = some e)
    {decay ρ μ : ℝ}
    (hDecay : HasScaledDecayD (classDPositiveFamily F) F.nativeScale 2 decay ρ)
    (hGap : 0 < decay + (translatedType.rootValue D e).eval)
    (hρ : 0 < ρ)
    (hμ : ρ / (decay + (translatedType.rootValue D e).eval) < μ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-μ) < |F.centre - (p : ℝ) / q| := by
  let v := (translatedType.rootValue D e).eval

  classical
  let Fam := classDPositiveFamily F
  let X : ℝ := translatedWindow D
  have hX : 0 < X := by
    dsimp only [X]
    exact_mod_cast translatedWindow_pos D
  have hContent : (v : EReal) ≤ liminf (fun k : ℕ =>
      masterIntContent (translatedValuation D (armScale D k))
        (primeWindow X⁻¹ (armScale D k)) 0 (armScale D k)) atTop := by
    dsimp only [v,X]
    rw [ConstructionType.rootValue_eval]
    have hWindow : translatedType.window D = translatedWindow D := rfl
    simpa only [translatedLaw,hWindow] using translatedType.root_contentC D hD he
  let c : Fam.ι → ℚ := fun i =>
    memberMultiplier (translatedValuation D) X (F.nativeScale i) v (Fam.Q i)
  have hScore (i : Fam.ι) (hi : Fam.Adm i) (p : ℕ) (hp : p.Prime)
      (j : ℕ) (hj : (Fam.Q i).coeff j ≠ 0) :
      translatedValuation D (F.nativeScale i) p ≤
        (padicValRat p ((Fam.Q i).coeff j) : WithTop ℤ) := by
    obtain ⟨hLen,hNodes⟩ := classD_arm_deleted A i hi
    change translatedValuation D (F.nativeScale i) p ≤
      (padicValRat p ((F.familyOf.Q i).coeff j) : WithTop ℤ)
    rw [A.polynomial_eq i hi]
    apply translated_family_score D (A.mode i) (A.mode_mem i hi)
      (F.nativeScale i) (F.deleted i).toList hLen hNodes p j hp
    simpa only [Fam,classDPositiveFamily,A.polynomial_eq i hi] using hj
  have hBetween : 1 / (decay + v) < μ / ρ := by
    apply (lt_div_iff₀ hρ).2
    simpa only [v,one_div, div_eq_mul_inv, mul_one, one_mul, mul_comm] using hμ
  obtain ⟨a, ha, ha'⟩ := exists_between hBetween
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  have hρb : ρ * b < μ := by
    simpa only [mul_comm] using (lt_div_iff₀ hρ).mp hb
  have hnv := classD_positive_nvWindow F hStep
    (μ := μ) ((one_div_pos.mpr hGap).trans ha) hab
  have hI (i : Fam.ι) (hi : Fam.Adm i) (j : ℕ) :
      ∃ z : ℤ, c i * (Fam.Q i).coeff j = z := by
    apply memberMultiplier_integral (translatedValuation D) hX _ _ _ j
      (fun p hp hj => hScore i hi p hp j hj)
    intro p hp hout
    have hRay := classD_arm_ray A i hi
    simpa only [← hRay] using translatedExterior D hD (i.1-1) p hp
      (by simpa only [hRay] using hout)
  have hLog : ∀ ε > 0, ∃ R : ℕ, ∀ i : Fam.ι, Fam.Adm i → R ≤ F.nativeScale i →
      Real.log (c i : ℝ) ≤ (-v + ε) * (F.nativeScale i : ℝ) ^ 2 := by
    intro ε hε
    have hlt : ((v-ε : ℝ) : EReal) < (v : EReal) :=
      EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
    obtain ⟨K,hK⟩ := eventually_atTop.mp
      (eventually_lt_of_lt_liminf (hlt.trans_le hContent))
    refine ⟨armScale D K, fun i hi hr => ?_⟩
    have hRay := classD_arm_ray A i hi
    have hk : K ≤ i.1 - 1 := by
      apply Nat.le_of_not_gt
      intro hl
      have hlt : armScale D (i.1 - 1) < armScale D K :=
        Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hl) hD.1
      exact ((hRay ▸ hr).not_gt) hlt
    have hLower := hK (i.1-1) hk
    rw [← hRay] at hLower
    by_cases hQ : Fam.Q i = 0
    · change Real.log (memberMultiplier (translatedValuation D) X
        (F.nativeScale i) v (Fam.Q i) : ℝ) ≤ _
      rw [memberMultiplier,if_pos hQ]
      exact (zeroMultiplier_log_le _ _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (sq_nonneg _))
    have hCoeff : ∃ j, (Fam.Q i).coeff j ≠ 0 := by
      by_contra! hz
      exact hQ (Polynomial.ext fun j => (hz j).trans (Polynomial.coeff_zero j).symm)
    obtain ⟨j,hj⟩ := hCoeff
    have hFinite (p : ℕ) (hp : p ∈ primeWindow X⁻¹ (F.nativeScale i)) :
        translatedValuation D (F.nativeScale i) p ≠ ⊤ := by
      intro hTop
      have hs := hScore i hi p (window_prime hX _ _ hp) j hj
      rw [hTop] at hs
      exact WithTop.not_top_le_coe _ hs
    have hUpper := content_upper (translatedValuation D (F.nativeScale i))
      (primeWindow X⁻¹ (F.nativeScale i)) (F.nativeScale i)
      (window_prime hX _) hFinite
    have hBound := EReal.coe_le_coe_iff.mp (hLower.le.trans hUpper)
    have hN : 0 < F.nativeScale i := Nat.mul_pos F.stride_pos hi.1
    have hPow : 0 < (F.nativeScale i : ℝ)^2 := pow_pos (by exact_mod_cast hN) 2
    have hCross := (le_div_iff₀ hPow).mp hBound
    change Real.log (memberMultiplier (translatedValuation D) X
      (F.nativeScale i) v (Fam.Q i) : ℝ) ≤ _
    rw [memberMultiplier,if_neg hQ]
    nlinarith only [hCross]
  obtain ⟨hc, hd, hn⟩ := rescaleContentFamily_m01 Fam F.nativeScale 2 c
    (Λ := -v) (fun i _ => memberMultiplier_pos (translatedValuation D) hX _ _ _)
    (fun i _ => SeqFamily.poly_natDegree (F.value i.1) (F.diagonal i.1) F.geometry i)
    hI hLog hDecay hnv
  refine measure_of_content_decay_nv (rescaleContentFamily Fam c) F.nativeScale 2
    (κ := 1) (K := 0) hc hd (by simpa only [sub_neg_eq_add] using hGap) hρ
    one_pos le_rfl (by decide) (by simp) ?_
    ⟨by simpa only [sub_neg_eq_add, sub_zero] using ha, hab⟩ hρb hn
  intro i _
  have h : ((Fam.deg i : ℕ) : ℝ) ≤ (F.nativeScale i : ℝ) := by
    exact_mod_cast classD_arm_degree A i
  simpa only [rescaleContentFamily, Nat.reduceSub, pow_one, one_mul, add_zero] using h

theorem translated_design_measure (D : TranslatedArmDesign) (hD : D.Covers)
    (lattice : ArmCarrierLattice D)
    (degree_ge : 2 ≤ (armRationalCarrier D hD lattice).effectiveStepDegree)
    (degree_le : (armRationalCarrier D hD lattice).effectiveStepDegree / 2 ≤ D.depth)
    {e : ClosedExpr}
    (he : classIntegrateC (translatedType.conductor D)
      (translatedType.template D.compile) (translatedType.window D) = some e)
    {decay rho mu : ℝ}
    (hDecay : HasScaledDecayD (classDPositiveFamily (armClassDCarrier D hD lattice))
      (armClassDCarrier D hD lattice).nativeScale 2 decay rho)
    (hGap : 0 < decay + (translatedType.rootValue D e).eval)
    (hRho : 0 < rho)
    (hMu : rho / (decay + (translatedType.rootValue D e).eval) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-mu) < |(armClassDCarrier D hD lattice).centre - (p : ℝ) / q|
 := by
  exact translated_carrier_measure D (armClassDCarrier D hD lattice)
    (armClassDCarrier_binding D hD lattice) hD
    (armClassDCarrier_step D hD lattice degree_ge degree_le) he hDecay hGap hRho hMu

#print axioms translated_design_measure
end CatalanCore.Uniform.Content.Generic.UR
