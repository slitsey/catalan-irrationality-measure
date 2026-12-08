module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeHeadDigit
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineActualScale
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffinePrefixSound
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePrefixSound

public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

private theorem affine_leading_term_scale (p i e m : ℕ) (s c a : ℚ) :
    lownerLambdaLeadingTerm p i e m s (a * c) =
      a * lownerLambdaLeadingTerm p i e m s c := by
  unfold lownerLambdaLeadingTerm
  split <;> simp [mul_assoc]

private theorem affine_hurwitz_prefix_value (label : ℕ) (phase coeff : ℚ)
    (n j : ℕ) (hj : j ≤ n) :
    (((⟨label, phase, 1, coeff⟩ : LownerHurwitzTerm).prefix n)[j]?.getD LownerDigit.zero).value =
      ∑ k ∈ range j, coeff / ((k : ℚ) + phase) := by
  rw [(lownerHurwitz_prefix_read ⟨label, phase, 1, coeff⟩ n).2 j hj]
  simp only [Option.getD_some]
  apply sum_congr rfl
  intro k _
  rw [lownerHurwitz_simple_value, add_comm phase, div_eq_mul_inv]

private theorem affine_hurwitz_prefix_derivative (label : ℕ) (phase coeff : ℚ)
    (n j : ℕ) (hj : j ≤ n) :
    (((⟨label, phase, 1, coeff⟩ : LownerHurwitzTerm).prefix n)[j]?.getD LownerDigit.zero).derivative =
      ∑ k ∈ range j, -(coeff / ((k : ℚ) + phase) ^ 2) := by
  rw [(lownerHurwitz_prefix_read ⟨label, phase, 1, coeff⟩ n).2 j hj]
  simp only [Option.getD_some]
  apply sum_congr rfl
  intro k _
  rw [lownerHurwitz_simple_derivative, add_comm phase, div_eq_mul_inv, inv_pow, neg_mul]

/-- A retained head's folded prefix identity is homogeneous in its
coefficient. The same geometric read therefore applies to each affine
coefficient, including a coefficient that vanishes identically. -/
theorem affineFoldedHead_digit (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hD : D.Covers) (hM : M ∈ D.modes)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hLarge : (armModePrimeEnd D M) ^ 2 * n < p ^ 2)
    (i : LownerFormulaIndex) (w : LownerFormulaWindow) (σ : Fin p) (j b : ℕ) (deleted : List ℕ)
    (hNode : σ.val + p * j < n + 2 * armModeSuffixAt M n)
    (hw : w ∈ i.groups.windows) (hg : σ ∈ armClassGoodResidues i n p deleted w b)
    (t : ℚ × ℕ × ℚ) (ht : t ∈ D.collectedTerms) (htnz : t.2.2 ≠ 0)
    (head : LownerArmHead) (hShift : head.shift = t.1) (c : ℚ) :
    let u := (p : ZMod (armConductor D)).val
    let a := lownerArmClass D M u
    let x := (p : ℚ) / n
    head ∈ a.heads → a.lowerEnd < x → ArmClassCutRead a x i →
    let key := lownerArmDigitCount w head.label j a.periods (i.floors[head.label]?.getD 0)
    (∑ k ∈ range key, c / ((k : ℚ) + head.phase)) =
      ∑ k ∈ range (σ.val + p * j), lownerLambdaLeadingTerm p
        (armModeMoveAt M n t.1 + k) 1 1 t.1 c ∧
    (∑ k ∈ range key, -(c / ((k : ℚ) + head.phase) ^ 2)) =
      ∑ k ∈ range (σ.val + p * j), lownerLambdaLeadingTerm p
        (armModeMoveAt M n t.1 + k) 2 2 t.1 (-c) := by
  dsimp only
  intro hh hx hr
  let a := lownerArmClass D M (p : ZMod (armConductor D)).val
  let key := lownerArmDigitCount w head.label j a.periods (i.floors[head.label]?.getD 0)
  have hk : key ≤ a.periods := min_le_left _ _
  have H := armClass_native_head_digit D M hD hM hn hp hLarge i w σ j b deleted
    hNode hw hg t ht head hShift hh hx hr
  let S (q : ℚ) := ∑ k ∈ range key, q / ((k : ℚ) + head.phase)
  let E (q : ℚ) := ∑ k ∈ range key, -(q / ((k : ℚ) + head.phase) ^ 2)
  let V (q : ℚ) := ∑ k ∈ range (σ.val + p * j), lownerLambdaLeadingTerm p
    (armModeMoveAt M n t.1 + k) 1 1 t.1 q
  let Dg (q : ℚ) := ∑ k ∈ range (σ.val + p * j), lownerLambdaLeadingTerm p
    (armModeMoveAt M n t.1 + k) 2 2 t.1 (-q)
  change S c = V c ∧ E c = Dg c
  have hV : S t.2.2 = V t.2.2 := by
    have h := congrArg LownerDigit.value H
    rw [affine_hurwitz_prefix_value _ _ _ _ _ hk] at h
    exact h
  have hDg : E t.2.2 = Dg t.2.2 := by
    have h := congrArg LownerDigit.derivative H
    rw [affine_hurwitz_prefix_derivative _ _ _ _ _ hk] at h
    exact h
  have hS (q q' : ℚ) : S (q * q') = q * S q' := by
    simp only [S, mul_div_assoc, ← Finset.mul_sum]
  have hE (q q' : ℚ) : E (q * q') = q * E q' := by
    simp only [E, mul_div_assoc, ← mul_neg, ← Finset.mul_sum]
  have hVs (q q' : ℚ) : V (q * q') = q * V q' := by
    simp only [V, affine_leading_term_scale, ← Finset.mul_sum]
  have hDs (q q' : ℚ) : Dg (q * q') = q * Dg q' := by
    simp only [Dg, ← mul_neg, affine_leading_term_scale, ← Finset.mul_sum]
  rw [← div_mul_cancel₀ c htnz, hS, hE, hVs, hDs, hV, hDg]
  exact ⟨rfl, rfl⟩

#print axioms affineFoldedHead_digit

end CatalanCore.Uniform.Content.Generic.UR
