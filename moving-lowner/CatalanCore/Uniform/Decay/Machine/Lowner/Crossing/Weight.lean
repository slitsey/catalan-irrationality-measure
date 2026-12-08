module

public import CatalanCore.Uniform.Decay.Class.ClassDCarrier
public import CatalanCore.Decay.RayBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open MeasureTheory Filter Topology Set
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Jet

namespace CrossingAux

noncomputable def coneSineConstant (B : ℝ) : ℝ :=
  min (1 / 4) (Real.exp (-(Real.pi / 8)) / (2 * (B + 1)))

theorem coneSineConstant_pos {B : ℝ} (hB : 0 ≤ B) : 0 < coneSineConstant B :=
  lt_min (by norm_num) (by positivity)

theorem sine_guard_cone {x a B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hgap : ∀ k : ℤ, δ ≤ |x + a - k|) {z : ℂ} (hcone : |z.re - x| ≤ B * |z.im|) :
    (coneSineConstant B * δ) * Real.exp (Real.pi * |z.im|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * (z + (a : ℂ)))‖ := by
  let w := (Real.pi : ℂ) * (z + (a : ℂ))
  have hwim : |w.im| = Real.pi * |z.im| := by simp [w, abs_mul, Real.pi_pos.le]
  have hwre : w.re = Real.pi * (z.re + a) := by simp [w]
  have hc := coneSineConstant_pos hB
  by_cases hbig : 1 / 8 ≤ |z.im|
  · have hge : 3 / 8 ≤ |w.im| := by rw [hwim]; nlinarith [Real.pi_gt_three]
    have hs := CatalanCore.Decay.norm_sin_ge w hge
    rw [hwim] at hs
    have hκ : coneSineConstant B * δ ≤ 1 / 4 := by
      have hm := min_le_left (1 / 4 : ℝ) (Real.exp (-(Real.pi / 8)) / (2 * (B + 1)))
      change coneSineConstant B ≤ 1 / 4 at hm
      nlinarith
    exact (mul_le_mul_of_nonneg_right hκ (Real.exp_pos _).le).trans (by simpa [div_eq_mul_inv, mul_comm] using hs)
  · have hsmall : |z.im| < 1 / 8 := lt_of_not_ge hbig
    have hlow : δ / (2 * (B + 1)) ≤ ‖Complex.sin w‖ := by
      by_cases him : δ / (2 * (B + 1)) ≤ |z.im|
      · have hsinh : |Real.sinh w.im| ≤ ‖Complex.sin w‖ := by
          apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
          rw [sq_abs, CatalanCore.Decay.norm_sin_sq]
          nlinarith [sq_nonneg (Real.sin w.re)]
        have hself : |w.im| ≤ |Real.sinh w.im| := by
          rw [Real.abs_sinh]
          exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
        rw [hwim] at hself
        nlinarith [Real.pi_gt_three, abs_nonneg z.im]
      · have him' : 2 * (B + 1) * |z.im| < δ := by
          have hm : |z.im| < δ / (2 * (B + 1)) := lt_of_not_ge him
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (B + 1))).mp hm
          nlinarith
        have hmove : |z.re - x| ≤ δ / 2 := by nlinarith [abs_nonneg z.im]
        have hdist : ∀ k : ℤ, δ / 2 ≤ |z.re + a - k| := by
          intro k
          have he : x + a - (k : ℝ) = (x - z.re) + (z.re + a - k) := by ring
          have hh := abs_add_le (x - z.re) (z.re + a - (k : ℝ))
          rw [← he, abs_sub_comm x z.re] at hh
          linarith [hgap k]
        have hs := CatalanCore.Frame.two_mul_le_abs_sin_pi hdist
        have hnorm := CatalanCore.Decay.sin_re_le_norm w
        rw [hwre] at hnorm
        have hd : δ / (2 * (B + 1)) ≤ δ := by
          apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (B + 1))).mpr
          nlinarith
        linarith
    have hκ : coneSineConstant B ≤ Real.exp (-(Real.pi / 8)) / (2 * (B + 1)) := min_le_right _ _
    have hexp : Real.exp (Real.pi * |z.im|) ≤ Real.exp (Real.pi / 8) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc
      _ ≤ (Real.exp (-(Real.pi / 8)) / (2 * (B + 1)) * δ) * Real.exp (Real.pi / 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hκ hδ.le) hexp (Real.exp_pos _).le (by positivity)
      _ = δ / (2 * (B + 1)) := by
        have he : Real.exp (-(Real.pi / 8)) * Real.exp (Real.pi / 8) = 1 := by rw [← Real.exp_add]; simp
        field_simp
        nlinarith
      _ ≤ _ := hlow

private theorem majorant_scaled (P : Polynomial ℚ) {s t X : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hX : 1 ≤ X) (hst : s ≤ t * X) :
    polePolynomialMajorant P s ≤ polePolynomialMajorant P t * X ^ P.natDegree := by
  unfold polePolynomialMajorant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  calc
    _ ≤ ‖(P.coeff k : ℂ)‖ * (t * X) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst _) (norm_nonneg _)
    _ = (‖(P.coeff k : ℂ)‖ * t ^ k) * X ^ k := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hk') (by positivity)

theorem higherPoleK_scaled (m : ℕ) {c X : ℝ} (hc : 0 < c) (hX : 1 ≤ X) :
    higherPoleK m (c / X ^ 2) ≤ higherPoleK m c * X ^ (2 * (cotPolePolynomial m).natDegree + 4) := by
  have hX0 : 0 < X := by linarith
  have hs : 1 + (c / X ^ 2)⁻¹ ≤ (1 + c⁻¹) * X ^ 2 := by
    rw [inv_div]
    have hx2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
    field_simp
    nlinarith
  have hp := majorant_scaled (cotPolePolynomial m) (by positivity) (by positivity)
    (one_le_pow₀ hX : (1 : ℝ) ≤ X ^ 2) hs
  rw [← pow_mul] at hp
  unfold higherPoleK
  calc
    _ ≤ Real.pi ^ (m + 2) * (polePolynomialMajorant (cotPolePolynomial m) (1 + c⁻¹) *
        X ^ (2 * (cotPolePolynomial m).natDegree)) / (c / X ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (sq_nonneg _)
    _ = _ := by rw [pow_add]; field_simp <;> ring

theorem sourceBound_scaled (D : ClassDRationalDesign) {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ X : ℝ, 1 ≤ X →
      D.sourceBound (c / X ^ 2) ≤ C * X ^ K := by
  let E (j : Fin D.poleCount) : ℕ := 2 * (cotPolePolynomial ((D.pole j).order - 2)).natDegree + 4
  let K : ℕ := 2 + ∑ j, E j
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hEK (j : Fin D.poleCount) : E j ≤ K := by
    have hj := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin D.poleCount))) => Nat.zero_le (E i)) (Finset.mem_univ j)
    dsimp [K]
    omega
  refine ⟨D.sourceBound c + 1, by linarith [D.sourceBound_nonneg hc], K, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hmain : D.sourceBound (c / X ^ 2) ≤ D.sourceBound c * X ^ K := by
    unfold ClassDRationalDesign.sourceBound
    rw [add_mul, Finset.sum_mul]
    apply add_le_add
    · calc
        _ = (Real.pi * (∑ j, ‖D.simpleWeight j‖) / c) * X ^ 2 := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hK) (by positivity)
    · apply Finset.sum_le_sum
      intro j hj
      have hh := higherPoleK_scaled ((D.pole j).order - 2) hc hX
      have hm := pow_le_pow_right₀ hX (hEK j)
      have hpos := higherPoleK_nonneg ((D.pole j).order - 2) hc
      calc
        _ ≤ ‖((D.pole j).weight : ℂ)‖ * (higherPoleK ((D.pole j).order - 2) c * X ^ E j) :=
          mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _ ≤ ‖((D.pole j).weight : ℂ)‖ * (higherPoleK ((D.pole j).order - 2) c * X ^ K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hpos) (norm_nonneg _)
        _ = _ := by ring
  exact hmain.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hX0.le _))

end CrossingAux

end CatalanCore.Uniform.Decay.Machine.Lowner
