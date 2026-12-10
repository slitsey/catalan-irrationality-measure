module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Arithmetic
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

private theorem pow_increment_mono {x y r : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 0 ≤ r) (n : ℕ) :
    (x + r) ^ n - x ^ n ≤ (y + r) ^ n - y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hinc : 0 ≤ (x + r) ^ n - x ^ n := sub_nonneg.mpr (pow_le_pow_left₀ hx (by linarith) n)
    have h1 := mul_le_mul ih (show x + r ≤ y + r by linarith) (by positivity : 0 ≤ x + r)
      (sub_nonneg.mpr (pow_le_pow_left₀ (hx.trans hxy) (by linarith) n))
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy n) hr
    simp only [pow_succ]
    nlinarith

private theorem weighted_increment_mono {a b x y r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 0 ≤ r) (n : ℕ) :
    b * (x + r) ^ n - a * x ^ n ≤ b * (y + r) ^ n - a * y ^ n := by
  have h1 := mul_le_mul_of_nonneg_left (pow_increment_mono hx hxy hr n) ha
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ x + r)
    (show x + r ≤ y + r by linarith) n) (sub_nonneg.mpr hab)
  nlinarith

 theorem absVal_mono {n : ℕ} (p : List (Term n)) {X Y : Fin n → ℝ} {T S W V : ℝ}
    (hX : ∀ k, 0 ≤ X k) (hXY : ∀ k, X k ≤ Y k) (hT : 0 ≤ T) (hTS : T ≤ S)
    (hW : 0 ≤ W) (hWV : W ≤ V) : absVal p X T W ≤ absVal p Y S V := by
  induction p with
  | nil => simp [absVal]
  | cons m p ih =>
    simp only [absVal, List.map_cons, List.sum_cons] at ih ⊢
    apply add_le_add _ ih
    have hprod0 : 0 ≤ ∏ k, X k ^ m.e k := Finset.prod_nonneg fun k _ => pow_nonneg (hX k) _
    have hprodY0 : 0 ≤ ∏ k, Y k ^ m.e k := Finset.prod_nonneg fun k _ => pow_nonneg ((hX k).trans (hXY k)) _
    have hprod : (∏ k, X k ^ m.e k) ≤ ∏ k, Y k ^ m.e k :=
      Finset.prod_le_prod₀ (fun k _ => pow_nonneg (hX k) _) (fun k _ => pow_le_pow_left₀ (hX k) (hXY k) _)
    have hcoef : 0 ≤ |(m.a : ℝ)| + |(m.b : ℝ)| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hprod hcoef) (pow_le_pow_left₀ hT hTS _)
        (pow_nonneg hT _) (mul_nonneg hcoef hprodY0))
      (pow_le_pow_left₀ hW hWV _) (pow_nonneg hW _)
      (mul_nonneg (mul_nonneg hcoef hprodY0) (pow_nonneg (hT.trans hTS) _))

 theorem absVal_nonneg {n : ℕ} (p : List (Term n)) {X : Fin n → ℝ} {T W : ℝ}
    (hX : ∀ k, 0 ≤ X k) (hT : 0 ≤ T) (hW : 0 ≤ W) : 0 ≤ absVal p X T W := by
  unfold absVal
  apply List.sum_nonneg
  intro a ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hp : 0 ≤ ∏ k, X k ^ m.e k := Finset.prod_nonneg fun k _ => pow_nonneg (hX k) _
  exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hp)
    (pow_nonneg hT _)) (pow_nonneg hW _)

 theorem absVal_increment_mono {n : ℕ} (p : List (Term n)) {X Y : Fin n → ℝ} {T W V r : ℝ}
    (hX : ∀ k, 0 ≤ X k) (hXY : ∀ k, X k ≤ Y k) (hT : 0 ≤ T)
    (hW : 0 ≤ W) (hWV : W ≤ V) (hr : 0 ≤ r) :
    absVal p Y T (W + r) - absVal p X T W ≤
      absVal p Y T (V + r) - absVal p X T V := by
  induction p with
  | nil => simp [absVal]
  | cons m p ih =>
    let a := (|(m.a : ℝ)| + |(m.b : ℝ)|) * (∏ k, X k ^ m.e k) * T ^ m.i
    let b := (|(m.a : ℝ)| + |(m.b : ℝ)|) * (∏ k, Y k ^ m.e k) * T ^ m.i
    have hp0 : 0 ≤ ∏ k, X k ^ m.e k := Finset.prod_nonneg fun k _ => pow_nonneg (hX k) _
    have hp : (∏ k, X k ^ m.e k) ≤ ∏ k, Y k ^ m.e k :=
      Finset.prod_le_prod₀ (fun k _ => pow_nonneg (hX k) _) (fun k _ => pow_le_pow_left₀ (hX k) (hXY k) _)
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hp0) (pow_nonneg hT _)
    have hab : a ≤ b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (add_nonneg (abs_nonneg _) (abs_nonneg _))) (pow_nonneg hT _)
    have hterm := weighted_increment_mono ha hab hW hWV hr m.j
    simp only [absVal, List.map_cons, List.sum_cons] at ih ⊢
    dsimp [a, b] at hterm
    linarith

 theorem dev_nonneg {n : ℕ} (p : List (Term n)) {lo hi : Fin n → ℚ} {T W dW : ℚ}
    (hbox : ∀ k, lo k ≤ hi k) (hT : 0 ≤ T) (hW : 0 ≤ W) (hdW : 0 ≤ dW) :
    0 ≤ dev p lo hi T 0 W dW := by
  rw [dev, sub_nonneg]
  have he := absVal_mono p (X := fun k => (|midpoint lo hi k| : ℚ))
    (Y := fun k => ((|midpoint lo hi k| + halfwidth lo hi k : ℚ) : ℝ))
    (T := T) (S := T) (W := W) (V := W + dW)
    (fun k => by positivity) (fun k => by
      have hk := hbox k
      simp only [halfwidth, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (by norm_num)))
    (by exact_mod_cast hT) le_rfl (by exact_mod_cast hW) (by exact_mod_cast le_add_of_nonneg_right hdW)
  have hcast : ((majorant p (fun k => |midpoint lo hi k|) T W : ℚ) : ℝ) ≤
      ((majorant p (fun k => |midpoint lo hi k| + halfwidth lo hi k) (T + 0) (W + dW) : ℚ) : ℝ) := by
    rw [majorant_cast, majorant_cast]
    simpa only [Rat.cast_add, Rat.cast_zero, add_zero] using he
  exact_mod_cast hcast

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
