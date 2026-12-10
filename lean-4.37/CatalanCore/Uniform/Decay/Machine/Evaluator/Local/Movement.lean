module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.Polynomial
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LocalProof
open scoped BigOperators
variable {n : ℕ}

private theorem move_mul {a a' b b' : ℂ} {A A' B B' : ℝ}
    (ha : ‖a‖ ≤ A) (hda : ‖a' - a‖ ≤ A' - A)
    (hb : ‖b‖ ≤ B) (hdb : ‖b' - b‖ ≤ B' - B) :
    ‖a * b‖ ≤ A * B ∧ ‖a' * b' - a * b‖ ≤ A' * B' - A * B := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  have hdA : 0 ≤ A' - A := (norm_nonneg _).trans hda
  have hdB : 0 ≤ B' - B := (norm_nonneg _).trans hdb
  have hb' : ‖b'‖ ≤ B' := by
    have hh : ‖b'‖ ≤ ‖b' - b‖ + ‖b‖ := by
      calc
        _ = ‖(b' - b) + b‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hh.trans (add_le_add hdb hb)]
  constructor
  · rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) hA
  · calc
      _ = ‖(a' - a) * b' + a * (b' - b)‖ := by congr 1; ring
      _ ≤ ‖a' - a‖ * ‖b'‖ + ‖a‖ * ‖b' - b‖ := by simpa only [norm_mul] using norm_add_le ((a' - a) * b') (a * (b' - b))
      _ ≤ (A' - A) * B' + A * (B' - B) :=
        add_le_add (mul_le_mul hda hb' (norm_nonneg _) hdA)
          (mul_le_mul ha hdb (norm_nonneg _) hA)
      _ = _ := by ring

private theorem move_pow {a a' : ℂ} {A dA : ℝ} (ha : ‖a‖ ≤ A)
    (hda : ‖a' - a‖ ≤ dA) (j : ℕ) :
    ‖a ^ j‖ ≤ A ^ j ∧ ‖a' ^ j - a ^ j‖ ≤ (A + dA) ^ j - A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa only [pow_succ] using move_mul ih.1 ih.2 ha (by simpa using hda)

private theorem move_prod {ι : Type*} (s : Finset ι) {f f' : ι → ℂ} {F dF : ι → ℝ}
    (hf : ∀ k ∈ s, ‖f k‖ ≤ F k) (hdf : ∀ k ∈ s, ‖f' k - f k‖ ≤ dF k) :
    ‖∏ k ∈ s, f k‖ ≤ ∏ k ∈ s, F k ∧
      ‖(∏ k ∈ s, f' k) - ∏ k ∈ s, f k‖ ≤ (∏ k ∈ s, (F k + dF k)) - ∏ k ∈ s, F k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hh := move_mul (a' := f' k) (A' := F k + dF k) (hf k (by simp)) (by simpa using hdf k (by simp))
      (ih (fun k h => hf k (by simp [h])) (fun k h => hdf k (by simp [h]))).1
      (ih (fun k h => hf k (by simp [h])) (fun k h => hdf k (by simp [h]))).2
    simpa only [Finset.prod_insert hk] using hh

theorem movement (p : List (Term n)) {x x' X dX : Fin n → ℝ} {t t' T dT W dW : ℝ}
    {w w' : ℂ} (hx : ∀ k, |x k| ≤ X k) (hx' : ∀ k, |x' k - x k| ≤ dX k)
    (ht : |t| ≤ T) (ht' : |t' - t| ≤ dT) (hw : ‖w‖ ≤ W) (hw' : ‖w' - w‖ ≤ dW) :
    ‖polyVal p x' t' w' - polyVal p x t w‖ ≤
      absVal p (X + dX) (T + dT) (W + dW) - absVal p X T W := by
  induction p with
  | nil => simp [polyVal, absVal]
  | cons m p ih =>
    have hc : ‖(m.a : ℂ) + m.b * Complex.I‖ ≤ |(m.a : ℝ)| + |(m.b : ℝ)| := by
      simpa only [norm_mul, Complex.norm_ratCast, Complex.norm_I, mul_one] using
        norm_add_le (m.a : ℂ) (m.b * Complex.I)
    have hp := move_prod (Finset.univ : Finset (Fin n)) (f := fun k => (x k : ℂ) ^ m.e k) (f' := fun k => (x' k : ℂ) ^ m.e k) (F := fun k => X k ^ m.e k) (dF := fun k => (X k + dX k) ^ m.e k - X k ^ m.e k)
      (fun k _ => (move_pow (a := (x k : ℂ)) (a' := (x' k : ℂ)) (A := X k) (dA := dX k) (by simpa using hx k) (by simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hx' k) (m.e k)).1)
      (fun k _ => (move_pow (a := (x k : ℂ)) (a' := (x' k : ℂ)) (A := X k) (dA := dX k) (by simpa using hx k) (by simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hx' k) (m.e k)).2)
    simp only [add_sub_cancel] at hp
    have hcp := move_mul hc (a' := (m.a : ℂ) + m.b * Complex.I) (A' := |(m.a : ℝ)| + |(m.b : ℝ)|) (by simp) hp.1 hp.2
    have hct := move_mul hcp.1 hcp.2
      (move_pow (a := (t : ℂ)) (a' := (t' : ℂ)) (A := T) (dA := dT) (by simpa using ht) (by simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using ht') m.i).1
      (move_pow (a := (t : ℂ)) (a' := (t' : ℂ)) (A := T) (dA := dT) (by simpa using ht) (by simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using ht') m.i).2
    have hterm := (move_mul hct.1 hct.2 (move_pow hw hw' m.j).1 (move_pow hw hw' m.j).2).2
    simp only [polyVal, absVal, List.map_cons, List.sum_cons] at ih ⊢
    rw [show ∀ a b c d : ℂ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring]
    exact (norm_add_le _ _).trans ((add_le_add hterm ih).trans_eq (by simp only [Pi.add_apply]; ring))

end CatalanCore.Uniform.Decay.Machine.LocalProof


