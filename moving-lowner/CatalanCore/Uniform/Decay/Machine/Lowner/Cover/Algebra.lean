module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Defs

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Polynomial Set Complex

@[simp] theorem eval_C (r : ℝ) (z : ℂ) : eval (C r) z = (r : ℂ) := by simp [eval]
@[simp] theorem eval_X (z : ℂ) : eval (X : Polynomial ℝ) z = z := by simp [eval]
@[simp] theorem eval_add (p q : Polynomial ℝ) (z : ℂ) : eval (p+q) z = eval p z + eval q z := by simp [eval]
@[simp] theorem eval_sub (p q : Polynomial ℝ) (z : ℂ) : eval (p-q) z = eval p z - eval q z := by simp [eval]
@[simp] theorem eval_mul (p q : Polynomial ℝ) (z : ℂ) : eval (p*q) z = eval p z * eval q z := by simp [eval]
@[simp] theorem eval_pow (p : Polynomial ℝ) (m : ℕ) (z : ℂ) : eval (p^m) z = eval p z ^ m := by simp [eval]

private theorem eval_list_prod (ps : List (Polynomial ℝ)) (z : ℂ) :
    eval ps.prod z = (ps.map fun p => eval p z).prod := by
  induction ps with
  | nil => simp [eval]
  | cons p ps ih => simp [ih]

@[simp] theorem eval_poles (heads : List (ℝ × ℕ)) (z : ℂ) :
    eval (poles heads) z = z * (heads.map fun h => (z-(h.1 : ℂ))^h.2).prod := by
  simp only [poles, eval_mul, eval_X, eval_list_prod, List.map_map, Function.comp_def,
    eval_pow, eval_sub, eval_X, eval_C]

@[simp] theorem eval_branches (roots : List ℝ) (z : ℂ) :
    eval (branches roots) z = (roots.map fun r : ℝ => z-(r : ℂ)).prod := by
  simp only [branches, eval_list_prod, List.map_map, Function.comp_def, eval_sub, eval_X, eval_C]

private theorem sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

private theorem sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro hh
  have hs := sqrt_sq z
  rw [hh, zero_pow (by decide)] at hs
  exact hz hs.symm

namespace Data

@[simp] theorem z_deck (d : Data) (w : ℂ) : d.z (deck w) = d.z w := projection_deck _ _ _
@[simp] theorem z_I (d : Data) : d.z I = (d.ξ : ℂ) + (d.η : ℂ)*I := projection_I _ _

private theorem z_sub_real_ne_zero (d : Data) (hη : 0 < d.η) {w : ℂ} (hw : w ∈ upper) (r : ℝ) :
    d.z w - (r : ℂ) ≠ 0 := by
  have hp : 0 < (d.z w).im := projection_mem_upper d.ξ hη hw
  intro hh
  have hi := congrArg Complex.im (sub_eq_zero.mp hh)
  simp only [Complex.ofReal_im] at hi
  linarith

/-- All principal real radicals are nonvanishing above the real axis. -/
theorem piValue_ne_zero (d : Data) (hη : 0 < d.η) {w : ℂ} (hw : w ∈ upper) : d.piValue w ≠ 0 := by
  have hp : eval d.P (d.z w) ≠ 0 := by
    rw [P, eval_poles]
    apply mul_ne_zero
    · simpa only [Complex.ofReal_zero, sub_zero] using z_sub_real_ne_zero d hη hw 0
    · apply List.prod_ne_zero
      intro ha
      obtain ⟨h, hh, he⟩ := List.mem_map.mp ha
      exact pow_ne_zero _ (z_sub_real_ne_zero d hη hw h.1) he
  exact mul_ne_zero (mul_ne_zero hp (sqrt_ne_zero (by simpa using z_sub_real_ne_zero d hη hw 1)))
    (sqrt_ne_zero (z_sub_real_ne_zero d hη hw d.e))

@[simp] theorem piValue_deck (d : Data) (w : ℂ) : d.piValue (deck w) = d.piValue w := by simp only [piValue, z_deck]
@[simp] theorem realRoots_deck (d : Data) (w : ℂ) : d.realRoots (deck w) = d.realRoots w := by
  simp only [realRoots, z_deck]

@[simp] theorem y_deck (d : Data) (w : ℂ) : d.y (deck w) = -d.y w := by
  simp only [y, z_deck, tipRoot_deck, realRoots_deck]
  ring

@[simp] theorem y_I (d : Data) : d.y I = 0 := by simp [y]

theorem realRoots_sq (d : Data) (w : ℂ) : d.realRoots w ^ 2 = eval (branches d.roots) (d.z w) := by
  rw [eval_branches]
  unfold realRoots
  induction d.roots with
  | nil => simp
  | cons r roots ih => simp only [List.map_cons, List.prod_cons, mul_pow, sqrt_sq, ih]

theorem piValue_sq (d : Data) (w : ℂ) : d.piValue w ^ 2 = eval d.E (d.z w) := by
  simp only [piValue, E, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_pow, sqrt_sq]
  norm_num

/-- The N1 coefficient identity is exactly the curve equation on the concrete cover. -/
theorem y_sq (d : Data) (h : d.Admissible) {w : ℂ} (hw : w ∈ upper) :
    d.y w ^ 2 = eval d.N (d.z w)^2 - d.piValue w^2 := by
  have hc := congrArg (fun p => eval p (d.z w)) h.characteristic
  simp only [eval_sub, eval_pow, eval_mul, eval_C, ← piValue_sq] at hc
  have hQ : eval d.Q (d.z w) = tipRoot d.η w^2 := by
    simp only [Q, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    rw [tipRoot_sq d.ξ d.η (upper_ne_zero hw)]
    simp only [z, Complex.ofReal_pow]
  have hA : (Real.sqrt d.A : ℂ)^2 = (d.A : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h.A_pos.le]
  rw [hQ] at hc
  calc
    d.y w^2 = (d.A : ℂ) * eval d.H (d.z w)^2 * tipRoot d.η w^2 * eval (branches d.roots) (d.z w) := by
      simp only [y, mul_pow, hA, realRoots_sq]
    _ = _ := hc.symm

/-- The two algebraic exponentials multiply to one. -/
theorem phaseExp_product (d : Data) (h : d.Admissible) {w : ℂ} (hw : w ∈ upper) :
    d.phaseExp w * ((eval d.N (d.z w) - d.y w) / d.piValue w) = 1 := by
  have hp := d.piValue_ne_zero h.η_pos hw
  have hy := d.y_sq h hw
  unfold phaseExp
  field_simp
  linear_combination -hy

theorem phaseExp_ne_zero (d : Data) (h : d.Admissible) {w : ℂ} (hw : w ∈ upper) :
    d.phaseExp w ≠ 0 := by
  intro hz
  have hh := d.phaseExp_product h hw
  rw [hz, zero_mul] at hh
  exact zero_ne_one hh

theorem phaseExp_deck (d : Data) (h : d.Admissible) {w : ℂ} (hw : w ∈ upper) :
    d.phaseExp (deck w) = (d.phaseExp w)⁻¹ := by
  have hh := d.phaseExp_product h hw
  have he : d.phaseExp (deck w) = (eval d.N (d.z w) - d.y w) / d.piValue w := by
    simp only [phaseExp, z_deck, y_deck, piValue_deck, sub_eq_add_neg]
  rw [he]
  exact eq_inv_of_mul_eq_one_right hh

@[simp] theorem phaseExp_I (d : Data) (h : d.Admissible) : d.phaseExp I = 1 := by
  simp only [phaseExp, y_I, add_zero, z_I, h.tip_mark]
  exact div_self (d.piValue_ne_zero h.η_pos I_mem_upper)

end Data

#print axioms Data.piValue_ne_zero
#print axioms Data.y_sq
#print axioms Data.y_deck
#print axioms Data.phaseExp_ne_zero
#print axioms Data.phaseExp_deck

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux



