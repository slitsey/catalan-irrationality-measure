module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

abbrev Gaussian := ℚ × ℚ

def add (z w : Gaussian) : Gaussian := (z.1 + w.1, z.2 + w.2)
def sub (z w : Gaussian) : Gaussian := (z.1 - w.1, z.2 - w.2)
def mul (z w : Gaussian) : Gaussian := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def scale (a : ℚ) (z : Gaussian) : Gaussian := (a * z.1, a * z.2)
def sq (z : Gaussian) : ℚ := z.1 ^ 2 + z.2 ^ 2
def inv (z : Gaussian) : Gaussian := (z.1 / sq z, -z.2 / sq z)
def abs1 (z : Gaussian) : ℚ := |z.1| + |z.2|
def absM (z : Gaussian) : ℚ := max |z.1| |z.2|
def pow (z : Gaussian) : ℕ → Gaussian
  | 0 => (1, 0)
  | k + 1 => mul (pow z k) z

def eval {n : ℕ} (p : List (Term n)) (x : Fin n → ℚ) (t : ℚ) (z : Gaussian) : Gaussian :=
  p.foldr (fun m s => add (scale ((∏ k, x k ^ m.e k) * t ^ m.i)
    (mul (m.a, m.b) (pow z m.j))) s) (0, 0)

def majorant {n : ℕ} (p : List (Term n)) (X : Fin n → ℚ) (T W : ℚ) : ℚ :=
  (p.map fun m => (|m.a| + |m.b|) * (∏ k, X k ^ m.e k) * T ^ m.i * W ^ m.j).sum

def midpoint {n : ℕ} (lo hi : Fin n → ℚ) (k : Fin n) : ℚ := (lo k + hi k) / 2
def halfwidth {n : ℕ} (lo hi : Fin n → ℚ) (k : Fin n) : ℚ := (hi k - lo k) / 2

def dev {n : ℕ} (p : List (Term n)) (lo hi : Fin n → ℚ) (T dT W dW : ℚ) : ℚ :=
  majorant p (fun k => |midpoint lo hi k| + halfwidth lo hi k) (T + dT) (W + dW) -
    majorant p (fun k => |midpoint lo hi k|) T W

@[simp] theorem toC_add (z w : Gaussian) : toC (add z w) = toC z + toC w := by
  apply Complex.ext <;> simp [toC, add]
@[simp] theorem toC_sub (z w : Gaussian) : toC (sub z w) = toC z - toC w := by
  apply Complex.ext <;> simp [toC, sub]
@[simp] theorem toC_mul (z w : Gaussian) : toC (mul z w) = toC z * toC w := by
  apply Complex.ext <;> simp [toC, mul] <;> ring
@[simp] theorem toC_scale (a : ℚ) (z : Gaussian) : toC (scale a z) = (a : ℂ) * toC z := by
  apply Complex.ext <;> simp [toC, scale]
@[simp] theorem toC_pow (z : Gaussian) (k : ℕ) : toC (pow z k) = toC z ^ k := by
  induction k with
  | zero => apply Complex.ext <;> simp [pow, toC]
  | succ k ih => simp [pow, ih, pow_succ]

 theorem norm_toC_le_abs1 (z : Gaussian) : ‖toC z‖ ≤ (abs1 z : ℝ) := by
  have he : toC z = (z.1 : ℂ) + (z.2 : ℂ) * Complex.I := by apply Complex.ext <;> simp [toC]
  rw [he]
  calc ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ≤ ‖(z.1 : ℂ)‖ + ‖(z.2 : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = (abs1 z : ℝ) := by simp [norm_mul, abs1]

 theorem absM_le_norm_toC (z : Gaussian) : (absM z : ℝ) ≤ ‖toC z‖ := by
  rw [absM, Rat.cast_max, Rat.cast_abs, Rat.cast_abs]
  exact max_le (by simpa [toC] using Complex.abs_re_le_norm (toC z))
    (by simpa [toC] using Complex.abs_im_le_norm (toC z))

 theorem sq_toC (z : Gaussian) : (sq z : ℝ) = ‖toC z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [sq, toC, Complex.normSq_apply, pow_two]

 theorem eval_toC {n : ℕ} (p : List (Term n)) (x : Fin n → ℚ) (t : ℚ) (z : Gaussian) :
    toC (eval p x t z) = polyVal p (fun k => (x k : ℝ)) t (toC z) := by
  induction p with
  | nil => apply Complex.ext <;> simp [eval, polyVal, toC]
  | cons m p ih =>
    simp only [eval, List.foldr_cons, toC_add, toC_scale, toC_mul, toC_pow, polyVal,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    congr 1
    simp [toC, Complex.ext_iff]
    constructor <;> ring

 theorem majorant_cast {n : ℕ} (p : List (Term n)) (X : Fin n → ℚ) (T W : ℚ) :
    (majorant p X T W : ℝ) = absVal p (fun k => (X k : ℝ)) T W := by
  induction p with
  | nil => simp [majorant, absVal]
  | cons m p ih => simp [majorant, absVal] at ih ⊢; exact ih

 theorem box_distance {n : ℕ} {lo hi : Fin n → ℚ} {x : Fin n → ℝ}
    (hx : InBox lo hi x) (k : Fin n) :
    |x k - (midpoint lo hi k : ℝ)| ≤ (halfwidth lo hi k : ℝ) := by
  obtain ⟨hl, hh⟩ := hx k
  simp only [midpoint, halfwidth, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat]
  rw [abs_le]
  constructor <;> linarith

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
