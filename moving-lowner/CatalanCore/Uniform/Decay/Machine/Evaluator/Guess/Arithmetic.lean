module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.ParameterProduct

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Guess

abbrev Gaussian := ℚ × ℚ

def gadd (a b : Gaussian) : Gaussian := (a.1 + b.1, a.2 + b.2)
def gneg (a : Gaussian) : Gaussian := (-a.1, -a.2)
def gsub (a b : Gaussian) : Gaussian := gadd a (gneg b)
def gmul (a b : Gaussian) : Gaussian :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gscale (r : ℚ) (a : Gaussian) : Gaussian := (r * a.1, r * a.2)
def ginv (a : Gaussian) : Gaussian :=
  (a.1 / (a.1 ^ 2 + a.2 ^ 2), -a.2 / (a.1 ^ 2 + a.2 ^ 2))
def gdiv (a b : Gaussian) : Gaussian := gmul a (ginv b)
def gpow (a : Gaussian) : ℕ → Gaussian
  | 0 => (1, 0)
  | k + 1 => gmul (gpow a k) a
def abs1 (a : Gaussian) : ℚ := |a.1| + |a.2|

@[simp] theorem toC_gadd (a b : Gaussian) : toC (gadd a b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC, gadd]
@[simp] theorem toC_gneg (a : Gaussian) : toC (gneg a) = -toC a := by
  apply Complex.ext <;> simp [toC, gneg]
@[simp] theorem toC_gsub (a b : Gaussian) : toC (gsub a b) = toC a - toC b := by
  simp [gsub, sub_eq_add_neg]
@[simp] theorem toC_gmul (a b : Gaussian) : toC (gmul a b) = toC a * toC b := by
  apply Complex.ext <;> simp [toC, gmul]
@[simp] theorem toC_gscale (r : ℚ) (a : Gaussian) : toC (gscale r a) = (r : ℂ) * toC a := by
  apply Complex.ext <;> simp [toC, gscale]
@[simp] theorem toC_gpow (a : Gaussian) (k : ℕ) : toC (gpow a k) = toC a ^ k := by
  induction k with
  | zero => apply Complex.ext <;> simp [gpow, toC]
  | succ k ih => simp [gpow, ih, pow_succ]

theorem norm_toC_le (a : Gaussian) : ‖toC a‖ ≤ (abs1 a : ℝ) := by
  simpa [toC, abs1] using Complex.norm_le_abs_re_add_abs_im (toC a)

def value {n : ℕ} (p : List (Term n)) (x : Fin n → ℚ) (t : ℚ) (w : Gaussian) : Gaussian :=
  (p.map fun m => gscale ((EvaluatorSparse.parameterProduct x m.e) * t ^ m.i)
    (gmul (m.a, m.b) (gpow w m.j))).foldr gadd (0, 0)

private theorem toC_fold (l : List Gaussian) :
    toC (l.foldr gadd (0, 0)) = (l.map toC).sum := by
  induction l with
  | nil => apply Complex.ext <;> simp [toC]
  | cons a l ih => simp [ih]

theorem value_cast {n : ℕ} (p : List (Term n)) (x : Fin n → ℚ) (t : ℚ) (w : Gaussian) :
    toC (value p x t w) = polyVal p (fun k => x k) t (toC w) := by
  rw [value, toC_fold]
  simp only [List.map_map, Function.comp_def, toC_gscale, toC_gmul, toC_gpow,EvaluatorSparse.parameterProduct_eq]
  unfold polyVal
  congr 1
  apply List.map_congr_left
  intro m hm
  have hc : toC (m.a, m.b) = (m.a : ℂ) + m.b * Complex.I := by
    apply Complex.ext <;> simp [toC]
  rw [hc]
  push_cast
  ring

def majorant {n : ℕ} (p : List (Term n)) (X : Fin n → ℚ) (T W : ℚ) : ℚ :=
  (p.map fun m => (|m.a| + |m.b|) * (EvaluatorSparse.parameterProduct X m.e) * T ^ m.i * W ^ m.j).sum

@[simp] theorem majorant_cast {n : ℕ} (p : List (Term n)) (X : Fin n → ℚ) (T W : ℚ) :
    (majorant p X T W : ℝ) = absVal p (fun k => X k) T W := by
  simp [majorant, absVal, Function.comp_def,EvaluatorSparse.parameterProduct_eq]

end CatalanCore.Uniform.Decay.Machine.Guess
