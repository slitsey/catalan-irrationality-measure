module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Range
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

open Polynomial

private def realHom : GaussianInt →+ ℤ where
  toFun := Zsqrtd.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def imagHom : GaussianInt →+ ℤ where
  toFun := Zsqrtd.im
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem packInt_range (b : ℤ) (f : ℕ → ℤ) (s : ℕ) :
    packInt b ((List.range s).map f) = ∑ i ∈ Finset.range s, f i * b^i := by
  induction s with
  | zero => simp [packInt]
  | succ s ih =>
    have happ (a c : List ℤ) : packInt b (a++c) = packInt b a + b^a.length*packInt b c := by
      induction a with
      | nil => simp [packInt]
      | cons x a ih => simp only [List.cons_append, List.length_cons, packInt, ih, pow_succ]; ring
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, happ,
      List.length_map, List.length_range, packInt, ih, Finset.sum_range_succ]
    ring

/-- K1: the packed real part is the exact integer polynomial evaluation. -/
theorem packed_real (p : Polynomial GaussianInt) (b s : ℕ) (hs : p.natDegree < s) :
    (p.eval (b : GaussianInt)).re =
      packInt b ((List.range s).map fun i => (p.coeff i).re) := by
  rw [Polynomial.eval_eq_sum_range' hs, packInt_range]
  change realHom (∑ i ∈ Finset.range s, p.coeff i * (b : GaussianInt)^i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (p.coeff i * (b : GaussianInt)^i).re = _
  have hp : (b : GaussianInt)^i = ((b^i : ℕ) : GaussianInt) := by simp
  rw [hp, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
  simp only [mul_zero, zero_mul, add_zero, Nat.cast_pow]

/-- K1 for the imaginary part. -/
theorem packed_imag (p : Polynomial GaussianInt) (b s : ℕ) (hs : p.natDegree < s) :
    (p.eval (b : GaussianInt)).im =
      packInt b ((List.range s).map fun i => (p.coeff i).im) := by
  rw [Polynomial.eval_eq_sum_range' hs, packInt_range]
  change imagHom (∑ i ∈ Finset.range s, p.coeff i * (b : GaussianInt)^i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (p.coeff i * (b : GaussianInt)^i).im = _
  have hp : (b : GaussianInt)^i = ((b^i : ℕ) : GaussianInt) := by simp
  rw [hp, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
  simp only [mul_zero, zero_mul, zero_add, Nat.cast_pow]

/-- The Gaussian test uses four whole-integer ANDs, regardless of the degree. -/
def checkGaussian (w s : ℕ) (z : GaussianInt) (M : ℕ) : Bool :=
  checkRange w s z.re M && checkRange w s z.im M

 theorem checkGaussian_coeff (w s : ℕ) (p : Polynomial GaussianInt) (M : ℕ)
    (hs : p.natDegree < s)
    (hc : ∀ i, |(p.coeff i).re| < (2^w : ℕ) ∧ |(p.coeff i).im| < (2^w : ℕ))
    (hM : M < 2^w)
    (h : checkGaussian w s (p.eval (2^(w+2) : GaussianInt)) M = true) :
    ∀ i < s, |(p.coeff i).re| ≤ (M : ℤ) ∧ |(p.coeff i).im| ≤ (M : ℤ) := by
  simp only [checkGaussian, Bool.and_eq_true_eq_eq_true_and_eq_true] at h
  obtain ⟨hr, hi⟩ := h
  have hcast : ((2^(w+2) : ℕ) : GaussianInt) = 2^(w+2) := by simp
  rw [← hcast] at hr hi
  rw [packed_real p (2^(w+2)) s hs] at hr
  rw [packed_imag p (2^(w+2)) s hs] at hi
  have hlr : ∀ c ∈ ((List.range s).map fun i => (p.coeff i).re), |c| < (2^w : ℕ) := by
    intro c h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (hc i).1
  have hli : ∀ c ∈ ((List.range s).map fun i => (p.coeff i).im), |c| < (2^w : ℕ) := by
    intro c h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (hc i).2
  have hr' := checkRange_sound w _ M hlr hM (by simpa only [List.length_map, List.length_range, Nat.cast_pow, Nat.cast_ofNat] using hr)
  have hi' := checkRange_sound w _ M hli hM (by simpa only [List.length_map, List.length_range, Nat.cast_pow, Nat.cast_ofNat] using hi)
  intro i hi
  exact ⟨hr' _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩),
    hi' _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)⟩

/-- The coefficient test gives a uniform norm bound throughout the unit disc. -/
theorem gaussian_eval_bound (s M : ℕ) (p : Polynomial GaussianInt)
    (hs : p.natDegree < s)
    (hc : ∀ i < s, |(p.coeff i).re| ≤ (M : ℤ) ∧ |(p.coeff i).im| ≤ (M : ℤ))
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.eval₂ GaussianInt.toComplex z‖ ≤ (2*s*M : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' GaussianInt.toComplex hs]
  calc
    ‖∑ i ∈ Finset.range s, GaussianInt.toComplex (p.coeff i) * z^i‖ ≤
        ∑ i ∈ Finset.range s, ‖GaussianInt.toComplex (p.coeff i) * z^i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range s, (2*M : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hc i (Finset.mem_range.mp hi)
      have hr : |((p.coeff i).re : ℝ)| ≤ M := by exact_mod_cast h.1
      have him : |((p.coeff i).im : ℝ)| ≤ M := by exact_mod_cast h.2
      have hn : ‖GaussianInt.toComplex (p.coeff i)‖ ≤ (2*M : ℝ) := by
        have hnorm := Complex.norm_le_abs_re_add_abs_im (GaussianInt.toComplex (p.coeff i))
        change ‖(p.coeff i : ℂ)‖ ≤ |(p.coeff i : ℂ).re| + |(p.coeff i : ℂ).im| at hnorm
        rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at hnorm
        exact hnorm.trans (by linarith)
      rw [norm_mul, norm_pow]
      exact (mul_le_mul hn (pow_le_one₀ (norm_nonneg _) hz) (by positivity) (by positivity)).trans_eq (mul_one _)
    _ = (2*s*M : ℕ) := by simp; ring

end CatalanCore.Uniform.Decay.Machine.Fast.Packing



