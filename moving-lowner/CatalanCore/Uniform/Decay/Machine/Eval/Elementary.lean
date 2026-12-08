module

public import CatalanCore.Uniform.Decay.Machine.Eval.FixedLog
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedInv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# DF05 evaluator, ev-elem: elementary terms on fixed-point balls

Leaf library over ev-core's `FBall` (no `Machine/Period`, no `Machine/Curve`). Everything is integer
fixed point and structural recursion; the branch of every logarithm is certified by `offCut`
(inside `FBall.log?`).

* `mulI`, `mulNegI`: multiplication by `±i` is exact (`⟨-im, re, rad⟩`).
* `hornerC` / `polyBall` / `ratBall`: polynomials (Horner) and rational functions, the denominator
  certified nonzero by `FBall.inv?`.
* `logTerm`: `c * log z`, the principal log, `z ∈ slitPlane` certified.
* `catan z := (log (1 + i z) - log (1 - i z)) / (2 i)` and `atan?` on balls. `hasDerivAt_catan`:
  derivative `1 / (1 + z²)` when both logs are on their principal branch; `catan_eq_arctan`: equals
  Mathlib's `Complex.arctan` when `|Im z| < 1`.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open Complex

namespace FBall

/-! ### Multiplication by `i` -/

/-- `i * b`, exact. -/
def mulI (b : FBall) : FBall := ⟨-b.im, b.re, b.rad⟩

theorem mulI_sound {S : ℕ} {b : FBall} {z : ℂ} (h : b.Contains S z) :
    (mulI b).Contains S (I * z) := by
  unfold Contains at *
  have e : I * z - (mulI b).cen S = I * (z - b.cen S) := by
    apply Complex.ext <;> simp [mulI, cen] <;> ring
  rw [e, norm_mul, Complex.norm_I, one_mul]
  simpa [mulI] using h

/-! ### Polynomials and rational functions -/

/-- Horner evaluation of a coefficient list (constant term first). -/
noncomputable def hornerC : List ℂ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, z => c + z * hornerC cs z

/-- Horner evaluation on balls. -/

def polyBall (S : Nat) (z : FBall) : List FBall → FBall
  | [] => zero
  | c :: cs => add c (mul S z (polyBall S z cs))

theorem polyBall_sound {S : ℕ} (hS : 0 < S) {zb : FBall} {z : ℂ} (hz : zb.Contains S z) :
    ∀ {bs : List FBall} {p : List ℂ}, List.Forall₂ (fun b c => b.Contains S c) bs p →
      (polyBall S zb bs).Contains S (hornerC p z)
  | _, _, List.Forall₂.nil => by simpa [polyBall, hornerC] using zero_sound S
  | _, _, List.Forall₂.cons hc hrest => by
      have := add_sound hc (mul_sound hS hz (polyBall_sound hS hz hrest))
      simpa [polyBall, hornerC] using this

/-- A rational function `num(z) / den(z)`; `none` unless the denominator ball is certified nonzero. -/

def ratBall (S : Nat) (num den : List FBall) (z : FBall) : Option FBall :=
  div? S (polyBall S z num) (polyBall S z den)

theorem ratBall_sound {S : ℕ} (hS : 0 < S) {zb : FBall} {z : ℂ} (hz : zb.Contains S z)
    {nb db : List FBall} {np dp : List ℂ}
    (hn : List.Forall₂ (fun b c => b.Contains S c) nb np)
    (hd : List.Forall₂ (fun b c => b.Contains S c) db dp) {r : FBall}
    (h : ratBall S nb db zb = some r) :
    hornerC dp z ≠ 0 ∧ r.Contains S (hornerC np z / hornerC dp z) :=
  div?_sound hS (polyBall_sound hS hz hn) (polyBall_sound hS hz hd) h

/-! ### Logarithm -/

/-- `c * log z`. `none` unless `z` is certified off the cut and the series reduction fits. -/

def logTerm (S k N : Nat) (c b : FBall) : Option FBall :=
  (log? S k N b).map (mul S c)

theorem logTerm_sound {S : ℕ} (hS : 0 < S) {k N : Nat} {c b r : FBall} {w z : ℂ}
    (hc : c.Contains S w) (hb : b.Contains S z) (h : logTerm S k N c b = some r) :
    z ∈ Complex.slitPlane ∧ r.Contains S (w * Complex.log z) := by
  unfold logTerm at h
  cases hl : log? S k N b with
  | none => rw [hl] at h; simp at h
  | some l =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨hs, hlc⟩ := log?_sound hS hb hl
    exact ⟨hs, h ▸ mul_sound hS hc hlc⟩

/-! ### Arctangent -/

/-- `atan z = (log (1 + i z) - log (1 - i z)) / (2 i)`, with principal logarithms. -/
noncomputable def _root_.CatalanCore.Uniform.Decay.Machine.Eval.catan (z : ℂ) : ℂ :=
  (Complex.log (1 + I * z) - Complex.log (1 - I * z)) / (2 * I)

/-- The arctangent ball: two logarithms, an exact multiplication by `-i` and a halving. -/

def atan? (S k N : Nat) (b : FBall) : Option FBall :=
  match log? S k N (add (one S) (mulI b)), log? S k N (sub (one S) (mulI b)) with
  | some u, some v => some (scaleDiv 2 (neg (mulI (sub u v))))
  | _, _ => none

theorem atan?_sound {S : ℕ} (hS : 0 < S) {k N : Nat} {b r : FBall} {z : ℂ}
    (hz : b.Contains S z) (h : atan? S k N b = some r) :
    1 + I * z ∈ Complex.slitPlane ∧ 1 - I * z ∈ Complex.slitPlane ∧
      r.Contains S (catan z) := by
  unfold atan? at h
  have hi := mulI_sound hz
  have ha := add_sound (one_sound hS) hi
  have hb := sub_sound (one_sound hS) hi
  cases h1 : log? S k N (add (one S) (mulI b)) with
  | none => rw [h1] at h; simp at h
  | some u =>
    cases h2 : log? S k N (sub (one S) (mulI b)) with
    | none => rw [h1, h2] at h; simp at h
    | some v =>
      rw [h1, h2] at h
      simp only [Option.some.injEq] at h
      obtain ⟨s1, c1⟩ := log?_sound hS ha h1
      obtain ⟨s2, c2⟩ := log?_sound hS hb h2
      refine ⟨s1, s2, ?_⟩
      have hd := scaleDiv_sound hS (d := 2) (by norm_num)
        (neg_sound (mulI_sound (sub_sound c1 c2)))
      rw [← h]
      have e : -(I * (Complex.log (1 + I * z) - Complex.log (1 - I * z))) / ((2 : ℕ) : ℂ) =
          catan z := by
        unfold catan
        have hI : I ≠ 0 := Complex.I_ne_zero
        have hh : I * I = -1 := Complex.I_mul_I
        push_cast
        first
          | (rw [div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) hI)]
             linear_combination (-2 * (Complex.log (1 + I * z) - Complex.log (1 - I * z))) * hh)
          | (field_simp
             linear_combination (-2 * (Complex.log (1 + I * z) - Complex.log (1 - I * z))) * hh)
          | (field_simp
             linear_combination ((Complex.log (1 + I * z) - Complex.log (1 - I * z))) * hh)
          | (field_simp
             linear_combination (-(Complex.log (1 + I * z) - Complex.log (1 - I * z))) * hh)
      rw [e] at hd
      exact hd

end FBall

open Complex in
theorem hasDerivAt_catan {z : ℂ} (h1 : 1 + I * z ∈ Complex.slitPlane)
    (h2 : 1 - I * z ∈ Complex.slitPlane) : HasDerivAt catan (1 / (1 + z ^ 2)) z := by
  have hI : I ≠ 0 := Complex.I_ne_zero
  have n1 : 1 + I * z ≠ 0 := Complex.slitPlane_ne_zero h1
  have n2 : 1 - I * z ≠ 0 := Complex.slitPlane_ne_zero h2
  have d1 : HasDerivAt (fun w : ℂ => 1 + I * w) I z := by
    simpa using ((hasDerivAt_id z).const_mul I).const_add 1
  have d2 : HasDerivAt (fun w : ℂ => 1 - I * w) (-I) z := by
    simpa using ((hasDerivAt_id z).const_mul I).const_sub 1
  have l1 := d1.clog h1
  have l2 := d2.clog h2
  have h := ((l1.sub l2).div_const (2 * I))
  unfold catan
  refine h.congr_deriv ?_
  have e : (1 + z ^ 2) = (1 + I * z) * (1 - I * z) := by
    have : I * I = -1 := Complex.I_mul_I
    linear_combination (z ^ 2) * this
  rw [e]
  first
    | (field_simp; ring)
    | field_simp
    | (rw [div_eq_div_iff (mul_ne_zero (by norm_num) hI) (mul_ne_zero n1 n2)]
       field_simp
       ring)

/-- For `|Im z| < 1` both arguments have positive real part, and `catan` is Mathlib's `arctan`. -/
theorem catan_eq_arctan {z : ℂ} (h1 : 0 < (1 + I * z).re) (h2 : 0 < (1 - I * z).re) :
    catan z = Complex.arctan z := by
  have hI : I ≠ 0 := Complex.I_ne_zero
  have s1 : 1 + I * z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl h1)
  have s2 : 1 - I * z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl h2)
  have n1 : 1 + I * z ≠ 0 := Complex.slitPlane_ne_zero s1
  have n2 : 1 - I * z ≠ 0 := Complex.slitPlane_ne_zero s2
  have a1 : (1 + I * z).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo, ← abs_lt, Complex.abs_arg_lt_pi_div_two_iff]; exact Or.inl h1
  have a2 : (1 - I * z).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Ioo, ← abs_lt, Complex.abs_arg_lt_pi_div_two_iff]; exact Or.inl h2
  have hne : (1 - I * z).arg ≠ Real.pi := by
    have := a2.2; linarith [Real.pi_pos]
  have hinv : (1 - I * z)⁻¹.arg = -(1 - I * z).arg := by rw [Complex.arg_inv, if_neg hne]
  have hcond : (1 + I * z).arg + (1 - I * z)⁻¹.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [hinv]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hc : Complex.log ((1 + I * z) / (1 - I * z)) =
      Complex.log (1 + I * z) - Complex.log (1 - I * z) := by
    rw [div_eq_mul_inv, (Complex.log_mul_eq_add_log_iff n1 (inv_ne_zero n2)).mpr hcond,
      Complex.log_inv _ hne]
    all_goals ring
  have e1 : 1 + z * I = 1 + I * z := by ring
  have e2 : 1 - z * I = 1 - I * z := by ring
  unfold catan Complex.arctan
  rw [e1, e2, hc]
  have hh : I * I = -1 := Complex.I_mul_I
  first
    | (rw [div_eq_iff (mul_ne_zero (by norm_num) hI)]
       linear_combination (Complex.log (1 + I * z) - Complex.log (1 - I * z)) * hh)
    | (field_simp
       linear_combination (Complex.log (1 + I * z) - Complex.log (1 - I * z)) * hh)
    | (field_simp
       linear_combination (-(Complex.log (1 + I * z) - Complex.log (1 - I * z))) * hh)

#print axioms FBall.polyBall_sound
#print axioms FBall.ratBall_sound
#print axioms FBall.logTerm_sound
#print axioms FBall.atan?_sound
#print axioms hasDerivAt_catan
#print axioms catan_eq_arctan

end CatalanCore.Uniform.Decay.Machine.Eval
