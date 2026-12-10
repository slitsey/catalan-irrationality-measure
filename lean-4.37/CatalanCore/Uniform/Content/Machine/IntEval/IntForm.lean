module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompile
public import CatalanCore.Uniform.Content.Generic.UR.Classes

/-! # Integer evaluator, IE2: forms at one common denominator

A form `u + v x` of the plain compiler is held as the integer pair `(U, V)` with `u = U / D`,
`v = V / D` for one positive `D`.  `cD` reads a coefficient at that scale (and fails with `none`
when `D` is not a multiple of the coefficient's denominator, so a wrong `D` is never unsound);
`scaleF` scales by a rational that must divide exactly.  `commonDen` only PICKS a `D`: no soundness
statement depends on how it was chosen.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

/-- An integer form at an implicit common denominator. -/
abbrev F := ℤ × ℤ

/-- The plain form `⟨U / D, V / D⟩`. -/
def toForm (D : ℕ) (f : F) : Form := ⟨Rat.divInt f.1 D, Rat.divInt f.2 D⟩

theorem toForm_eq (D : ℕ) (f : F) : toForm D f = ⟨(f.1 : ℚ) / D, (f.2 : ℚ) / D⟩ := by
  simp [toForm, Rat.divInt_eq_div]

/-- A coefficient at denominator `D`. -/
def cD (D : ℕ) (c : Coeff) (env : List ℤ) : Option ℤ :=
  if D % c.factor.den = 0 then
    some (c.factor.num * ((D / c.factor.den : ℕ) : ℤ) * c.index.eval env)
  else none

theorem cD_spec {D : ℕ} (hD : 0 < D) {c : Coeff} {env : List ℤ} {U : ℤ}
    (h : cD D c env = some U) : (U : ℚ) / D = c.eval env := by
  unfold cD at h
  split at h
  · rename_i hm
    have hU : c.factor.num * ((D / c.factor.den : ℕ) : ℤ) * c.index.eval env = U :=
      Option.some.inj h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
    have hdiv : D / c.factor.den = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k c.factor.den_pos
    rw [hdiv] at hU
    have hDq : (D : ℚ) = c.factor.den * k := by exact_mod_cast hk
    have hden : (0 : ℚ) < c.factor.den := by exact_mod_cast c.factor.den_pos
    have hk0 : (0 : ℚ) < k := by
      have : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at hk; omega
        · exact h0
      exact_mod_cast this
    rw [← hU]
    unfold Coeff.eval
    have hf : c.factor = (c.factor.num : ℚ) / c.factor.den := (Rat.num_div_den _).symm
    push_cast
    rw [hDq]
    conv_rhs => rw [hf]
    field_simp
  · simp at h

/-- Scale by a rational, only when the integer division is exact. -/
def scaleF (c : ℚ) (f : F) : Option F :=
  if (f.1 * c.num) % (c.den : ℤ) = 0 ∧ (f.2 * c.num) % (c.den : ℤ) = 0 then
    some ((f.1 * c.num) / (c.den : ℤ), (f.2 * c.num) / (c.den : ℤ)) else none

theorem scaleF_spec {D : ℕ} (hD : 0 < D) {c : ℚ} {f g : F} (h : scaleF c f = some g) :
    toForm D g = scaleForm c (toForm D f) := by
  unfold scaleF at h
  split at h
  · rename_i hm
    have hg : ((f.1 * c.num) / (c.den : ℤ), (f.2 * c.num) / (c.den : ℤ)) = g := Option.some.inj h
    have hden : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
    have hden' : (c.den : ℤ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
    have e1 : (((f.1 * c.num) / (c.den : ℤ) : ℤ) : ℚ) = (f.1 : ℚ) * c.num / c.den := by
      have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hm.1)
      have h2 : ((((f.1 * c.num) / (c.den : ℤ) : ℤ) * (c.den : ℤ) : ℤ) : ℚ) = ((f.1 * c.num : ℤ) : ℚ) := by
        rw [this]
      push_cast at h2
      field_simp
      linarith
    have e2 : (((f.2 * c.num) / (c.den : ℤ) : ℤ) : ℚ) = (f.2 : ℚ) * c.num / c.den := by
      have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hm.2)
      have h2 : ((((f.2 * c.num) / (c.den : ℤ) : ℤ) * (c.den : ℤ) : ℤ) : ℚ) = ((f.2 * c.num : ℤ) : ℚ) := by
        rw [this]
      push_cast at h2
      field_simp
      linarith
    rw [← hg, toForm_eq, toForm_eq]
    simp only [scaleForm, e1, e2]
    have hc : c = (c.num : ℚ) / c.den := (Rat.num_div_den _).symm
    have hD' : (0 : ℚ) < D := by exact_mod_cast hD
    congr 1
    · conv_rhs => rw [hc]
      field_simp
    · conv_rhs => rw [hc]
      field_simp
  · simp at h

def addF (a b : F) : F := (a.1 + b.1, a.2 + b.2)

theorem addF_spec (D : ℕ) (a b : F) : toForm D (addF a b) = addForms (toForm D a) (toForm D b) := by
  simp only [toForm_eq, addF, addForms]
  push_cast
  congr 1 <;> ring

/-- Scale by an integer. -/
def iscaleF (z : ℤ) (f : F) : F := (f.1 * z, f.2 * z)

theorem iscaleF_spec (D : ℕ) (z : ℤ) (f : F) :
    toForm D (iscaleF z f) = scaleForm (z : ℚ) (toForm D f) := by
  simp only [toForm_eq, iscaleF, scaleForm]
  push_cast
  congr 1 <;> ring

theorem zeroF_spec (D : ℕ) : toForm D ((0 : ℤ), (0 : ℤ)) = ⟨0, 0⟩ := by
  simp [toForm_eq]

/-- An integer value as a constant form. -/
def constF (D : ℕ) (z : ℤ) : F := (z * (D : ℤ), 0)

theorem constF_spec {D : ℕ} (hD : 0 < D) (z : ℤ) : toForm D (constF D z) = ⟨(z : ℚ), 0⟩ := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [toForm_eq, constF]
  push_cast
  congr 1
  · field_simp
  · simp

/-- A positive common denominator for `E`: the lcm of the denominators of every literal factor,
times the denominators of the scales on the way.  Only a PICK: soundness never reads it. -/
def commonDenList : List ℕ → ℕ
  | [] => 1
  | d :: ds => Nat.lcm d (commonDenList ds)

theorem commonDenList_pos (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) : 0 < commonDenList ds := by
  induction ds with
  | nil => simp [commonDenList]
  | cons d ds ih =>
    have := h d List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact Nat.lcm_pos (by assumption) (by assumption)

end CatalanCore.Uniform.Content.Generic.UR.IntEval
