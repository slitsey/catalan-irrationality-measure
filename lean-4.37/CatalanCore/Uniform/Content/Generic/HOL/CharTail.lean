module

public import CatalanCore.Uniform.Content.Generic.HOL.Dict2
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section

/-!
# The character tail design, dictionary item C1-χ (ledger entry C07; consumer row CT, C41)

HOL describes a character tail `Σ_{n > Nk} χ(n)/n^s` by the discriminant `D` of the real character
`χ = (D/·)` and the tail data `(s, N)`: the design `{character: {kronecker: D}, tail: {s, N}}`
(`readoff/universal/hol_points.py`, `describe_character_tail` and `character_tail_point_form`).

HOL's guard CT0 says:
- `D` is a discriminant: `D ≠ 0` and `D ≡ 0, 1 (mod 4)`;
- `s ≥ 1`, and `s ≥ 2` for the trivial character;
- `q = |D|` divides `N`.

The point form is one started pole family of order `s` on `(1/N)ℤ`, with the coefficient `χ(a)` on the
coset `a mod q`, at scale `m`, with the free constant `X` and the rule `character_tail`.

`kron D n` is HOL's Kronecker symbol (`_kron`). Each factor `2` of `n` contributes `0` for even `D` and
`±1` by `D mod 8`. The odd part is Mathlib's Jacobi symbol.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- The Kronecker symbol `(D/2)`: `0` for even `D`, `1` for `D ≡ ±1 (mod 8)`, `−1` otherwise. -/
def kron2 (D : ℤ) : ℤ := if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1

/-- HOL's Kronecker symbol `(D/n)`, for `n ≥ 1`. -/
noncomputable def kron (D : ℤ) (n : ℕ) : ℤ :=
  kron2 D ^ n.factorization 2 * jacobiSym D (n / 2 ^ n.factorization 2)

/-- A character tail design: HOL's `{character: {kronecker: D}, tail: {s, N}}`. -/
structure KroneckerTail where
  D : ℤ
  s : ℕ
  N : ℕ

namespace KroneckerTail

variable (S : KroneckerTail)

/-- The modulus `q = |D|`. -/
def q : ℕ := S.D.natAbs

/-- HOL's coset table, read on residues mod `q`: `χ(0) = 1` when `q = 1` and `0` otherwise, and
`χ(a) = (D/a)` for `0 < a < q`.  (The modulus is `max q 1`, which is `q` on the covered designs.) -/
noncomputable def char : CharData where
  modulus := max S.q 1
  value a := if a % max S.q 1 = 0 then (if S.q ≤ 1 then 1 else 0) else (kron S.D (a % max S.q 1) : ℚ)
  pos := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)

/-- HOL's guard CT0. -/
def Covers : Prop :=
  S.D ≠ 0 ∧ (S.D % 4 = 0 ∨ S.D % 4 = 1) ∧ 1 ≤ S.s ∧ (S.q = 1 → 2 ≤ S.s) ∧ 1 ≤ S.N ∧ S.q ∣ S.N

instance : Decidable S.Covers := by unfold Covers; infer_instance

/-- The design as a generic tail scheme (start `0`). -/
noncomputable def toTailScheme : TailScheme := { N := S.N, s := S.s, χ := S.char, start := 0 }

/-- C1-χ: HOL's point form (`character_tail_point_form`).  On a covered design HOL's
`hypothesis_failures` list is empty. -/
noncomputable def compile : PointForm :=
  { S.toTailScheme.compile with
    scale := "m"
    freeConstants := ["X"]
    rules := [{ rule := "character_tail", params := [("hypothesis_failures", .list [])] }] }

theorem compile_families : S.compile.families = S.toTailScheme.compile.families := rfl

theorem q_dvd_N (h : S.Covers) : S.q ∣ S.N := h.2.2.2.2.2

theorem modulus_char (h : S.Covers) : S.char.modulus = S.q := by
  have : 1 ≤ S.q := Nat.one_le_iff_ne_zero.mpr (by simpa [q] using h.1)
  simp [char, max_eq_left this]

end KroneckerTail

/-- A covered design, as a check of the guard: `D = −3`, `s = 2`, `N = 3`. -/
example : (KroneckerTail.mk (-3) 2 3).Covers := by decide

end CatalanCore.Uniform.Content.Generic.HOL
