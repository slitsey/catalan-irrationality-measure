module

public import CatalanCore.Uniform.Content.Generic.UR.ShellsIRDesign
public import CatalanCore.Uniform.Content.Generic.UR.RowIRTermMatrix

@[expose] public section

/-! The normalized Barnes pair, using the written residue and Newton
formula (N9 (2.1), including the proper-rational case). -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL GaussField

def irShellHighestSeam (P : IRShellPoint ℤ) : ℤ :=
  ((List.ofFn P.num).mergeSort (fun a b => decide (a ≤ b)))[1]?.getD 0

def irShellMaxNum (P : IRShellPoint ℤ) : ℤ :=
  (List.ofFn P.num).foldl max (P.num 0)

def irShellPoleSites (P : IRShellPoint ℤ) : Finset ℤ :=
  Ico (irShellMaxNum P) (P.den 3)

def irShellRising (x : ℚ) (length : ℕ) : ℚ :=
  ∏ j ∈ range length, (x + (j : ℚ))

def irShellNormalizer (P : IRShellPoint ℤ) : ℚ :=
  ((P.den 3 - P.num 3 - 1).toNat.factorial : ℚ) /
    ∏ j : Fin 3, ((P.num j.castSucc - P.den j.castSucc).toNat.factorial : ℚ)

def irShellRationalAt (P : IRShellPoint ℤ) (t : ℤ) : ℚ :=
  irShellNormalizer P *
    (∏ j : Fin 3, irShellRising ((t + P.den j.castSucc : ℤ) : ℚ)
      (P.num j.castSucc - P.den j.castSucc).toNat) /
    irShellRising ((t + P.num 3 : ℤ) : ℚ) (P.den 3 - P.num 3).toNat

/-- The normalized simple residue at the site -k, in the binomial
form of Zudilin's first tale. -/
def irShellResidue (P : IRShellPoint ℤ) (k : ℤ) : ℤ :=
  (-1 : ℤ) ^ (k - P.num 3 + ∑ j : Fin 3, (P.num j.castSucc - P.den j.castSucc)).toNat *
    ((P.den 3 - P.num 3 - 1).toNat.choose (k - P.num 3).toNat : ℤ) *
    ∏ j : Fin 3, ((k - P.den j.castSucc).toNat.choose (P.num j.castSucc - P.den j.castSucc).toNat : ℤ)

def irShellPolynomialAt (P : IRShellPoint ℤ) (t : ℤ) : ℚ :=
  irShellRationalAt P t - ∑ k ∈ irShellPoleSites P, (irShellResidue P k : ℚ) / ((t + k : ℤ) : ℚ)

def irShellNewtonSum (f : ℕ → ℚ) (l : ℕ) : ℚ :=
  ∑ j ∈ range (l + 1),
    (((-1 : ℤ) ^ (l - j) * (l.choose j : ℤ) : ℤ) : ℚ) * f j

def irShellNewtonAt (P : IRShellPoint ℤ) (t : ℤ) (l : ℕ) : ℚ :=
  irShellNewtonSum (fun j => irShellPolynomialAt P (t + (j : ℤ))) l

/-- The coefficients of q ζ(2) - b. The highest seam is admissible and
gives the maximal exact shell read in the audited circle proof. -/
noncomputable def irShellCoefficients (P : IRShellPoint ℤ) : ℚ × ℚ :=
  let h := irShellHighestSeam P
  let d := irShellDegree P
  let ε := (-1 : ℚ) ^ d
  (ε * ∑ k ∈ irShellPoleSites P, (irShellResidue P k : ℚ),
   ε * ((∑ k ∈ irShellPoleSites P, (irShellResidue P k : ℚ) *
      hrat (fun _ => (1 : ℚ)) (-k) (k - h).toNat 2) -
      ∑ l ∈ range (d + 1).toNat, ((-1 : ℚ) ^ l / (l + 1 : ℕ)) *
        irShellNewtonAt P (1 - h) l))

noncomputable def irNormalizedForm (D : GammaDesign) (n : ℕ) {p : ℕ} [Fact p.Prime] : GaussK p ℕ :=
  match irShellAffinePoint? D with
  | none => 0
  | some A =>
    let qs := irShellCoefficients (A.map fun x => x.1 * (n : ℤ) + x.2)
    (qs.1 : GaussK p ℕ) * irZetaAtom p 2 - (qs.2 : GaussK p ℕ)

theorem ir_shell_pair_bound {p : ℕ} [Fact p.Prime] {q b : ℚ} {r : WithTop ℤ}
    (hq : r ≤ gaussVal p ℕ (q : GaussK p ℕ)) (hb : r ≤ gaussVal p ℕ (b : GaussK p ℕ)) :
    r ≤ gaussVal p ℕ ((q : GaussK p ℕ) * irZetaAtom p 2 - (b : GaussK p ℕ)) := by
  let v := gaussVal p ℕ
  rw [sub_eq_add_neg]
  refine (le_min ?_ ?_).trans (v.map_add _ _)
  · rw [v.map_mul]
    exact hq.trans (le_add_of_nonneg_right (ir_zeta_atom_nonneg p 2))
  · rwa [v.map_neg]

end CatalanCore.Uniform.Content.Generic.UR
