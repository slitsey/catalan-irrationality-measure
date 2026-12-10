module

public import CatalanCore.Uniform.Decay.Machine.Cert
public import CatalanCore.GNV.GFamily
public import Mathlib

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Beta determinants -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

/-! ## 6. Beta determinants -/

namespace Beta

/-- The exponents of a determinant. -/
structure Tuple where
  n : ℕ
  b : ℤ
  q : ℤ
  g : ℤ
  h : ℤ
  C : ℤ

/-- The six single steps. -/
inductive Move
  | n | ng | b | q | T | T₁

/-- A single step. -/
def Move.step : Move → Tuple → Tuple
  | .n, p => { p with n := p.n + 1 }
  | .ng, p => { p with n := p.n + 1, g := p.g + 1 }
  | .b, p => { p with b := p.b - 1 }
  | .q, p => { p with q := p.q + 1 }
  | .T, p => { p with b := p.b + 1, C := p.C + 1 }
  | .T₁, p => { p with q := p.q - 1, C := p.C - 1, h := p.h + 1 }

/-- The exponents of the design at size `j`. -/
def nominal (P : Parameters) (j : ℕ) : Tuple := ⟨P.n j, P.b j, P.q j, P.g j, P.h j, P.C j⟩

/-- The steps from size `j` to size `j + 1`. -/
def word (P : Parameters) : List Move :=
  List.replicate (P.n0 - P.g0) .n ++ List.replicate P.g0 .ng ++ List.replicate (P.n0 + P.b0 + P.q0 + P.g0 + P.h0) .T ++
    List.replicate (P.n0 + P.q0 + P.g0 + P.h0) .b ++ List.replicate (P.q0 + P.h0) .q ++ List.replicate P.h0 .T₁

/-- The exponents at size `j` after `i` steps. -/
def tuple (P : Parameters) (j i : ℕ) : Tuple := ((word P).take i).foldl (fun p m => m.step p) (nominal P j)

/-- The exponents for which everything converges. -/
def Tuple.Adm (p : Tuple) : Prop := 1 ≤ p.n ∧ 0 ≤ p.g ∧ 2 * p.g < p.n ∧ 1 ≤ p.b ∧ 1 ≤ p.q ∧ 1 ≤ p.h ∧ p.n + p.g + 1 ≤ p.C

/-- The weights: `1/2` for `z < 0`, `-tk/4` for `0 < z < 1` and `-t/4` for `z > 1`. At `t = 1`, `k = -5` they are those of `G`. -/
noncomputable def weight (t k : ℂ) (z : ℝ) : ℂ := if z < 0 then 1 / 2 else if z < 1 then -(t * k) / 4 else -t / 4

noncomputable def tt (z : ℝ) : ℝ := 2 * z / (1 + z ^ 2)

/-- The real part of an entry's integrand. -/
noncomputable def integrand (p : Tuple) (r c : ℕ) (z : ℝ) : ℝ :=
  z ^ ((r : ℤ) - p.g) * ((1 - tt z) ^ p.h * tt z ^ (p.C - 1) * (4 * |z| / (1 + z ^ 2) ^ 2)) *
    ∫ s in (0 : ℝ)..1, s ^ (p.b + c) * (1 - s) ^ p.q / (1 - tt z * s)

/-- An entry of the matrix. -/
noncomputable def entry (p : Tuple) (t k : ℂ) (r c : ℕ) : ℂ := ∫ z : ℝ, weight t k z * (integrand p r c z : ℂ)

noncomputable def A (p : Tuple) (t k : ℂ) : Matrix (Fin p.n) (Fin p.n) ℂ := Matrix.of fun r c => entry p t k r c

/-- The determinant. -/
noncomputable def D (p : Tuple) (t k : ℂ) : ℂ := (A p t k).det

/-- The coefficients of `G` in the entries. -/
noncomputable def L (P : Parameters) (j : ℕ) : Matrix (Fin (nominal P j).n) (Fin (nominal P j).n) ℂ :=
  Matrix.of fun r c => (filteredCatalanCoeffRat P j r c : ℂ)

/-- The determinant of the design at size `j`, at distance `d` from the centre. -/
noncomputable def E (P : Parameters) (j : ℕ) (t k d : ℂ) : ℂ :=
  (A (nominal P j) t k + d • L P j).det

end Beta

end CatalanCore.Uniform.Decay.Machine.RH
