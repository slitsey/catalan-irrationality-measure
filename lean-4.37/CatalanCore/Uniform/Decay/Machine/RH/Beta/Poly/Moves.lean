module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Det

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

private theorem tuple_eq_of_fields {p q : Tuple}
    (hn : p.n = q.n) (hb : p.b = q.b) (hq : p.q = q.q)
    (hg : p.g = q.g) (hh : p.h = q.h) (hC : p.C = q.C) : p = q := by
  cases p
  cases q
  simp_all

private def move_count (m : Move) (c : ℕ) (p : Tuple) : Tuple :=
  match m with
  | .n => { p with n := p.n + c }
  | .ng => { p with n := p.n + c, g := p.g + c }
  | .b => { p with b := p.b - c }
  | .q => { p with q := p.q + c }
  | .T => { p with b := p.b + c, C := p.C + c }
  | .T₁ => { p with q := p.q - c, C := p.C - c, h := p.h + c }

private theorem replicate_moves (m : Move) (c : ℕ) (p : Tuple) :
    (List.replicate c m).foldl (fun p m => m.step p) p = move_count m c p := by
  induction c generalizing p with
  | zero => cases m <;> simp [move_count]
  | succ c ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    cases m <;> apply tuple_eq_of_fields <;>
      simp [move_count, Move.step, Nat.cast_add] <;> omega

/-- Counting the letters of the fixed move word advances every exponent once. -/
theorem tuple_next_proof {P : CatalanMeasure.Parametric.Parameters}
    (hP : CatalanMeasure.Parametric.Admissible P) (j : ℕ) :
    tuple P j (word P).length = tuple P (j + 1) 0 := by
  have hg : P.g0 ≤ P.n0 := by have := hP.2.2.2.2; omega
  simp only [tuple, List.take_length, List.take_zero, List.foldl_nil]
  simp only [word, List.foldl_append, replicate_moves, move_count]
  apply tuple_eq_of_fields <;>
    simp only [nominal, CatalanMeasure.Parametric.Parameters.C, CatalanMeasure.Parametric.Parameters.L,
      CatalanMeasure.Parametric.Parameters.n, CatalanMeasure.Parametric.Parameters.b,
      CatalanMeasure.Parametric.Parameters.q, CatalanMeasure.Parametric.Parameters.g,
      CatalanMeasure.Parametric.Parameters.h] <;>
    push_cast <;> try ring
  rw [Nat.add_assoc, Nat.sub_add_cancel hg]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta
