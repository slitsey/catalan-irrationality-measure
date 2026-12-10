module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- Addition of a fixed tuple to a bounded offset. -/
def addTuple (p q : Beta.Tuple) : Beta.Tuple :=
  ⟨p.n + q.n, p.b + q.b, p.q + q.q, p.g + q.g, p.h + q.h, p.C + q.C⟩

theorem addTuple_step (p q : Beta.Tuple) (m : Beta.Move) :
    m.step (addTuple p q) = addTuple p (m.step q) := by
  cases m <;> simp [Beta.Move.step, addTuple] <;> omega

theorem fold_addTuple (l : List Beta.Move) (p q : Beta.Tuple) :
    l.foldl (fun p m => m.step p) (addTuple p q) =
      addTuple p (l.foldl (fun p m => m.step p) q) := by
  induction l generalizing q with
  | nil => rfl
  | cons m l ih => simp only [List.foldl_cons, addTuple_step, ih]

/-- Every fixed prefix is the nominal tuple plus its size-zero offset. -/
theorem tuple_add_offset (P : Parameters) (j i : ℕ) :
    Beta.tuple P j i = addTuple (Beta.nominal P j) (Beta.tuple P 0 i) := by
  have h := fold_addTuple ((Beta.word P).take i) (Beta.nominal P j) (Beta.nominal P 0)
  simpa [Beta.tuple, Beta.nominal, addTuple, Parameters.n, Parameters.b, Parameters.q,
    Parameters.g, Parameters.h, Parameters.C, Parameters.L] using h

/-- No move decreases g. -/
theorem fold_g_nonneg (l : List Beta.Move) (p : Beta.Tuple) (hp : 0 ≤ p.g) :
    0 ≤ (l.foldl (fun p m => m.step p) p).g := by
  induction l generalizing p with
  | nil => exact hp
  | cons m l ih =>
    apply ih
    cases m <;> simp [Beta.Move.step] <;> omega

theorem offset_g_nonneg (P : Parameters) (i : ℕ) : 0 ≤ (Beta.tuple P 0 i).g := by
  apply fold_g_nonneg
  simp [Beta.nominal, Parameters.g]

/-- Positive integer slope eventually dominates any fixed offset. -/
theorem eventually_affine_ge_one (a b : ℤ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, 1 ≤ a * (j : ℤ) + b := by
  have ht : Tendsto (fun j : ℕ => (j : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun j : ℕ => a * (j : ℤ)) atTop atTop :=
    tendsto_atTop_mono (fun j => by
      have ha1 : (1 : ℤ) ≤ a := by omega
      have hj : (0 : ℤ) ≤ j := Nat.cast_nonneg j
      nlinarith) ht
  exact (tendsto_atTop_add_const_right atTop b hmul).eventually_ge_atTop 1

/-- Every fixed prefix is admissible at every sufficiently large size. -/
theorem eventually_tuple_adm {P : Parameters} (hP : Admissible P) (i : ℕ) :
    ∀ᶠ j : ℕ in atTop, (Beta.tuple P j i).Adm := by
  let d := Beta.tuple P 0 i
  have hn0 : (0 : ℤ) < P.n0 := by exact_mod_cast hP.1
  have hb0 : (0 : ℤ) < P.b0 := by exact_mod_cast hP.2.1
  have hq0 : (0 : ℤ) < P.q0 := by exact_mod_cast hP.2.2.1
  have hh0 : (0 : ℤ) < P.h0 := by exact_mod_cast hP.2.2.2.1
  have hng : (0 : ℤ) < (P.n0 : ℤ) - 2 * P.g0 := by
    have hi : 2 * (P.g0 : ℤ) < P.n0 := by exact_mod_cast hP.2.2.2.2
    omega
  have hbc : (0 : ℤ) < (P.b0 : ℤ) + P.q0 := by omega
  have hgd : 0 ≤ d.g := offset_g_nonneg P i
  filter_upwards [eventually_affine_ge_one P.n0 d.n hn0,
    eventually_affine_ge_one ((P.n0 : ℤ) - 2 * P.g0) ((d.n : ℤ) - 2 * d.g) hng,
    eventually_affine_ge_one P.b0 d.b hb0, eventually_affine_ge_one P.q0 d.q hq0,
    eventually_affine_ge_one P.h0 d.h hh0,
    eventually_affine_ge_one ((P.b0 : ℤ) + P.q0) (d.C - d.n - d.g) hbc]
      with j hjn hjng hjb hjq hjh hjC
  rw [tuple_add_offset]
  dsimp [Beta.Tuple.Adm, addTuple, Beta.nominal, Parameters.n, Parameters.b, Parameters.q,
    Parameters.g, Parameters.h, Parameters.C, Parameters.L]
  push_cast
  refine ⟨?_, ?_, ?_, hjb, hjq, hjh, ?_⟩
  · exact_mod_cast hjn
  · positivity
  · nlinarith
  · nlinarith

/-- Admissibility is uniform over the finite set of word prefixes. -/
theorem eventually_offsets_adm {P : Parameters} (hP : Admissible P) :
    ∀ᶠ j : ℕ in atTop, ∀ o : Offset P, (Beta.tuple P j o).Adm := by
  rw [Filter.eventually_all]
  intro o
  exact eventually_tuple_adm hP o

/-- Appending the next letter gives the next prefix tuple. -/
theorem tuple_step (P : Parameters) (j i : ℕ) (hi : i < (Beta.word P).length) :
    (((Beta.word P)[i]?).getD Beta.Move.n).step (Beta.tuple P j i) = Beta.tuple P j (i + 1) := by
  unfold Beta.tuple
  rw [List.take_succ_eq_append_getElem hi]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getElem?_eq_getElem hi, Option.getD_some]

#print axioms eventually_offsets_adm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

