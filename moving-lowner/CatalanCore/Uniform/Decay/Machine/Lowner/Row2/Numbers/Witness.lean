module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers.Root
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers.Algebra
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers.Signs

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers

open Set Polynomial

noncomputable def numerator (v : ℝ) : ℝ[X] :=
  -X ^ 4 + C (k : ℝ) * X ^ 3 + C (b : ℝ) * X ^ 2 + C (d : ℝ) * X + C v

noncomputable def energy : ℝ[X] :=
  (X ^ 2 * (X + C (g : ℝ))) ^ 2 * ((X - 1) * (X - C (e : ℝ)))

theorem factorization_polynomial (s : ℝ) (hs : cubic s = 0) :
    numerator (vFn s) ^ 2 - energy =
      C (AFn s) * (X - C s) ^ 2 * ((X - C (xiFn s)) ^ 2 + C (hFn s)) := by
  apply Polynomial.funext
  intro z
  simpa [numerator, energy, n, E, p, q] using factorization_of_cubic s hs z

structure Values where
  s : ℝ
  v : ℝ
  A : ℝ
  xi : ℝ
  eta : ℝ

structure AlgebraicN1 (w : Values) : Prop where
  factor : numerator w.v ^ 2 - energy =
    C w.A * (X - C w.s) ^ 2 * ((X - C w.xi) ^ 2 + C (w.eta ^ 2))
  A_pos : 0 < w.A
  eta_pos : 0 < w.eta
  s_pos : 0 < w.s
  s_lt : w.s < 1

structure N1 (w : Values) (j : ℝ) : Prop extends AlgebraicN1 w where
  j_lt : j < -(g : ℝ)
  c_pos : 0 < (c : ℝ)
  g_pos : 0 < (g : ℝ)

def Box (w : Values) : Prop :=
  w.s ∈ Icc (sLo : ℝ) sHi ∧ w.v ∈ Icc (vLo : ℝ) vHi ∧
    w.A ∈ Icc (ALo : ℝ) AHi ∧ w.xi ∈ Icc (xiLo : ℝ) xiHi ∧
    w.eta ∈ Icc (etaLo : ℝ) etaHi

theorem negative_branch_of_cubic {s : ℝ} (hs : s ∈ Icc (sLo : ℝ) sHi) (hc : cubic s = 0) :
    n (vFn s) s = -p s * Real.sqrt (q s) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num [sLo]) hs.1
  have hs1 : s < 1 := lt_of_le_of_lt hs.2 (by norm_num [sHi])
  have hse : s < (e : ℝ) := hs1.trans (by norm_num [e, c])
  have hp : 0 < p s := by
    unfold p
    exact mul_pos (sq_pos_of_pos hs0) (add_pos hs0 (by norm_num [g]))
  have hq : 0 < q s := mul_pos_of_neg_of_neg (sub_neg.mpr hs1) (sub_neg.mpr hse)
  have hn := branch_negative hs
  have hf := factorization_of_cubic s hc s
  have he : n (vFn s) s ^ 2 = E s := by
    apply sub_eq_zero.mp
    simpa using hf
  have hsq : n (vFn s) s ^ 2 = (p s * Real.sqrt (q s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le]
    exact he
  have hmul : (n (vFn s) s + p s * Real.sqrt (q s)) *
      (n (vFn s) s - p s * Real.sqrt (q s)) = 0 := by nlinarith
  have hpos := mul_pos hp (Real.sqrt_pos.mpr hq)
  rcases mul_eq_zero.mp hmul with h | h <;> linarith

/-- Exact algebraic pilot data, in rational intervals of width 10^-24 for s
and 10^-15 for each other coordinate, on the prescribed negative branch. -/
theorem exists_algebraicNumbers :
    ∃ w : Values, AlgebraicN1 w ∧ Box w ∧ cubic w.s = 0 ∧
      n w.v w.s = -p w.s * Real.sqrt (q w.s) ∧ N2 w.v := by
  obtain ⟨s, hs, hc⟩ := cubic_root_exists
  have hv := v_interval hs
  have hA := A_interval hs
  have hxi := xi_interval hs
  have heta := eta_interval hs
  have hH : 0 < hFn s := lt_of_lt_of_le (by norm_num [etaLo]) (etaSq_interval hs).1
  let w : Values := ⟨s, vFn s, AFn s, xiFn s, Real.sqrt (hFn s)⟩
  refine ⟨w, ?_, ?_, hc, negative_branch_of_cubic hs hc, N2_of_box hs⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change numerator (vFn s) ^ 2 - energy =
        C (AFn s) * (X - C s) ^ 2 * ((X - C (xiFn s)) ^ 2 + C ((Real.sqrt (hFn s)) ^ 2))
      rw [Real.sq_sqrt hH.le]
      exact factorization_polynomial s hc
    · exact lt_of_lt_of_le (by norm_num [ALo]) hA.1
    · exact lt_of_lt_of_le (by norm_num [etaLo]) heta.1
    · exact lt_of_lt_of_le (by norm_num [sLo]) hs.1
    · exact lt_of_le_of_lt hs.2 (by norm_num [sHi])
  · exact ⟨hs, hv, hA, hxi, heta⟩

theorem junction_for_values (w : Values) (hw : AlgebraicN1 w) (U : ℝ → ℝ)
    (hU : ContinuousOn U (Icc (jLo : ℝ) jHi))
    (hl : U jLo < 0) (hu : 0 < U jHi) :
    ∃ j : ℝ, N1 w j ∧ j ∈ Ioo (jLo : ℝ) jHi ∧ U j = 0 := by
  obtain ⟨j, hj, hjg, hjU⟩ := junction_exists U hU hl hu
  exact ⟨j, ⟨hw, hjg, by norm_num [c], by norm_num [g]⟩, hj, hjU⟩

/-- The primitive is explicitly linked to the selected algebraic coordinates.
Uniform signs over the certified box can later be supplied by the evaluator. -/
theorem exists_numbers_of_primitive_signs (U : Values → ℝ → ℝ)
    (hU : ∀ w, AlgebraicN1 w → Box w → ContinuousOn (U w) (Icc (jLo : ℝ) jHi))
    (hl : ∀ w, AlgebraicN1 w → Box w → U w jLo < 0)
    (hu : ∀ w, AlgebraicN1 w → Box w → 0 < U w jHi) :
    ∃ (w : Values) (j : ℝ), N1 w j ∧ Box w ∧ j ∈ Ioo (jLo : ℝ) jHi ∧
      U w j = 0 ∧ cubic w.s = 0 ∧ n w.v w.s = -p w.s * Real.sqrt (q w.s) ∧ N2 w.v := by
  obtain ⟨w, hw, hb, hc, hbranch, hN2⟩ := exists_algebraicNumbers
  obtain ⟨j, hjN1, hj, hjU⟩ := junction_for_values w hw (U w) (hU w hw hb) (hl w hw hb) (hu w hw hb)
  exact ⟨w, j, hjN1, hb, hj, hjU, hc, hbranch, hN2⟩

#print axioms exists_algebraicNumbers
#print axioms junction_for_values
#print axioms exists_numbers_of_primitive_signs

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers
