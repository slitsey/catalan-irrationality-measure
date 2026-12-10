module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Coefficients
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Endpoints
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Existence
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- Uniform constants for all six moves, with the requested arbitrarily small loss. -/
theorem move_coefficient_bounds {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L : ℝ} {D : Lenses} (hD : D.Adapted C δ)
    (X : Charts P C δ D) (hX : ChartBounds X θ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, ∀ φ ∈ Icc θ (θ + L), ∀ k : ℂ,
      ‖k‖ ≤ Real.exp (-δ * j) → ∀ o : Offset P, ∀ Y : ℂ → Mat,
      Beta.IsSol (Beta.tuple P j o) (Complex.exp (φ * Complex.I)) k Y →
      ∀ m : Beta.Move, ∀ c : ℂ, Tendsto (Beta.Move.value (Beta.tuple P j o) Y m) m.place (𝓝 c) →
      Beta.Move.factor (Beta.tuple P j o) m * ‖c‖ ≤
        A * Real.exp (((P.n0 : ℝ) * C.exponent m + ε) * j) := by
  classical
  obtain ⟨Af, hAf⟩ := finite_endpoint_bounds C hD X hX
  obtain ⟨R, hR, Ai, hAi, hAiB⟩ := exterior_physical_bound hP C X hX ε hε
  let S : ℝ := ∑ o : Offset P, (2 : ℝ) ^ (offset P o).n
  have hS : ∀ o : Offset P, (2 : ℝ) ^ (offset P o).n ≤ S := fun o =>
    Finset.single_le_sum (fun q _ => (show (0 : ℝ) ≤ (2 : ℝ) ^ (offset P q).n from pow_nonneg (by norm_num) _)) (Finset.mem_univ o)
  let A := max 1 (max Af (max (4 * Real.pi * (Ai * R)) (2 * Real.pi * (Ai * R) * S)))
  have hApos : 0 ≤ A := le_trans (by norm_num) (le_max_left _ _)
  have hAfA : Af ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAng : 4 * Real.pi * (Ai * R) ≤ A :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hAn : 2 * Real.pi * (Ai * R) * S ≤ A :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨A, ?_⟩
  filter_upwards [hAf, hAiB] with j hjf hji
  intro φ hφ k hk o Y hY m c hc
  have hfinite (p : Fin 2) (a : Fin 4) (ha : a = 2 ∨ a = 3)
      (hc : Tendsto (fun z => if p = 0 then Y z a a else (Y z)⁻¹ a a)
        (𝓝 (p.val : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 c)) :
      ‖c‖ ≤ A * Real.exp (((P.n0 : ℝ) *
        (if p = 0 then (C.g a (p.val : ℂ)).re - C.l a else C.l a - (C.g a (p.val : ℂ)).re) + ε) * j) := by
    have hb := hjf φ hφ k hk o Y hY p a ha c hc
    apply hb.trans
    apply mul_le_mul hAfA _ (Real.exp_pos _).le hApos
    apply Real.exp_le_exp.mpr
    have hh := mul_nonneg hε.le (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    push_cast
    nlinarith
  have hinfty (a : Fin 4) (hc : Tendsto (fun z => z * (z ^ (Beta.tuple P j o).n * Y z a 3))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 c)) :
      ‖c‖ ≤ (Ai * R) * Real.exp (((P.n0 : ℝ) * (C.l 3 - C.l a) + ε) * j) := by
    have hb := exterior_coefficient_bound (hY a) hR
      (mul_nonneg hAi.le (Real.exp_pos _).le) (fun z hz hi => hji φ hφ k hk o Y hY z hz hi a) hc
    convert hb using 1 <;> ring
  cases m with
  | n =>
    have hb := hinfty 0 hc
    have hf : 0 ≤ Beta.Move.factor (Beta.tuple P j o) .n := by
      dsimp [Beta.Move.factor]; positivity
    have hpow : (2 : ℝ) ^ (P.n0 * j) = Real.exp (((P.n0 : ℝ) * j) * Real.log 2) := by
      simpa only [Nat.cast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
        (Real.exp_natCast_mul (P.n0 * j) (Real.log 2)).symm
    have ho : 2 * Real.pi * (Ai * R) * (2 : ℝ) ^ (offset P o).n ≤ A :=
      (mul_le_mul_of_nonneg_left (hS o) (by positivity)).trans hAn
    calc
      _ ≤ Beta.Move.factor (Beta.tuple P j o) .n *
          ((Ai * R) * Real.exp (((P.n0 : ℝ) * (C.l 3 - C.l 0) + ε) * j)) :=
        mul_le_mul_of_nonneg_left hb hf
      _ = (2 * Real.pi * (Ai * R) * (2 : ℝ) ^ (offset P o).n) *
          Real.exp (((P.n0 : ℝ) * C.exponent .n + ε) * j) := by
        rw [Beta.Move.factor, tuple_n_offset, pow_add, hpow]
        simp only [Curve.exponent]
        rw [show ((P.n0 : ℝ) * (C.l 3 - C.l 0 + Real.log 2) + ε) * j =
          ((P.n0 : ℝ) * j) * Real.log 2 + ((P.n0 : ℝ) * (C.l 3 - C.l 0) + ε) * j by ring,
          Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ho (Real.exp_pos _).le
  | ng =>
    have hb := mul_le_mul_of_nonneg_left (hinfty 1 hc) (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
    simp only [Beta.Move.factor, Curve.exponent]
    exact hb.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hAng (Real.exp_pos _).le)
  | b =>
    have hv : Beta.Move.value (Beta.tuple P j o) Y .b = fun z => Y z 3 3 := by funext z; rfl
    simpa [Beta.Move.factor, Curve.exponent] using hfinite 0 3 (Or.inr rfl) (by simpa [hv, Beta.Move.place] using hc)
  | q =>
    have hv : Beta.Move.value (Beta.tuple P j o) Y .q = fun z => (Y z)⁻¹ 3 3 := by funext z; rfl
    simpa [Beta.Move.factor, Curve.exponent] using hfinite 1 3 (Or.inr rfl) (by simpa [hv, Beta.Move.place] using hc)
  | T =>
    have hv : Beta.Move.value (Beta.tuple P j o) Y .T = fun z => Y z 2 2 := by funext z; rfl
    simpa [Beta.Move.factor, Curve.exponent] using hfinite 0 2 (Or.inl rfl) (by simpa [hv, Beta.Move.place] using hc)
  | T₁ =>
    have hv : Beta.Move.value (Beta.tuple P j o) Y .T₁ = fun z => (Y z)⁻¹ 2 2 := by funext z; rfl
    simpa [Beta.Move.factor, Curve.exponent] using hfinite 1 2 (Or.inl rfl) (by simpa [hv, Beta.Move.place] using hc)

/-- The fixed word can now be read off from the uniform move estimates. -/
theorem steps_proof {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L : ℝ} (D : Lenses) (hD : D.Adapted C δ)
    (X : Charts P C δ D) (hX : ChartBounds X θ L) : StepEstimates P C δ θ L := by
  intro ε hε
  obtain ⟨A, hA⟩ := move_coefficient_bounds hP C hD X hX ε hε
  refine ⟨A, ?_⟩
  filter_upwards [hA, solutions_from_bounds hP X hX, eventually_offsets_adm hP] with j hjA hjY hjadm
  intro φ hφ k hk i hi
  let o : Offset P := ⟨i, by omega⟩
  let onext : Offset P := ⟨i+1, by omega⟩
  obtain ⟨hp, hdet, Y, hY⟩ := hjY φ hφ k hk o
  have hnext := tuple_step P j i hi
  refine ⟨hp, ?_, hnext, hdet, Y, hY, ?_⟩
  · rw [hnext]; exact hjadm onext
  · intro c hc
    have hh := hjA φ hφ k hk o Y hY (((Beta.word P)[i]?).getD Beta.Move.n) c hc
    simpa only [List.getElem?_eq_getElem hi, Option.getD_some, Option.map_some] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
