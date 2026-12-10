module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPoles

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix CatalanCore.Uniform.Content.Generic.HOL

/-- Active polar depth, distinct from the first-pole fraction. -/
def lownerLambdaDepth (S : CauchyScheme) : ℕ :=
  (lownerActiveTerms S).sup Prod.snd

/-- The position in the initial period of a pole of a given shift. -/
def lownerLambdaPhase (s : ℚ) (u : ℕ) : ℚ :=
  (lownerLambdaPoleIndex s u : ℚ) / s.den

theorem lownerLambdaPhase_bounds (s : ℚ) (u : ℕ) :
    0 < lownerLambdaPhase s u ∧ lownerLambdaPhase s u ≤ 1 := by
  obtain ⟨hn, hnd⟩ := lownerLambdaPoleIndex_bounds s u
  have hd : (0 : ℚ) < s.den := by exact_mod_cast s.den_pos
  refine ⟨div_pos (by exact_mod_cast hn) hd, (div_le_iff₀ hd).mpr ?_⟩
  simpa using (show (lownerLambdaPoleIndex s u : ℚ) ≤ s.den by exact_mod_cast hnd)

/-- The first pole phase of a nonempty design in reduced class u. -/
def lownerLambdaFirstPhase (S : CauchyScheme) (u : ℕ) (hS : (lownerActiveTerms S).Nonempty) : ℚ :=
  ((lownerActiveTerms S).image fun a => lownerLambdaPhase a.1 u).min'
    (hS.image _)

theorem lownerLambdaFirstPhase_bounds (S : CauchyScheme) (u : ℕ)
    (hS : (lownerActiveTerms S).Nonempty) :
    0 < lownerLambdaFirstPhase S u hS ∧ lownerLambdaFirstPhase S u hS ≤ 1 := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((lownerActiveTerms S).image fun a => lownerLambdaPhase a.1 u) (hS.image _))
  change lownerLambdaPhase a.1 u = lownerLambdaFirstPhase S u hS at ha
  rw [← ha]
  exact lownerLambdaPhase_bounds a.1 u

theorem lownerLambdaFirstPhase_le (S : CauchyScheme) (u : ℕ) {a : ℚ × ℕ}
    (ha : a ∈ lownerActiveTerms S) :
    lownerLambdaFirstPhase S u ⟨a, ha⟩ ≤ lownerLambdaPhase a.1 u :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)

/-- The arms whose first pole is below the end of the scaled frame. -/
noncomputable def lownerLambdaReached (S : CauchyScheme) (u : ℕ) (a x : ℝ) : Finset (ℚ × ℕ) := by
  classical
  exact (lownerActiveTerms S).filter fun t => (lownerLambdaPhase t.1 u : ℝ) * x < 1 + a

/-- Local depth in the bulk reader. The tail and the zero geometry use
the global active depth instead. -/
noncomputable def lownerLambdaLocalDepth (S : CauchyScheme) (u : ℕ) (a x : ℝ) : ℕ :=
  (lownerLambdaReached S u a x).sup Prod.snd

/-- The rational first digits (B23) at period j in a class of phase w.
All poles at a common phase are added at the same cut. -/
noncomputable def lownerLambdaNodeDigits (S : CauchyScheme) (u d : ℕ) (w : ℝ) (j : ℕ) : ℚ × ℚ := by
  classical
  exact ∑ a ∈ (lownerActiveTerms S).filter (fun a => a.2 = d), ∑ k ∈ Finset.range (j + 1),
    let θ := lownerLambdaPhase a.1 u + k
    if (θ : ℝ) < w + j then
      (S.netCoeff a.1 d * θ⁻¹ ^ d, -(d : ℚ) * S.netCoeff a.1 d * θ⁻¹ ^ (d + 1))
    else 0

/-- The node windows in one parity of a (B25) class. Period parity is
absolute. Summing the two choices gives the two alternating extra patterns. -/
noncomputable def lownerLambdaPeriods
    (a x w : ℝ) (N : ℕ) (parity : Bool) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun j =>
    (w + j) * x < 1 + a ∧
      ((w + j) * x < 1 - a ∨ (j % 2 = 0 ↔ parity = true))

/-- The actual rational first-layer matrix in a (B25) cell. -/
noncomputable def lownerLambdaPatternBlock
    (S : CauchyScheme) (u : ℕ) (a x w : ℝ) (N : ℕ) (parity : Bool) :
    Matrix (lownerLambdaPeriods a x w N parity) (lownerLambdaPeriods a x w N (!parity)) ℚ :=
  fun i j =>
    let d := lownerLambdaLocalDepth S u a x
    let (V, E) := lownerLambdaNodeDigits S u d w i.val
    let (W, _) := lownerLambdaNodeDigits S u d w j.val
    if i.val = j.val then E else (W - V) / ((j.val : ℚ) - i.val)

theorem lownerLambdaNodeDigits_before_first (S : CauchyScheme) (u d : ℕ) (w : ℝ) (j : ℕ)
    (hS : (lownerActiveTerms S).Nonempty) (h : w + j ≤ lownerLambdaFirstPhase S u hS) :
    lownerLambdaNodeDigits S u d w j = 0 := by
  classical
  unfold lownerLambdaNodeDigits
  apply Finset.sum_eq_zero
  intro a ha
  have hθ := lownerLambdaFirstPhase_le S u (Finset.mem_filter.mp ha).1
  have hθ' : (lownerLambdaFirstPhase S u hS : ℝ) ≤ lownerLambdaPhase a.1 u := by exact_mod_cast hθ
  apply Finset.sum_eq_zero
  intro k _
  apply ite_eq_right
  push_cast
  linarith [show 0 ≤ (k : ℝ) by positivity]

/-- The two alternating parities use transposed rational blocks (B25′). -/
theorem lownerLambdaPatternBlock_flip_apply
    (S : CauchyScheme) (u : ℕ) (a x w : ℝ) (N : ℕ) (parity : Bool)
    (i : lownerLambdaPeriods a x w N parity) (j : lownerLambdaPeriods a x w N (!parity)) :
    lownerLambdaPatternBlock S u a x w N parity i j =
      lownerLambdaPatternBlock S u a x w N (!parity) j
        ⟨i.val, by simpa only [Bool.not_not] using i.property⟩ := by
  unfold lownerLambdaPatternBlock
  dsimp only
  by_cases h : i.val = j.val
  · simp [h]
  · rw [ite_eq_right (fun hij => h hij), ite_eq_right (fun hji => h hji.symm),
      show (i.val : ℚ) - j.val = -((j.val : ℚ) - i.val) by ring,
      show (lownerLambdaNodeDigits S u (lownerLambdaLocalDepth S u a x) w i.val).1 -
          (lownerLambdaNodeDigits S u (lownerLambdaLocalDepth S u a x) w j.val).1 =
        -((lownerLambdaNodeDigits S u (lownerLambdaLocalDepth S u a x) w j.val).1 -
          (lownerLambdaNodeDigits S u (lownerLambdaLocalDepth S u a x) w i.val).1) by ring,
      neg_div_neg_eq]

end CatalanCore.Uniform.Content.Generic.UR
