module

public import CatalanCore.Uniform.Measure.Window
public import CatalanCore.Zeta5.Criterion.Nearby
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace CatalanCore.Uniform

open Filter Matrix Real

/-- Every sufficiently large relative window contains an admissible member. -/
def HasRelativeScaleCover (Fam : PolyFamily) (scale : Fam.ι → ℕ) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → ∀ᶠ H : ℝ in atTop,
    ∃ i, Fam.Adm i ∧ u * H < (scale i : ℝ) ∧ (scale i : ℝ) ≤ v * H

/-- An affine determinant from a positive moment Gram and its relative
quadratic-form estimate. The normalization may be any nonzero scalar. -/
structure PositiveGramDescription where
  familyOf : PolyFamily
  scale : familyOf.ι → ℕ
  size : familyOf.ι → ℕ
  centreGram : (i : familyOf.ι) → Matrix (Fin (size i)) (Fin (size i)) ℝ
  displacement : (i : familyOf.ι) → Matrix (Fin (size i)) (Fin (size i)) ℝ
  normalization : familyOf.ι → ℝ
  normalization_ne_zero : ∀ i, familyOf.Adm i → normalization i ≠ 0
  eval_eq : ∀ i, familyOf.Adm i → ∀ x : ℝ, familyOf.evalR i x =
    normalization i * (centreGram i + (x - familyOf.const) • displacement i).det
  centre_posDef : ∀ i, familyOf.Adm i → (centreGram i).PosDef
  displacement_hermitian : ∀ i, familyOf.Adm i → (displacement i).IsHermitian
  relativeBound : familyOf.ι → ℝ
  relative_nonneg : ∀ i, familyOf.Adm i → 0 ≤ relativeBound i
  relative_form : ∀ i, familyOf.Adm i → ∀ v : Fin (size i) → ℝ,
    |v ⬝ᵥ (displacement i *ᵥ v)| ≤ relativeBound i * (v ⬝ᵥ (centreGram i *ᵥ v))
  perturbationRate : ℝ
  bound_growth : ∀ ε > 0, ∃ R0 : ℕ, ∀ i, familyOf.Adm i → R0 ≤ scale i →
    relativeBound i ≤ Real.exp ((perturbationRate + ε) * (scale i : ℝ))

private theorem posDef_perturbation {m : ℕ} (G M : Matrix (Fin m) (Fin m) ℝ)
    (hG : G.PosDef) (hM : M.IsHermitian) {δ β : ℝ}
    (hβ : ∀ v : Fin m → ℝ, |v ⬝ᵥ (M *ᵥ v)| ≤ β * (v ⬝ᵥ (G *ᵥ v)))
    (hsmall : |δ| * β < 1) : (G + δ • M).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hG.isHermitian.add (hM.smul ?_)) ?_
  · simp [IsSelfAdjoint]
  · intro v hv
    have hstar : star v = v := by ext j; simp
    have hbase := hG.dotProduct_mulVec_pos hv
    rw [hstar] at hbase ⊢
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hpert : |δ * (v ⬝ᵥ (M *ᵥ v))| ≤ |δ| * β * (v ⬝ᵥ (G *ᵥ v)) := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hβ v) (abs_nonneg δ)
    have hlow := (neg_le_neg hpert).trans (neg_abs_le (δ * (v ⬝ᵥ (M *ᵥ v))))
    calc
      0 < (1 - |δ| * β) * (v ⬝ᵥ (G *ᵥ v)) := mul_pos (sub_pos.mpr hsmall) hbase
      _ = (v ⬝ᵥ (G *ᵥ v)) - |δ| * β * (v ⬝ᵥ (G *ᵥ v)) := by ring
      _ ≤ (v ⬝ᵥ (G *ᵥ v)) + δ * (v ⬝ᵥ (M *ᵥ v)) := by linarith

/-- The positive Gram stays nonsingular on the smaller nearby disc. -/
theorem positiveGram_hasNearbyNV (D : PositiveGramDescription) :
    HasNearbyNV D.familyOf D.scale D.perturbationRate := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := D.bound_growth (ε / 2) (half_pos hε)
  refine ⟨max R0 1, ?_⟩
  intro i hi hiR x hx
  have hsNat : 1 ≤ D.scale i := (le_max_right R0 1).trans hiR
  have hs : 0 < (D.scale i : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hsNat)
  have hβ := hR0 i hi ((le_max_left R0 1).trans hiR)
  have hsmall : |(x : ℝ) - D.familyOf.const| * D.relativeBound i < 1 := by
    rw [abs_sub_comm]
    calc
      _ ≤ Real.exp (-(D.perturbationRate + ε) * (D.scale i : ℝ)) *
          Real.exp ((D.perturbationRate + ε / 2) * (D.scale i : ℝ)) :=
        mul_le_mul hx hβ (D.relative_nonneg i hi) (Real.exp_pos _).le
      _ = Real.exp (-(ε / 2) * (D.scale i : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hs)
  have hpencil := posDef_perturbation (D.centreGram i) (D.displacement i)
    (D.centre_posDef i hi) (D.displacement_hermitian i hi) (D.relative_form i hi) hsmall
  intro hzero
  have hReal : D.familyOf.evalR i (x : ℝ) = 0 := by
    rw [CatalanCore.Measure.evalR_cast, hzero, Rat.cast_zero]
  rw [D.eval_eq i hi] at hReal
  exact mul_ne_zero (D.normalization_ne_zero i hi) (ne_of_gt hpencil.det_pos) hReal

/-- Close rational inputs lie inside the smaller nearby disc at a member in
the admissible size window. -/
theorem nvWindow_of_hasNearbyNV {Fam : PolyFamily} {scale : Fam.ι → ℕ} {c μ a b : ℝ}
    (hnv : HasNearbyNV Fam scale c) (hcover : HasRelativeScaleCover Fam scale)
    (hc : 0 ≤ c) (ha : 0 < a) (hab : a < b) (hcb : c * b < μ) :
    NVWindow Fam scale μ a b := by
  have hb := ha.trans hab
  obtain ⟨c', hcc', hc'⟩ := exists_between ((lt_div_iff₀ hb).mpr hcb)
  have hc'0 := hc.trans hcc'.le
  have hc'b := (lt_div_iff₀ hb).mp hc'
  obtain ⟨R0, hR0⟩ := hnv (c' - c) (sub_pos.mpr hcc')
  rw [show c + (c' - c) = c' by ring] at hR0
  have hlog : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (hcover a b ha hab),
    hlog.eventually (eventually_ge_atTop ((R0 : ℝ) / a)),
    hlog.eventually (eventually_ge_atTop 0), eventually_ge_atTop 1] with q hq hlarge hlog0 hq1
  intro p hp
  obtain ⟨i, hi, hlo, hhi⟩ := hq
  have hRlog : (R0 : ℝ) ≤ a * Real.log (q : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ ha).mp hlarge
  have hR : R0 ≤ scale i := by exact_mod_cast hRlog.trans hlo.le
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq1)
  have hnear : (q : ℝ) ^ (-μ) ≤ Real.exp (-c' * (scale i : ℝ)) := by
    rw [Real.rpow_def_of_pos hq0, Real.exp_le_exp]
    calc
      _ = -μ * Real.log (q : ℝ) := by ring
      _ ≤ -(c' * b) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_le_neg hc'b.le) hlog0
      _ = -c' * (b * Real.log (q : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hhi (neg_nonpos.mpr hc'0)
  refine ⟨i, hi, hlo.le, hhi, hR0 i hi hR ((p : ℚ) / q) ?_⟩
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hp.trans hnear

#print axioms positiveGram_hasNearbyNV
#print axioms nvWindow_of_hasNearbyNV

end CatalanCore.Uniform
