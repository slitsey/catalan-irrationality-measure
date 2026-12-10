module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalZeta
public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalFixedWidth

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.Eval

def closedPreciseTaylorDegree (p : ℕ) : ℕ := p / 2 + 8

def closedPreciseTaylorScale (p : ℕ) : ℕ := closedOddScale (p + 9)

/-- The three Taylor rows, with each zeta enclosure computed only once. -/
structure ClosedTaylorRows where
  psi : List Iv
  psi1 : List Iv
  gamma : List Iv

private def closedTaylorEntry (p d j : ℕ) : Iv × Iv × Iv :=
  let T := closedPreciseTaylorScale p
  let box := closedZetaWide (j + 2) (p + (d + 1).log2 + 8)
  (closedToFixed T box,
    closedToFixed T (box.scale ((j : ℚ) + 1)),
    closedToFixed T (box.scale (1 / ((j : ℚ) + 2))))

def closedPreciseTaylorRows (p d : ℕ) : ClosedTaylorRows :=
  let entries := (List.range d).map (closedTaylorEntry p d)
  ⟨entries.map Prod.fst, entries.map (fun e ↦ e.2.1), entries.map (fun e ↦ e.2.2)⟩

private theorem closedTaylorWeighted_width (p d j : ℕ) (c : ℚ)
    (hc : |(c : ℝ)| ≤ (d : ℝ) + 1) :
    (closedToFixed (closedPreciseTaylorScale p)
      ((closedZetaWide (j + 2) (p + (d + 1).log2 + 8)).scale c)).tickWidth ≤ 2 := by
  let B := (d + 1).log2
  let T := closedPreciseTaylorScale p
  have hT : (T : ℝ) ≤ (2 : ℝ) ^ (p + 11) := by
    dsimp [T, closedPreciseTaylorScale, closedOddScale]
    push_cast
    rw [show p + 9 + 1 = p + 10 by omega, show p + 11 = (p + 10) + 1 by omega, pow_succ (2 : ℝ) (p + 10)]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 10) := one_le_pow₀ (by norm_num)
    linarith
  have hB : (d : ℝ) + 1 ≤ (2 : ℝ) ^ (B + 1) := by
    have h := (closed_pow_log2_succ (d + 1)).le
    push_cast at h
    exact h
  have hz := closedZetaWide_width (p := j + 2) (by omega) (p + B + 8)
  let Z := closedZetaWide (j + 2) (p + B + 8)
  have hz' : (Z.scale c).width ≤ (20 : ℝ) / (2 : ℝ) ^ (p + 16) := by
    rw [ClosedInterval.width_scale]
    calc
      _ ≤ |(c : ℝ)| * (10 / (2 : ℝ) ^ (p + B + 8 + 8)) :=
        mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ ≤ (2 : ℝ) ^ (B + 1) * (10 / (2 : ℝ) ^ (p + B + 8 + 8)) :=
        mul_le_mul_of_nonneg_right (hc.trans hB) (by positivity)
      _ = _ := by
        rw [show p + B + 8 + 8 = B + (p + 16) by omega, pow_add (2 : ℝ) B (p + 16),
          pow_succ (2 : ℝ) B]
        field_simp
        <;> ring
  apply closedToFixed_width_two
  have hTZ := mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg T)
  have hZ := mul_le_mul_of_nonneg_right hT
    (by positivity : 0 ≤ (20 : ℝ) / (2 : ℝ) ^ (p + 16))
  refine (hTZ.trans hZ).trans_lt ?_
  rw [show p + 16 = (p + 11) + 5 by omega, pow_add (2 : ℝ) (p + 11) 5]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (p + 11) := by positivity
  rw [show (2 : ℝ) ^ (p + 11) * (20 / ((2 : ℝ) ^ (p + 11) * 2 ^ 5)) = 5 / 8 by
    field_simp <;> ring]
  norm_num

theorem closedPreciseTaylorRows_width (p d : ℕ) :
    (∀ a ∈ (closedPreciseTaylorRows p d).psi, a.tickWidth ≤ 2) ∧
    (∀ a ∈ (closedPreciseTaylorRows p d).psi1, a.tickWidth ≤ 2) ∧
    (∀ a ∈ (closedPreciseTaylorRows p d).gamma, a.tickWidth ≤ 2) := by
  simp only [closedPreciseTaylorRows, List.map_map, Function.comp_def, List.mem_map, List.mem_range,
    forall_exists_index, and_imp]
  refine ⟨?_, ?_, ?_⟩ <;> intro a j hj he <;> subst a
  · have h := closedTaylorWeighted_width p d j 1 (by simp <;> positivity)
    simpa only [closedTaylorEntry, show ∀ I : ClosedInterval, I.scale 1 = I by
      intro I; simp [ClosedInterval.scale]] using h
  · apply closedTaylorWeighted_width
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
    have hj' : (j : ℝ) ≤ d := by exact_mod_cast hj.le
    linarith
  · apply closedTaylorWeighted_width
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 2))]
    have h : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hj' : (0 : ℝ) ≤ j := by positivity
      linarith
    exact h.trans (le_add_of_nonneg_left (Nat.cast_nonneg d))

private theorem closedBetweenMaps {α β γ : Type} (r : β → γ → Prop) (f : α → β) (g : α → γ)
    (xs : List α) (h : ∀ a ∈ xs, r (f a) (g a)) :
    List.Forall₂ r (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons a as ih =>
    exact List.Forall₂.cons (h a (List.mem_cons_self ..))
      (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))

theorem closedPreciseTaylorRows_sound (p d : ℕ) :
    List.Forall₂ (EncT (closedPreciseTaylorScale p)) (closedPreciseTaylorRows p d).psi
      ((List.range d).map (fun (j : ℕ) ↦ zT (j + 2))) ∧
    List.Forall₂ (EncT (closedPreciseTaylorScale p)) (closedPreciseTaylorRows p d).psi1
      ((List.range d).map (fun (j : ℕ) ↦ ((j : ℝ) + 1) * zT (j + 2))) ∧
    List.Forall₂ (EncT (closedPreciseTaylorScale p)) (closedPreciseTaylorRows p d).gamma
      ((List.range d).map (fun (j : ℕ) ↦ zT (j + 2) / ((j : ℝ) + 2))) := by
  simp only [closedPreciseTaylorRows, List.map_map, Function.comp_def]
  refine ⟨?_, ?_, ?_⟩ <;> apply closedBetweenMaps <;> intro j hj
  · exact closedToFixed_sound (closedZetaWide_sound (by omega) _)
  · apply closedToFixed_sound
    have h := ClosedInterval.has_scale
      (closedZetaWide_sound (p := j + 2) (by omega) (p + (d + 1).log2 + 8))
      ((j : ℚ) + 1)
    push_cast at h
    exact h
  · apply closedToFixed_sound
    have h := ClosedInterval.has_scale
      (closedZetaWide_sound (p := j + 2) (by omega) (p + (d + 1).log2 + 8)) (1 / ((j : ℚ) + 2))
    push_cast at h
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using h

theorem closedRealHorner_range (x : ℝ) (d : ℕ) (f : ℕ → ℝ) :
    closedRealHorner x ((List.range d).map f) =
      ∑ j ∈ Finset.range d, f j * x ^ j := by
  induction d generalizing f with
  | zero => simp [closedRealHorner]
  | succ d ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, closedRealHorner,
      ih, Finset.sum_range_succ', Finset.mul_sum]
    conv_rhs => rw [add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro j _
      simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ]
      ring

end CatalanCore.Uniform.Content.Generic.Eval
