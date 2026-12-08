module

public import CatalanCore.Uniform.Decay.Class.ClassDCarrier
public import CatalanCore.Uniform.Decay.Class.ClassDNV
public import CatalanCore.Uniform.Content.Shape.Alt
public import CatalanCore.Uniform.NV.PoleSource
public import CatalanFrames.P6.Const

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.D10

open Filter Finset Polynomial
open CatalanCore
open CatalanCore.Uniform.Content.Shape
open CatalanCore.Uniform.Support
open CatalanCore.Rect.CharZeroNV
open CatalanCore.Arith.Hybrid.FiniteFieldCorank
open CatalanFrames.P6

def simplePole (offset weight rate : ℚ) (head : ℕ → ℕ)
    (hpos : 0 < offset) (hle : offset ≤ 1) : ClassDPole where
  offset := offset
  offset_pos := hpos
  offset_le := hle
  order := 1
  order_pos := by decide
  weight := weight
  head := head
  headRate := rate
  headError := 0

/-- The first coset is stationary and the other two follow the integral ray. -/
def poles : Fin 3 → ClassDPole :=
  ![simplePole (2 / 3) (-2 / 9) 0 (fun _ => 0) (by norm_num) (by norm_num),
    simplePole (1 / 2) (1 / 3) (13 / 180) (9464 * ·) (by norm_num) (by norm_num),
    simplePole 1 (-1 / 9) (12 / 91) (17280 * ·) (by norm_num) (by norm_num)]

private theorem hurwitz_two_thirds : hurwitzTail2 (2 / 3) = 9 * ∑' k : ℕ, 1 / ((3 * k + 2 : ℕ) : ℝ) ^ 2 := by
  unfold hurwitzTail2
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  push_cast
  have h : (k : ℝ) + 2 / 3 ≠ 0 := by positivity
  field_simp
  <;> ring

private theorem pole_tsum (p : ClassDPole) (h : p.order = 1) :
    ∑' k : ℕ, ((p.diagonalTerm k : ℚ) : ℝ) = (p.weight : ℝ) * hurwitzTail2 p.offset := by
  unfold hurwitzTail2
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp [ClassDPole.diagonalTerm, h, div_eq_mul_inv]

theorem centre_eq_tsum : chi3L2 = ∑ j, ∑' k : ℕ, ((poles j).diagonalTerm k : ℝ) := by
  rw [Fin.sum_univ_three, pole_tsum _ rfl, pole_tsum _ rfl, pole_tsum _ rfl]
  change chi3L2 = ((-2 / 9 : ℚ) : ℝ) * hurwitzTail2 (2 / 3) +
    ((1 / 3 : ℚ) : ℝ) * hurwitzTail2 (1 / 2) + ((-1 / 9 : ℚ) : ℝ) * hurwitzTail2 1
  rw [chi3L2_eq_sub, hurwitz_two_thirds, hurwitz_half, hurwitz_one]
  have h₃ := split_three
  have h₂ := split_two
  push_cast at h₃ h₂ ⊢
  linarith

/-- The exact rationally recentered native ladder at the prescribed suffix. -/
noncomputable def design : ClassDRationalDesign where
  centre := chi3L2
  stride := 131040
  stride_pos := by decide
  depth := fun _ => 1
  depthBound := 1
  depth_le := Filter.Eventually.of_forall fun _ => le_rfl
  geometry := fun j => (altGeom (27 / 80) (by norm_num)).geometry (131040 * j)
  value := fun r i => ∑ j, ∑ k ∈ Finset.range i, (poles j).increment r k
  diagonal := fun r i => ∑ j, ∑ k ∈ Finset.range (i + (poles j).head r), (poles j).diagonalTerm k
  poleCount := 3
  pole := poles
  blocks := altGeom (27 / 80) (by norm_num)
  geometry_eq := fun _ => rfl
  pole_balance := by rw [Fin.sum_univ_three]; norm_num [poles, simplePole]
  head_close := by
    intro r j
    fin_cases j <;> norm_num [poles, simplePole, Nat.cast_mul] <;> ring_nf
  value_eq := fun _ _ => rfl
  diagonal_eq := fun _ _ => rfl
  centre_eq := centre_eq_tsum

theorem nativeScale_eq (i : design.familyOf.ι) : design.nativeScale i = 131040 * i.1 := rfl

theorem common_eq (j : ℕ) : (design.geometry j).C = Finset.range (131040 * j) :=
  altGeom_C (27 / 80) (by norm_num) _

theorem border_eq (j : ℕ) : (design.geometry j).k = 22113 * j := by
  have he : (131040 * j) % 2 = 0 := by omega
  change ((altGeom (27 / 80) (by norm_num)).geometry (131040 * j)).X'.card = _
  have hinj : Function.Injective (fun i : ℕ => 131040 * j + 2 * i) := by
    intro a b h
    change 131040 * j + 2 * a = 131040 * j + 2 * b at h
    omega
  rw [altGeom_X _ _ he, Finset.card_image_of_injective _ hinj, Finset.card_range, altGeom_borderSize _ _ he]
  have h₁ : (27 / 80 : ℚ) * ((131040 * j : ℕ) : ℚ) / 2 = ((22113 * j : ℕ) : ℚ) := by push_cast; ring
  have h₂ : ((27 / 80 : ℚ) * ((131040 * j : ℕ) : ℚ) - 1) / 2 = ((22113 * j : ℕ) : ℚ) - 1 / 2 := by
    linarith
  rw [h₁, Nat.ceil_natCast, h₂]
  by_cases hj : j = 0
  · subst j
    simp
  have hm : 22113 * j ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hm |>.mpr]
  · simp
  refine ⟨?_, by linarith⟩
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm), Nat.cast_one]
  linarith

theorem rank_plus_suffix_eq (j : ℕ) : (131040 * j : ℝ) + (design.geometry j).k =
    (187 / 160 : ℝ) * (131040 * j : ℝ) := by
  rw [border_eq]
  push_cast
  ring

def stepPole (r : ℕ) (j : Fin 3) : ℚ :=
  -((poles j).head r : ℚ) - (poles j).offset

private theorem stepPole_ne (r : ℕ) : stepPole r 0 ≠ stepPole r 1 ∧
    stepPole r 0 ≠ stepPole r 2 ∧ stepPole r 1 ≠ stepPole r 2 := by
  have h₀ : (0 : ℚ) ≤ r := Nat.cast_nonneg r
  constructor
  · intro h
    norm_num [stepPole, poles, simplePole, Nat.cast_mul] at h
    by_cases hr : r = 0
    · norm_num [hr] at h
    · have h₁ : (1 : ℚ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr
      linarith
  constructor <;> intro h <;>
    norm_num [stepPole, poles, simplePole, Nat.cast_mul] at h <;> linarith

private theorem stepPole_injective (r : ℕ) : Function.Injective (stepPole r) := by
  obtain ⟨h01, h02, h12⟩ := stepPole_ne r
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim |
    exact (h02 h).elim | exact (h02 h.symm).elim |
    exact (h12 h).elim | exact (h12 h.symm).elim

def stepPoleSet (r : ℕ) : Finset ℚ := Finset.univ.image (stepPole r)

noncomputable def stepResidue (r : ℕ) : ℚ → ℚ :=
  Function.extend (stepPole r) (fun j => (poles j).weight) (fun _ => 0)

private theorem stepResidue_at (r : ℕ) (j : Fin 3) :
    stepResidue r (stepPole r j) = (poles j).weight :=
  (stepPole_injective r).extend_apply _ _ j

private theorem sum_stepPoles (r : ℕ) (f : ℚ → ℚ → ℚ) :
    ∑ z ∈ stepPoleSet r, f z (stepResidue r z) = ∑ j, f (stepPole r j) (poles j).weight := by
  unfold stepPoleSet
  rw [Finset.sum_image (stepPole_injective r).injOn]
  simp_rw [stepResidue_at]

private theorem stepPoleSet_card (r : ℕ) : (stepPoleSet r).card = 3 := by
  rw [stepPoleSet, Finset.card_image_of_injective _ (stepPole_injective r),
    Finset.card_univ, Fintype.card_fin]

private theorem nat_not_stepPoleSet (r a : ℕ) : (a : ℚ) ∉ stepPoleSet r := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  have hpos := (poles j).offset_pos
  unfold stepPole at hj
  linarith [Nat.cast_nonneg (α := ℚ) ((poles j).head r), Nat.cast_nonneg (α := ℚ) a]

private theorem stepPole_translate (r : ℕ) (j : Fin 3) (k : ℤ)
    (he : stepPole r j = stepPole r 0 + (k : ℚ)) : k = 0 := by
  fin_cases j
  · change stepPole r 0 = stepPole r 0 + (k : ℚ) at he
    have h : (k : ℚ) = 0 := by linarith
    exact_mod_cast h
  · have h : (6 : ℤ) * (-((9464 * r : ℕ) : ℤ) - k) = -1 := by
      have hq : (6 : ℚ) * (-((9464 * r : ℕ) : ℚ) - (k : ℚ)) = -1 := by
        norm_num [stepPole, poles, simplePole] at he
        push_cast
        linarith
      exact_mod_cast hq
    omega
  · have h : (3 : ℤ) * (-((17280 * r : ℕ) : ℤ) - k) = 1 := by
      have hq : (3 : ℚ) * (-((17280 * r : ℕ) : ℚ) - (k : ℚ)) = 1 := by
        norm_num [stepPole, poles, simplePole] at he
        push_cast
        linarith
      exact_mod_cast hq
    omega

private theorem stepPole_not_translate (r : ℕ) (k : ℤ) (hk : k ≠ 0) :
    stepPole r 0 + (k : ℚ) ∉ stepPoleSet r := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  exact hk (stepPole_translate r j k hj)

private theorem stepPole_isolated (r : ℕ) :
    NV.IsolatedStepPole 1 (stepPole r 0)
      (NV.poleDenominator (stepPoleSet r)) (NV.poleNumerator (stepPoleSet r) (stepResidue r)) := by
  have hp : stepPole r 0 ∈ stepPoleSet r := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  refine {
    step_ne_zero := one_ne_zero
    pole := ?_
    residue := ?_
    forward := ?_
    backward := ?_ }
  · change (rootProduct (stepPoleSet r)).eval (stepPole r 0) = 0
    rw [rootProduct_factor _ hp]
    simp
  · change (numerator (stepPoleSet r) (stepResidue r)).eval (stepPole r 0) ≠ 0
    rw [eval_numerator_punctured _ _ hp]
    refine mul_ne_zero ?_ (punctured_eval_ne_zero _ _)
    rw [stepResidue_at]
    norm_num [poles, simplePole]
  · intro n
    apply rootProduct_eval_ne_zero
    simpa [Int.cast_add, Int.cast_natCast] using
      stepPole_not_translate r ((n : ℤ) + 1) (by omega)
  · intro n
    apply rootProduct_eval_ne_zero
    simpa [Int.cast_add, Int.cast_natCast, sub_eq_add_neg] using
      stepPole_not_translate r (-((n : ℤ) + 1)) (by omega)

private theorem value_step (r a : ℕ) :
    design.value r (a + 1) - design.value r a =
      ∑ z ∈ stepPoleSet r, stepResidue r z / ((a : ℚ) - z) := by
  rw [sum_stepPoles r (fun z w => w / ((a : ℚ) - z)),
    design.value_eq, design.value_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_range_succ, add_sub_cancel_left]
  change (poles j).increment r a = _
  have h : (poles j).order = 1 := by fin_cases j <;> rfl
  rw [ClassDPole.increment, h, pow_one]
  congr 1
  unfold stepPole
  push_cast
  ring

private theorem diagonal_step (r a : ℕ) :
    design.diagonal r (a + 1) - design.diagonal r a =
      ∑ z ∈ stepPoleSet r, stepResidue r z / ((a : ℚ) - z) ^ 2 := by
  rw [sum_stepPoles r (fun z w => w / ((a : ℚ) - z) ^ 2),
    design.diagonal_eq, design.diagonal_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show a + 1 + (design.pole j).head r = a + (design.pole j).head r + 1 by omega,
    Finset.sum_range_succ, add_sub_cancel_left]
  change (poles j).diagonalTerm (a + (poles j).head r) = _
  have h : (poles j).order = 1 := by fin_cases j <;> rfl
  rw [ClassDPole.diagonalTerm, h]
  push_cast
  unfold stepPole
  ring_nf

private theorem step_data (r : ℕ) (x : ℚ) :
    NV.StepData 1 (NV.poleDenominator (stepPoleSet r))
      (NV.poleNumerator (stepPoleSet r) (stepResidue r))
      (NV.onNaturals (design.value r)) (NV.onNaturals fun a => x - design.diagonal r a) := by
  constructor
  · intro a
    rw [← Nat.cast_add, NV.onNaturals_nat, NV.onNaturals_nat, value_step]
    exact NV.pole_value_cleared _ _ _ (nat_not_stepPoleSet r a)
  · intro a
    simp only [← Nat.cast_add, NV.onNaturals_nat]
    rw [value_step, show x - design.diagonal r (a + 1) - (x - design.diagonal r a) =
      -(design.diagonal r (a + 1) - design.diagonal r a) by ring, diagonal_step, mul_neg, ← sub_eq_add_neg]
    exact NV.pole_jet_cleared _ _ _ (nat_not_stepPoleSet r a)

private theorem components (r : ℕ) (hr : 0 < r) :
    NV.componentCount ((design.geometry r).C ∪ (design.geometry r).X' ∪ (design.geometry r).Y') 1 = 1 ∧
      NV.componentCount (design.geometry r).C 1 = 1 := by
  have h := altGeom_hybShape (27 / 80) (by norm_num : (0 : ℚ) < 27 / 80)
      (by omega : (131040 * r) % 2 = 0)
  have hnodes := hybrid_nodes_eq (design.geometry r) (131040 * r) h.C_eq h.xs_eq h.ys_eq
  rw [hnodes, common_eq]
  exact ⟨componentCount_range _ (by omega), componentCount_range _ (by omega)⟩

/-- Shift one on the actual moving pole table gives deletion depth one at
each positive native step. -/
noncomputable def lownerStep : design.toClassDDesign.LownerStep where
  shift := 1
  shift_pos := by decide
  numerator := fun r => NV.poleNumerator (stepPoleSet r) (stepResidue r)
  denominator := fun r => NV.poleDenominator (stepPoleSet r)
  denominator_degree := by
    intro r
    rw [NV.degree_poleDenominator, stepPoleSet_card]
    decide
  balanced := by
    intro r
    rw [NV.degree_poleDenominator]
    apply NV.degree_poleNumerator
    rw [sum_stepPoles r (fun _ w => w)]
    rw [Fin.sum_univ_three]
    norm_num [poles, simplePole]
  regular := by intro r a; exact rootProduct_eval_ne_zero _ _ (nat_not_stepPoleSet r a)
  stepData := by exact step_data
  nonsummable := by intro r; exact (stepPole_isolated r).nonsummable
  visible := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have h := (components r hr).1
    rw [h, NV.degree_poleDenominator, stepPoleSet_card, common_eq, Finset.card_range]
    omega
  depth_le := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    have h := components r hr
    rw [h.1, h.2, NV.degree_poleDenominator, stepPoleSet_card]
    change (3 + 1 + 1 - 2) / 2 ≤ (1 : ℕ)
    decide

end CatalanCore.Uniform.Decay.Class.D10
