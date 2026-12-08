module

public import CatalanCore.Uniform.Content.Generic.UR.RowL2Win
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFormRefl

@[expose] public section

/-!
# Row L2, part 4: the lattice form of the window counts of a reflected class

For the y-class of the label `r/n` (`0 < r`, `2r < p`) and a threshold `T`, the lattice points `r + pσ`
of the x-class `r` with `|r + pσ| ≤ ⌊nT⌋` are the `σ` with `−D₋(T) ≤ σ ≤ D₊(T)`,
`D₊ = ⌊(T − β)/x⌋`, `D₋ = ⌊(T + β)/x⌋` (`β = r/n`, `x = p/n`), and the class count of `(0, T]` is
`D₊ + 1 + D₋` (`classCount_true`).  `D₋ − D₊ ∈ {0, 1}` (since `2β < x`), so the parity of the count decides
`D₋ = D₊ + 1` (even count) or `D₋ = D₊` (odd count) ([ADD] Prop A.1 (1), [F1] Thm 3.1 (6)).  The symmetric
form `σ ↦ −σ − 1` resp. `σ ↦ −σ` of the interval is `abs_mirror_even` / `abs_mirror_odd`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

section Latt

/-- `D₊(T) = ⌊(T − β)/x⌋`, `β = r/n`, `x = p/n`. -/
def Dp (n p : ℕ) (r : ℤ) (T : ℚ) : ℤ := ⌊(T - (r : ℚ) / n) / ((p : ℚ) / n)⌋

/-- `D₋(T) = ⌊(T + β)/x⌋`. -/
def Dm (n p : ℕ) (r : ℤ) (T : ℚ) : ℤ := ⌊(T + (r : ℚ) / n) / ((p : ℚ) / n)⌋

variable {n p : ℕ} {r : ℤ}

lemma Dp_le_iff (hn : 0 < n) (hp : 0 < p) (σ : ℤ) (T : ℚ) :
    σ ≤ Dp n p r T ↔ r + (p : ℤ) * σ ≤ ⌊(n : ℚ) * T⌋ := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hn0 : (n : ℚ) ≠ 0 := hn'.ne'
  have hp0 : (p : ℚ) ≠ 0 := hp'.ne'
  unfold Dp
  rw [Int.le_floor, Int.le_floor]
  have e : (T - (r : ℚ) / n) / ((p : ℚ) / n) = ((n : ℚ) * T - r) / p := by
    field_simp
  rw [e, le_div_iff₀ hp']
  push_cast
  constructor <;> intro h <;> linarith

lemma Dm_le_iff (hn : 0 < n) (hp : 0 < p) (σ : ℤ) (T : ℚ) :
    σ ≤ Dm n p r T ↔ -r + (p : ℤ) * σ ≤ ⌊(n : ℚ) * T⌋ := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hn0 : (n : ℚ) ≠ 0 := hn'.ne'
  have hp0 : (p : ℚ) ≠ 0 := hp'.ne'
  unfold Dm
  rw [Int.le_floor, Int.le_floor]
  have e : (T + (r : ℚ) / n) / ((p : ℚ) / n) = ((n : ℚ) * T + r) / p := by
    field_simp
  rw [e, le_div_iff₀ hp']
  push_cast
  constructor <;> intro h <;> linarith

/-- The lattice points of the x-class `r` inside `|x| ≤ ⌊nT⌋`: `−D₋ ≤ σ ≤ D₊`. -/
lemma abs_le_iff_sigma (hn : 0 < n) (hp : 0 < p) (σ : ℤ) (T : ℚ) :
    |r + (p : ℤ) * σ| ≤ ⌊(n : ℚ) * T⌋ ↔ (-Dm n p r T ≤ σ ∧ σ ≤ Dp n p r T) := by
  rw [abs_le]
  have h1 := Dp_le_iff (r := r) hn hp σ T
  have h2 := Dm_le_iff (r := r) hn hp (-σ) T
  constructor
  · rintro ⟨hl, hu⟩
    have h3 : -σ ≤ Dm n p r T := h2.mpr (by linarith)
    exact ⟨by omega, h1.mpr hu⟩
  · rintro ⟨hl, hu⟩
    have h3 : -σ ≤ Dm n p r T := by omega
    have h4 := h2.mp h3
    exact ⟨by linarith, h1.mp hu⟩

lemma abs_mirror_odd (hn : 0 < n) (hp : 0 < p) {T : ℚ} (hD : Dm n p r T = Dp n p r T) (σ : ℤ) :
    |r + (p : ℤ) * σ| ≤ ⌊(n : ℚ) * T⌋ ↔ |r + (p : ℤ) * (-σ)| ≤ ⌊(n : ℚ) * T⌋ := by
  rw [abs_le_iff_sigma hn hp, abs_le_iff_sigma hn hp, hD]
  omega

lemma abs_mirror_even (hn : 0 < n) (hp : 0 < p) {T : ℚ} (hD : Dm n p r T = Dp n p r T + 1)
    (σ : ℤ) :
    |r + (p : ℤ) * σ| ≤ ⌊(n : ℚ) * T⌋ ↔ |r + (p : ℤ) * (-σ - 1)| ≤ ⌊(n : ℚ) * T⌋ := by
  rw [abs_le_iff_sigma hn hp, abs_le_iff_sigma hn hp, hD]
  omega

/-- `D₋ − D₊ ∈ {0, 1}` for `0 < r`, `2r < p`. -/
lemma Dm_sub_Dp (hn : 0 < n) (hp : 0 < p) (hr0 : 0 < r) (hr2 : 2 * r < p) (T : ℚ) :
    Dp n p r T ≤ Dm n p r T ∧ Dm n p r T ≤ Dp n p r T + 1 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : (0 : ℚ) < (p : ℚ) / n := by positivity
  have hr0' : (0 : ℚ) < r := by exact_mod_cast hr0
  have hr2' : 2 * (r : ℚ) < p := by exact_mod_cast hr2
  have hβ : 0 < (r : ℚ) / n := by positivity
  have hβx : 2 * ((r : ℚ) / n) < (p : ℚ) / n := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hr2' hn'
  constructor
  · unfold Dp Dm
    refine Int.floor_le_floor ?_
    refine div_le_div_of_nonneg_right ?_ hx.le
    linarith
  · unfold Dp Dm
    have e : (T + (r : ℚ) / n) / ((p : ℚ) / n) =
        (T - (r : ℚ) / n) / ((p : ℚ) / n) + 2 * ((r : ℚ) / n) / ((p : ℚ) / n) := by
      field_simp
      ring
    rw [e]
    have h1 : 2 * ((r : ℚ) / n) / ((p : ℚ) / n) ≤ 1 := by
      rw [div_le_one hx]; exact hβx.le
    calc ⌊(T - (r : ℚ) / n) / ((p : ℚ) / n) + 2 * ((r : ℚ) / n) / ((p : ℚ) / n)⌋
        ≤ ⌊(T - (r : ℚ) / n) / ((p : ℚ) / n) + 1⌋ := Int.floor_le_floor (by linarith)
      _ = ⌊(T - (r : ℚ) / n) / ((p : ℚ) / n)⌋ + 1 := Int.floor_add_one _

lemma floor_zero_sub (hn : 0 < n) (hp : 0 < p) (hr0 : 0 < r) (hr2 : 2 * r < p) :
    ⌊(0 - (r : ℚ) / n) / ((p : ℚ) / n)⌋ = -1 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : (0 : ℚ) < (p : ℚ) / n := by positivity
  have hr0' : (0 : ℚ) < r := by exact_mod_cast hr0
  have hr2' : 2 * (r : ℚ) < p := by exact_mod_cast hr2
  have hβ : 0 < (r : ℚ) / n := by positivity
  have hβx : 2 * ((r : ℚ) / n) < (p : ℚ) / n := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hr2' hn'
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hx]
    push_cast
    linarith
  · rw [div_lt_iff₀ hx]
    push_cast
    linarith

lemma floor_zero_add (hn : 0 < n) (hp : 0 < p) (hr0 : 0 < r) (hr2 : 2 * r < p) :
    ⌊(0 + (r : ℚ) / n) / ((p : ℚ) / n)⌋ = 0 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : (0 : ℚ) < (p : ℚ) / n := by positivity
  have hr0' : (0 : ℚ) < r := by exact_mod_cast hr0
  have hr2' : 2 * (r : ℚ) < p := by exact_mod_cast hr2
  have hβ : 0 < (r : ℚ) / n := by positivity
  have hβx : 2 * ((r : ℚ) / n) < (p : ℚ) / n := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hr2' hn'
  rw [Int.floor_eq_iff]
  constructor
  · push_cast
    positivity
  · rw [div_lt_iff₀ hx]
    push_cast
    linarith

/-- **The class count up to `T`** (`T ≥ 0`): `D₊ + 1 + D₋`. -/
lemma classCount_true_Dpm (hn : 0 < n) (hp : 0 < p) (hr0 : 0 < r) (hr2 : 2 * r < p) {T : ℚ}
    (hT : 0 ≤ T) :
    ((classCount true ((r : ℚ) / n) ((p : ℚ) / n) 0 T : ℕ) : ℤ) =
      Dp n p r T + 1 + Dm n p r T := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hx : (0 : ℚ) < (p : ℚ) / n := by positivity
  have hr0' : (0 : ℚ) < r := by exact_mod_cast hr0
  have hr2' : 2 * (r : ℚ) < p := by exact_mod_cast hr2
  have hβ : 0 < (r : ℚ) / n := by positivity
  have hβx : 2 * ((r : ℚ) / n) < (p : ℚ) / n := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hr2' hn'
  rw [classCount_true hx hβ hβx, floor_zero_sub hn hp hr0 hr2, floor_zero_add hn hp hr0 hr2]
  have h1 : -1 ≤ Dp n p r T := by
    unfold Dp
    have : ((-1 : ℤ) : ℚ) ≤ (T - (r : ℚ) / n) / ((p : ℚ) / n) := by
      rw [le_div_iff₀ hx]
      push_cast
      linarith
    exact Int.le_floor.mpr this
  have h2 : 0 ≤ Dm n p r T := by
    unfold Dm
    have : ((0 : ℤ) : ℚ) ≤ (T + (r : ℚ) / n) / ((p : ℚ) / n) := by
      push_cast
      positivity
    exact Int.le_floor.mpr this
  unfold Dp Dm at *
  push_cast
  omega

end Latt

/-! ### Cells of the thresholds -/

section Cells

lemma profile_congr_cells (F : NodeFamily) {y y' : ℚ}
    (h : ∀ T ∈ F.thresholdSet, (y ≤ T ↔ y' ≤ T)) : F.profile y = F.profile y' := by
  have key : ∀ s ∈ F.segments, ((s.lo < y ∧ y ≤ s.hi) ↔ (s.lo < y' ∧ y' ≤ s.hi)) := by
    intro s hs
    have h1 := h s.lo (F.lo_mem_thresholdSet hs)
    have h2 := h s.hi (F.hi_mem_thresholdSet hs)
    have e1 : s.lo < y ↔ s.lo < y' := by
      rw [← not_le, ← not_le, h1]
    rw [e1, h2]
  unfold NodeFamily.profile NodeFamily.zprof NodeFamily.pprof
  have hz : F.segments.map (fun s => if (s.lo < y ∧ y ≤ s.hi) ∧ 0 < s.order then s.order else 0) =
      F.segments.map (fun s => if (s.lo < y' ∧ y' ≤ s.hi) ∧ 0 < s.order then s.order else 0) :=
    List.map_congr_left fun s hs => by simp only [key s hs]
  have hp : F.segments.map (fun s => if (s.lo < y ∧ y ≤ s.hi) ∧ s.order < 0 then -s.order else 0) =
      F.segments.map (fun s => if (s.lo < y' ∧ y' ≤ s.hi) ∧ s.order < 0 then -s.order else 0) :=
    List.map_congr_left fun s hs => by simp only [key s hs]
  rw [hz, hp]

lemma support_congr_cells (F : NodeFamily) {y y' : ℚ}
    (h : ∀ T ∈ F.thresholdSet, (y ≤ T ↔ y' ≤ T)) : y ∈ F.support ↔ y' ∈ F.support := by
  have key : ∀ s ∈ F.segments, ((s.lo < y ∧ y ≤ s.hi) ↔ (s.lo < y' ∧ y' ≤ s.hi)) := by
    intro s hs
    have h1 := h s.lo (F.lo_mem_thresholdSet hs)
    have h2 := h s.hi (F.hi_mem_thresholdSet hs)
    have e1 : s.lo < y ↔ s.lo < y' := by
      rw [← not_le, ← not_le, h1]
    rw [e1, h2]
  constructor
  · rintro ⟨s, hs, hh⟩
    exact ⟨s, hs, (key s hs).mp hh⟩
  · rintro ⟨s, hs, hh⟩
    exact ⟨s, hs, (key s hs).mpr hh⟩

lemma support_pos (F : NodeFamily) (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {y : ℚ}
    (hy : y ∈ F.support) : 0 < y := by
  obtain ⟨s, hs, h1, _⟩ := hy
  exact lt_of_le_of_lt (hpos s hs) h1

/-- For `a ≠ 0` the point `a` of the reflected configuration is a point iff `|a|/n` is in the support. -/
lemma mem_pts_refl_iff (F : NodeFamily) (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n : ℕ} (hn : 0 < n)
    {a : ℤ} (ha : a ≠ 0) :
    a ∈ (Conf.ofFamilyRefl F n).pts ↔ (((|a| : ℤ) : ℚ) / n) ∈ F.support := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [Conf.mem_pts_ofFamilyRefl, Conf.mem_pts_ofFamilyPos F hn a,
    Conf.mem_pts_ofFamilyPos F hn (-a)]
  rcases lt_or_gt_of_ne ha with h | h
  · have h1 : ¬ ((a : ℚ) / n ∈ F.support) := fun hs => by
      have h2 := support_pos F hpos hs
      have h3 : (a : ℚ) / n < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h) hn'
      linarith
    rw [abs_of_neg h]
    push_cast
    simp [h1, ha]
  · have h1 : ¬ (((-a : ℤ) : ℚ) / n ∈ F.support) := fun hs => by
      have h2 := support_pos F hpos hs
      have h3 : ((-a : ℤ) : ℚ) / n < 0 := div_neg_of_neg_of_pos (by exact_mod_cast (by omega : -a < 0)) hn'
      linarith
    rw [abs_of_pos h]
    push_cast at h1 ⊢
    simp [h1, ha]

lemma abs_div_le_iff {n : ℕ} (hn : 0 < n) (a : ℤ) (T : ℚ) :
    (((|a| : ℤ) : ℚ) / n ≤ T) ↔ |a| ≤ ⌊(n : ℚ) * T⌋ := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn', Int.le_floor, mul_comm]

end Cells

end

end CatalanCore.Uniform.Content.Generic.UR
