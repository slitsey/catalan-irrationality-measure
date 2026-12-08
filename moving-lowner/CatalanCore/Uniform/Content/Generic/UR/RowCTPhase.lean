module

public import CatalanCore.Uniform.Content.Generic.UR.RowCTLayers
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Real.Basic

@[expose] public section

/-! The one-layer cover and its continuous density for the character-tail row. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

def rowCtTent (y : ℝ) : ℝ := min (Int.fract y) (1-Int.fract y)

theorem rowCtTent_nonneg (y : ℝ) : 0≤rowCtTent y :=
  le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

theorem rowCtTent_le_half (y : ℝ) : rowCtTent y≤1/2 := by
  unfold rowCtTent
  by_cases h : Int.fract y≤1/2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

def rowCtDensity (N : ℕ) (x : ℝ) : ℝ :=
  if x=0 then 1 else if 0<x ∧ x≤2*N then 1-(x/N)*rowCtTent (N/x) else 0

theorem rowCtDensity_nonneg (N : ℕ) (x : ℝ) : 0≤rowCtDensity N x := by
  unfold rowCtDensity
  split
  · norm_num
  · split
    next h =>
      have hN : (0 : ℝ)<N := by linarith [h.1, h.2]
      have hx : x/N ≤ 2 := (div_le_iff₀ hN).mpr (by simpa only [mul_comm] using h.2)
      have hx' : 0≤x/N := div_nonneg h.1.le hN.le
      have := mul_le_mul hx (rowCtTent_le_half (N/x)) (rowCtTent_nonneg _) (by norm_num : (0:ℝ)≤2)
      linarith
    · exact le_rfl

theorem rowCtTent_floor (y : ℝ) (hy : 0<y) :
    1-rowCtTent y/y = ((⌊y⌋₊ : ℝ)+max 0 (2*Int.fract y-1))/y := by
  have hsplit : (⌊y⌋₊ : ℝ)+Int.fract y=y := by
    rw [natCast_floor_eq_intCast_floor hy.le, Int.floor_add_fract]
  unfold rowCtTent
  by_cases h : Int.fract y≤1/2
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp
    linarith
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    field_simp
    linarith

/-- The scaled phase of a step is less than one mesh interval above its integer. -/
theorem rowCtStep_phase (S : KroneckerTail) (hS : S.Covers) {m p : ℕ} (hp : p.Prime)
    {i j : Fin m} (hj : 0<j.val) (he : i.val+j.val∈rowCtSteps S m p 1) :
    ∃ r : ℕ, 0≤((i.val : ℝ)+j.val)*(S.N/(p : ℝ))-r ∧
      ((i.val : ℝ)+j.val)*(S.N/(p : ℝ))-r<S.N/(p : ℝ) := by
  obtain ⟨r, hr, hf⟩ := mem_image.mp he
  have hr₀ : 0<r := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  let k := i.val+j.val
  have hk : 0<k := by dsimp [k]; omega
  have honset (l : ℕ) := rowCtStepIndex_le (k := l) hS.2.2.2.2.1 (Nat.mul_pos (pow_pos hp.pos 1) hr₀)
  have hlo : p*r ≤ S.N*k := by
    simpa only [pow_one] using (honset k).mp hf.le
  have hhi : S.N*(k-1)<p*r := by
    apply lt_of_not_ge
    intro h
    have ht := (honset (k-1)).mpr (by simpa only [pow_one] using h)
    rw [hf] at ht
    omega
  have hpr : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hloR : (p : ℝ)*r≤(S.N : ℝ)*((i.val : ℝ)+j.val) := by exact_mod_cast hlo
  have hhiR : (S.N : ℝ)*(((i.val : ℝ)+j.val)-1)<(p : ℝ)*r := by
    have hcast : ((k-1 : ℕ) : ℝ) = (i.val : ℝ)+j.val-1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
      simp [k]
    rw [← hcast]
    exact_mod_cast hhi
  refine ⟨r, ?_, ?_⟩
  · apply sub_nonneg.mpr
    rw [← mul_div_assoc, le_div_iff₀ hpr]
    simpa only [mul_comm] using hloR
  · have hlinear : ((i.val : ℝ)+j.val)*(S.N : ℝ) < (p : ℝ)*r+S.N := by nlinarith only [hhiR]
    have hu := (div_lt_div_iff_of_pos_right hpr).2 hlinear
    have hratio : (p : ℝ)*r/p=(r : ℝ) := by field_simp
    rw [add_div, hratio, mul_div_assoc] at hu
    linarith

/-- A row is taken above the phase of the last partial period. A column
is taken if its window meets that last phase or crosses an integer. -/
theorem rowCtPhase_cover {h f a b : ℝ} (r : ℕ)
    (hedge : 0≤a+b-r ∧ a+b-r<h) :
    f<Int.fract a ∨ 1-f≤Int.fract b ∨ Int.fract b≤h := by
  classical
  by_cases hc : 1-f≤Int.fract b ∨ Int.fract b≤h
  · exact Or.inr hc
  · left
    have hbL : h<Int.fract b := lt_of_not_ge fun h => hc (Or.inr h)
    have hbU : Int.fract b<1-f := lt_of_not_ge fun h => hc (Or.inl h)
    let c := 1+(a+b-r)-Int.fract b
    have hc₀ : 0≤c := by dsimp [c]; linarith [hedge.1, Int.fract_lt_one b]
    have hc₁ : c<1 := by dsimp [c]; linarith [hedge.2]
    have hfract : Int.fract a=c := by
      apply Int.fract_eq_iff.mpr
      refine ⟨hc₀, hc₁, (r : ℤ)-⌊b⌋-1, ?_⟩
      push_cast
      dsimp [c]
      linarith [Int.floor_add_fract b]
    rw [hfract]
    dsimp [c]
    linarith [hedge.1]

end

end CatalanCore.Uniform.Content.Generic.UR
