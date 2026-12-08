module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.StepCheck
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Deflate
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Bounds

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Guess

open Set

private theorem toC_one : toC (1, 0) = 1 := by apply Complex.ext <;> simp [toC]

private theorem midpoint_movement {n : ℕ} (f : List (Term n)) (lo hi : Fin n → ℚ)
    (c : Gaussian) {R : ℚ} {x : Fin n → ℝ} {w : ℂ} (hx : InBox lo hi x)
    (hw : ‖w - toC c‖ ≤ (R : ℝ)) :
    ‖polyVal f x (1 / 2) w - polyVal f (fun k => (midpoint lo hi k : ℝ)) (1 / 2) (toC c)‖ ≤
      (movement f (midpoint lo hi) (halfwidth lo hi) (abs1 c) R : ℝ) := by
  have h := norm_polyVal_sub_le f
    (x := fun k => (midpoint lo hi k : ℝ)) (x' := x) (X := |fun k => (midpoint lo hi k : ℝ)|)
    (dX := fun k => (halfwidth lo hi k : ℝ)) (t := 1 / 2) (t' := 1 / 2)
    (T := 1) (dT := 0) (w := toC c) (w' := w) (W := abs1 c) (dW := R)
    (fun k => le_rfl) (midpoint_box lo hi x hx) (by norm_num) (by norm_num)
    (norm_toC_le c) hw
  simpa only [movement_cast, add_zero] using h

def startTests {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (c q : Gaussian) : Prop :=
  let xd := midpoint lo hi
  let wd := halfwidth lo hi
  let W := abs1 c
  let r := 2 * p.ρ
  let R := abs1 (gsub c A.y₀) + p.ρ
  let δS := movement (derivY A.P) xd wd W r
  let δP := movement A.P xd wd W 0
  let E := abs1 (value A.P xd (1 / 2) c) + δP
  let Q := deflate A.P c
  let γ := |(value Q xd (1 / 2) A.y₀).1| - movement Q xd wd (abs1 A.y₀) R
  (∀ k, lo k ≤ hi k) ∧ 0 ≤ p.ρ ∧ p.ρ < r ∧ 0 ≤ δS ∧ 0 ≤ E ∧
  abs1 (gsub (1, 0) (gmul q (value (derivY A.P) xd (1 / 2) c))) ≤ 1 / 16 ∧
  abs1 q * δS ≤ 1 / 16 ∧ 8 / 7 * abs1 q * E ≤ p.ρ ∧ 0 < γ ∧ E ≤ r * γ

instance {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) (c q : Gaussian) :
    Decidable (startTests A lo hi p c q) := by unfold startTests; infer_instance

def checkStart {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params)
    (c q : Gaussian) : Option Gaussian :=
  if startTests A lo hi p c q then some c else none

theorem checkStart_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {c q z : Gaussian} (hz : checkStart A lo hi p c q = some z) :
    A.StartOK lo hi (toC z) p.ρ := by
  unfold checkStart at hz
  split at hz
  next ht =>
    cases Option.some.inj hz
    obtain ⟨hbox, hρ, hρr, hδS, hE0, hS, hS', hres, hγ, hfar⟩ := ht
    let xd := midpoint lo hi
    let wd := halfwidth lo hi
    let r : ℚ := 2 * p.ρ
    let R : ℚ := abs1 (gsub c A.y₀) + p.ρ
    let δS := movement (derivY A.P) xd wd (abs1 c) r
    let δP := movement A.P xd wd (abs1 c) 0
    let E := abs1 (value A.P xd (1 / 2) c) + δP
    let Q := deflate A.P c
    let γ := |(value Q xd (1 / 2) A.y₀).1| - movement Q xd wd (abs1 A.y₀) R
    have hc := norm_toC_le c
    have hq := norm_toC_le q
    have he (x : Fin n → ℝ) (hx : InBox lo hi x) :
        ‖polyVal A.P x (1 / 2) (toC c)‖ ≤ (E : ℝ) := by
      have hd := midpoint_movement A.P lo hi c hx (R := 0) (w := toC c) (by simp)
      have h0 := norm_toC_le (value A.P xd (1 / 2) c)
      rw [value_cast] at h0
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h0
      have hn := norm_add_le (polyVal A.P x (1 / 2) (toC c) -
        polyVal A.P (fun k => (xd k : ℝ)) (1 / 2) (toC c))
        (polyVal A.P (fun k => (xd k : ℝ)) (1 / 2) (toC c))
      simp only [sub_add_cancel] at hn
      dsimp [E]
      push_cast
      linarith
    apply CurveIntegral.startOK (xd := fun k => (xd k : ℝ)) (wd := fun k => (wd k : ℝ))
      (q := toC q) (r := r) (R := R)
    · exact midpoint_box lo hi
    · exact_mod_cast hρ
    · exact_mod_cast hρr
    · have hn := norm_toC_le (gsub (1, 0) (gmul q (value (derivY A.P) xd (1 / 2) c)))
      rw [toC_gsub, toC_one, toC_gmul, value_cast] at hn
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hn
      have hs' := (Rat.cast_le (K := ℝ)).mpr hS
      push_cast at hs'
      exact hn.trans (by simpa [xd] using hs')
    · have hinc := Search.StartAux.absVal_increment_mono (derivY A.P)
        (X := |fun k => (xd k : ℝ)|) (Y := |fun k => (xd k : ℝ)| + fun k => (wd k : ℝ))
        (T := 1) (W := ‖toC c‖) (V := abs1 c) (r := r)
        (fun k => abs_nonneg _) (fun k => by
          have hk := hbox k
          dsimp [wd, halfwidth]
          push_cast
          linarith [show (lo k : ℝ) ≤ hi k by exact_mod_cast hk])
        (by norm_num) (norm_nonneg _) hc (by dsimp [r]; positivity)
      have hδ : 0 ≤ (δS : ℝ) := by exact_mod_cast hδS
      rw [← movement_cast] at hinc
      have hnum : (abs1 q : ℝ) * (δS : ℝ) ≤ 1 / 16 := by
        have hs' := (Rat.cast_le (K := ℝ)).mpr hS'
        push_cast at hs'
        simpa [δS, xd, wd, r] using hs'
      exact (mul_le_mul_of_nonneg_left hinc (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hq hδ).trans hnum)
    · have he' : ‖polyVal A.P (fun k => (xd k : ℝ)) (1 / 2) (toC c)‖ +
          (absVal A.P (|fun k => (xd k : ℝ)| + fun k => (wd k : ℝ)) 1 ‖toC c‖ -
            absVal A.P |fun k => (xd k : ℝ)| 1 ‖toC c‖) ≤ (E : ℝ) := by
        have hm := Search.StartAux.absVal_increment_mono A.P
          (X := |fun k => (xd k : ℝ)|) (Y := |fun k => (xd k : ℝ)| + fun k => (wd k : ℝ))
          (T := 1) (W := ‖toC c‖) (V := abs1 c) (r := 0)
          (fun k => abs_nonneg _) (fun k => by
            have hk := hbox k
            dsimp [wd, halfwidth]
            push_cast
            linarith [show (lo k : ℝ) ≤ hi k by exact_mod_cast hk])
          (by norm_num) (norm_nonneg _) hc le_rfl
        simp only [add_zero, ← movement_cast] at hm
        have hn := norm_toC_le (value A.P xd (1 / 2) c)
        rw [value_cast] at hn
        norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hn
        dsimp [E, δP]
        push_cast
        simpa only [movement_cast, Rat.cast_zero, add_zero] using add_le_add hn hm
      have hnon : 0 ≤ (E : ℝ) := by exact_mod_cast hE0
      calc
        _ ≤ 8 / 7 * ‖toC q‖ * (E : ℝ) := mul_le_mul_of_nonneg_left he' (by positivity)
        _ ≤ 8 / 7 * (abs1 q : ℝ) * (E : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) hnon
        _ ≤ _ := by
          have hr' := (Rat.cast_le (K := ℝ)).mpr hres
          push_cast at hr'
          simpa [E, δP, xd, wd] using hr'
    · have hn := norm_toC_le (gsub c A.y₀)
      rw [toC_gsub] at hn
      simpa [R, toC] using add_le_add_right hn (p.ρ : ℝ)
    · intro x hx w hw hwR
      have hmove := midpoint_movement Q lo hi A.y₀ hx hwR
      let v := polyVal Q x (1 / 2) w
      let v₀ := polyVal Q (fun k => (xd k : ℝ)) (1 / 2) (toC A.y₀)
      have hbase : (|(value Q xd (1 / 2) A.y₀).1| : ℝ) ≤ ‖v₀‖ := by
        have hh := Complex.abs_re_le_norm (toC (value Q xd (1 / 2) A.y₀))
        change |((value Q xd (1 / 2) A.y₀).1 : ℝ)| ≤ ‖toC (value Q xd (1 / 2) A.y₀)‖ at hh
        rw [value_cast] at hh
        simpa [v₀] using hh
      have hn : ‖v₀‖ ≤ ‖v - v₀‖ + ‖v‖ := by
        simpa [norm_sub_rev] using norm_add_le (v₀ - v) v
      have hv : (γ : ℝ) ≤ ‖v‖ := by
        dsimp [γ]
        push_cast
        linarith
      have hid := deflate_identity A.P c x (1 / 2) w
      have hid' : (w - toC c) * v = -polyVal A.P x (1 / 2) (toC c) := by
        dsimp [v, Q]
        rw [hw] at hid
        linear_combination -hid
      have hnorm : ‖w - toC c‖ * ‖v‖ = ‖polyVal A.P x (1 / 2) (toC c)‖ := by
        rw [← norm_mul, hid', norm_neg]
      have hmul : ‖w - toC c‖ * (γ : ℝ) ≤ (r : ℝ) * γ := by
        calc
          _ ≤ ‖w - toC c‖ * ‖v‖ := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
          _ = _ := hnorm
          _ ≤ (E : ℝ) := he x hx
          _ ≤ _ := by exact_mod_cast hfar
      exact (mul_le_mul_iff_left₀ (show (0 : ℝ) < γ by exact_mod_cast hγ)).mp hmul
  next ht => simp at hz

end CatalanCore.Uniform.Decay.Machine.Guess
