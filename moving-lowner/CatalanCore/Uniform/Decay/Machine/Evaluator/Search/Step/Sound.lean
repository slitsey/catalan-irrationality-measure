module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Step.Bounds

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Search.StepAux

open StartAux Set MeasureTheory

private theorem rat_le {u v : ℚ} (h : u ≤ v) : (u : ℝ) ≤ (v : ℝ) := Rat.cast_le.mpr h
private theorem rat_lt {u v : ℚ} (h : u < v) : (u : ℝ) < (v : ℝ) := Rat.cast_lt.mpr h

private theorem cast_dev {n : ℕ} (P : List (Term n)) (lo hi : Fin n → ℚ) (T dT W dW : ℚ) :
    (dev P lo hi T dT W dW : ℝ) =
      absVal P (fun k => |(midpoint lo hi k : ℝ)| + (halfwidth lo hi k : ℝ))
        ((T : ℝ) + dT) ((W : ℝ) + dW) -
      absVal P (fun k => |(midpoint lo hi k : ℝ)|) T W := by
  simp only [dev, Rat.cast_sub, majorant_cast, Rat.cast_add, Rat.cast_abs]

/-- Soundness of the constant step from its six pointwise bounds and its rational tests. -/
theorem constant_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {p : Params} {a b : ℚ} {w : Gaussian} {d : Data}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hW : d.W = abs1 d.c) (hWG : d.WG = abs1 d.g)
    (hS : ∀ t ∈ uIcc (a : ℝ) b,
      ‖1 - toC d.q * polyVal (derivY A.P) (fun k => (midpoint lo hi k : ℝ)) t (toC d.c)‖ ≤ (d.slope : ℝ))
    (hR : ∀ t ∈ uIcc (a : ℝ) b,
      ‖polyVal A.P (fun k => (midpoint lo hi k : ℝ)) t (toC d.c)‖ ≤ (d.εR : ℝ))
    (hE : ∀ t ∈ uIcc (a : ℝ) b,
      ‖polyVal A.num (fun k => (midpoint lo hi k : ℝ)) t (toC d.c) -
        toC d.g * polyVal A.den (fun k => (midpoint lo hi k : ℝ)) t (toC d.c)‖ ≤ (d.εE : ℝ))
    (hD : ∀ t ∈ uIcc (a : ℝ) b,
      (d.κ : ℝ) ≤ ‖polyVal A.den (fun k => (midpoint lo hi k : ℝ)) t (toC d.c)‖)
    (hc : Accept A lo hi p w d) :
    (⟨d.c, scale (b - a) d.g⟩ : Step).Sound A lo hi p a b w := by
  rcases hc with ⟨hbox, hρ, hρr, hs, hs', hr, hκ, he, hlink⟩
  have hq : ‖toC d.q‖ ≤ (abs1 d.q : ℝ) := norm_toC_le_abs1 _
  have hwidth : ∀ k, 0 ≤ (halfwidth lo hi k : ℝ) := by
    intro k
    have hk : (lo k : ℝ) ≤ (hi k : ℝ) := rat_le (hbox k)
    simp only [halfwidth, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
    linarith
  have hdev (P : List (Term n)) (r : ℚ) (hr : 0 ≤ r) :
      0 ≤ (dev P lo hi 1 0 d.W r : ℝ) := by
    have hx : InBox lo hi (fun k => (midpoint lo hi k : ℝ)) := by
      intro k
      have hk : (lo k : ℝ) ≤ (hi k : ℝ) := rat_le (hbox k)
      simp only [StartAux.midpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      constructor <;> linarith
    have hz : ‖toC d.c - toC d.c‖ ≤ (r : ℝ) := by simpa using (Rat.cast_nonneg.mpr hr : (0 : ℝ) ≤ (r : ℝ))
    have hd := box_displacement P hx (t := 0) (by norm_num) hz
    rw [← hW] at hd
    exact (norm_nonneg _).trans hd
  have hresnonneg : 0 ≤ (d.εR : ℝ) := (norm_nonneg _).trans (hR a (left_mem_uIcc))
  have hp : A.PieceOK lo hi a b (fun _ => toC d.c) (fun _ => toC d.g)
      (5 * (p.ρ : ℝ)) p.ρ p.ε := by
    apply CurveIntegral.pieceOK (xd := fun k => (midpoint lo hi k : ℝ))
      (wd := fun k => (halfwidth lo hi k : ℝ)) (q := toC d.q)
      (W := (d.W : ℝ)) (WG := (d.WG : ℝ))
      (εR := (d.εR : ℝ)) (εE := (d.εE : ℝ)) (κ := (d.κ : ℝ))
    · exact ⟨(Rat.cast_pos.mpr ha.1).le, (show (a : ℝ) < 1 by simpa only [Rat.cast_one] using rat_lt ha.2).le⟩
    · exact ⟨(Rat.cast_pos.mpr hb.1).le, (show (b : ℝ) < 1 by simpa only [Rat.cast_one] using rat_lt hb.2).le⟩
    · exact fun _ hx => box_distance hx
    · exact continuousOn_const
    · exact intervalIntegrable_const
    · exact Rat.cast_nonneg.mpr hρ
    · have hh : (p.ρ : ℝ) < ((5 * p.ρ : ℚ) : ℝ) := rat_lt hρr
      simpa only [Rat.cast_mul, Rat.cast_ofNat] using hh
    · intro t ht; simpa [hW] using norm_toC_le_abs1 d.c
    · intro t ht; simpa [hWG] using norm_toC_le_abs1 d.g
    · intro t ht
      have hh : (d.slope : ℝ) ≤ ((1 / 16 : ℚ) : ℝ) := rat_le hs
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hh
      exact (hS t ht).trans hh
    · have hcast : (abs1 d.q : ℝ) * (dev (derivY A.P) lo hi 1 0 d.W (5 * p.ρ) : ℝ) ≤ 1 / 16 := by
        have hh : ((abs1 d.q * dev (derivY A.P) lo hi 1 0 d.W (5 * p.ρ) : ℚ) : ℝ) ≤ ((1 / 16 : ℚ) : ℝ) := rat_le hs'
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hh
      have hh := mul_le_mul_of_nonneg_right hq (hdev (derivY A.P) (5 * p.ρ) (by positivity))
      simp only [Pi.abs_def, Pi.add_def, cast_dev, Rat.cast_one, Rat.cast_zero, Rat.cast_mul, Rat.cast_ofNat, add_zero] at hh hcast
      exact hh.trans hcast
    · exact hR
    · have hcast : (8 / 7 : ℝ) * (abs1 d.q : ℝ) * ((d.εR : ℝ) + (dev A.P lo hi 1 0 d.W 0 : ℝ)) ≤ (p.ρ : ℝ) := by
        have hh : (((8 / 7 : ℚ) * abs1 d.q * (d.εR + dev A.P lo hi 1 0 d.W 0) : ℚ) : ℝ) ≤ (p.ρ : ℝ) := rat_le hr
        simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using hh
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 8 / 7))
        (add_nonneg hresnonneg (hdev A.P 0 le_rfl))
      simp only [Pi.abs_def, Pi.add_def, cast_dev, Rat.cast_one, Rat.cast_zero, add_zero] at hh hcast
      exact hh.trans hcast
    · exact hE
    · exact hD
    · have hh := rat_lt hκ
      simpa only [Pi.abs_def, Pi.add_def, cast_dev, Rat.cast_one, Rat.cast_zero, add_zero] using hh
    · have hh := rat_le he
      simpa only [Pi.abs_def, Pi.add_def, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, cast_dev, Rat.cast_one, Rat.cast_zero, add_zero] using hh
  refine ⟨(fun _ => toC d.c), (fun _ => toC d.g), 5 * (p.ρ : ℝ), p.ε, hp, rfl, ?_, ?_⟩
  · have hh := rat_le hlink
    have hh' : ‖toC w - toC d.c‖ ≤ (abs1 (sub w d.c) : ℝ) := by
      simpa only [toC_sub] using norm_toC_le_abs1 (sub w d.c)
    push_cast at hh
    linarith
  · have hI : (∫ _ in (a : ℝ)..(b : ℝ), toC d.g) = toC (scale (b - a) d.g) := by
      rw [intervalIntegral.integral_const, toC_scale]
      simp only [Rat.cast_sub, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_ratCast]
    rw [hI, sub_self, norm_zero, zero_add]

end CatalanCore.Uniform.Decay.Machine.Search.StepAux



