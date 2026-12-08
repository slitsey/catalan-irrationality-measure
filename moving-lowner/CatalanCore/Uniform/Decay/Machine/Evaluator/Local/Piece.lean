module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.Newton
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.CurveIntegral
open MeasureTheory Set
variable {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
theorem local_piece_correct {a b r ρ ε εR εE κ W WG : ℝ} {xd wd : Fin n → ℝ} {Φ G : ℝ → ℂ} {q : ℂ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hbox : ∀ x, InBox lo hi x → ∀ k, |x k - xd k| ≤ wd k) (hΦ : ContinuousOn Φ (uIcc a b)) (hG : IntervalIntegrable G volume a b)
    (hρ : 0 ≤ ρ) (hρr : ρ < r) (hW : ∀ t ∈ uIcc a b, ‖Φ t‖ ≤ W) (hWG : ∀ t ∈ uIcc a b, ‖G t‖ ≤ WG)
    (hslope : ∀ t ∈ uIcc a b, ‖1 - q * polyVal (derivY A.P) xd t (Φ t)‖ ≤ 1 / 16)
    (hslope' : ‖q‖ * (absVal (derivY A.P) (|xd| + wd) 1 (W + r) - absVal (derivY A.P) |xd| 1 W) ≤ 1 / 16)
    (hres : ∀ t ∈ uIcc a b, ‖polyVal A.P xd t (Φ t)‖ ≤ εR)
    (hres' : 8 / 7 * ‖q‖ * (εR + (absVal A.P (|xd| + wd) 1 W - absVal A.P |xd| 1 W)) ≤ ρ)
    (hE : ∀ t ∈ uIcc a b, ‖polyVal A.num xd t (Φ t) - G t * polyVal A.den xd t (Φ t)‖ ≤ εE)
    (hκ : ∀ t ∈ uIcc a b, κ ≤ ‖polyVal A.den xd t (Φ t)‖) (hκ' : absVal A.den (|xd| + wd) 1 (W + ρ) - absVal A.den |xd| 1 W < κ)
    (hε : εE + (absVal A.num (|xd| + wd) 1 (W + ρ) - absVal A.num |xd| 1 W) +
        WG * (absVal A.den (|xd| + wd) 1 (W + ρ) - absVal A.den |xd| 1 W) ≤
      ε * (κ - (absVal A.den (|xd| + wd) 1 (W + ρ) - absVal A.den |xd| 1 W))) :
    A.PieceOK lo hi a b Φ G r ρ ε := by
  have htime : ∀ t ∈ uIcc a b, |t| ≤ 1 := by
    intro t ht
    have hh := uIcc_subset_Icc ha hb ht
    rw [abs_of_nonneg hh.1]; exact hh.2
  refine ⟨hΦ, hG, hρr, ?_, ?_⟩
  · intro x hx t ht z hz hzr
    have hmove := LocalProof.movement_fixed A.P (hbox x hx) (htime t ht) (hW t ht) (z := Φ t) (r := 0) (by simp)
    have hresx : ‖polyVal A.P x t (Φ t)‖ ≤ εR + (absVal A.P (|xd| + wd) 1 W - absVal A.P |xd| 1 W) := by
      have hh := norm_add_le (polyVal A.P x t (Φ t) - polyVal A.P xd t (Φ t)) (polyVal A.P xd t (Φ t))
      simp only [sub_add_cancel] at hh
      simpa only [add_zero, add_comm] using hh.trans (add_le_add hmove (hres t ht))
    have hs : ∀ w, ‖w - Φ t‖ ≤ r → ‖1 - q * polyVal (derivY A.P) x t w‖ ≤ 1 / 8 :=
      fun w hw => LocalProof.slope_bound A.P (hbox x hx) (htime t ht) (hW t ht) hw (hslope t ht) hslope'
    exact (LocalProof.root_bound (hρ.trans hρr.le) (LocalProof.derivative A.P x t) hs hzr hz).trans
      ((mul_le_mul_of_nonneg_left hresx (by positivity)).trans hres')
  · intro x hx t ht z hz hzρ hdenne
    let dn := absVal A.num (|xd| + wd) 1 (W + ρ) - absVal A.num |xd| 1 W
    let dd := absVal A.den (|xd| + wd) 1 (W + ρ) - absVal A.den |xd| 1 W
    have hn : ‖polyVal A.num x t z - polyVal A.num xd t (Φ t)‖ ≤ dn :=
      LocalProof.movement_fixed A.num (hbox x hx) (htime t ht) (hW t ht) hzρ
    have hd : ‖polyVal A.den x t z - polyVal A.den xd t (Φ t)‖ ≤ dd :=
      LocalProof.movement_fixed A.den (hbox x hx) (htime t ht) (hW t ht) hzρ
    have hdd : 0 ≤ dd := (norm_nonneg _).trans hd
    have hden : κ - dd ≤ ‖polyVal A.den x t z‖ := by
      have hh := norm_sub_norm_le (polyVal A.den xd t (Φ t)) (polyVal A.den x t z)
      rw [norm_sub_rev] at hh
      linarith [hκ t ht]
    have hpos : 0 < κ - dd := sub_pos.mpr hκ'
    have hnum : ‖polyVal A.num x t z - G t * polyVal A.den x t z‖ ≤ εE + dn + WG * dd := by
      calc
        _ = ‖(polyVal A.num xd t (Φ t) - G t * polyVal A.den xd t (Φ t)) +
            (polyVal A.num x t z - polyVal A.num xd t (Φ t)) - G t * (polyVal A.den x t z - polyVal A.den xd t (Φ t))‖ := by congr 1; ring
        _ ≤ ‖polyVal A.num xd t (Φ t) - G t * polyVal A.den xd t (Φ t)‖ +
            ‖polyVal A.num x t z - polyVal A.num xd t (Φ t)‖ + ‖G t‖ * ‖polyVal A.den x t z - polyVal A.den xd t (Φ t)‖ := by
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_mul]))
        _ ≤ _ := add_le_add (add_le_add (hE t ht) hn) (mul_le_mul (hWG t ht) hd (norm_nonneg _) ((norm_nonneg _).trans (hWG t ht)))
    have heps : 0 ≤ ε := by
      by_contra hh
      have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hh) hpos
      have := (norm_nonneg _).trans (hnum.trans hε)
      linarith
    have hfinal : ‖polyVal A.num x t z - G t * polyVal A.den x t z‖ ≤ ε * ‖polyVal A.den x t z‖ :=
      (hnum.trans hε).trans (mul_le_mul_of_nonneg_left hden heps)
    rw [show polyVal A.num x t z / polyVal A.den x t z - G t =
      (polyVal A.num x t z - G t * polyVal A.den x t z) / polyVal A.den x t z by field_simp,
      norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hdenne)).mpr hfinal

end CatalanCore.Uniform.Decay.Machine.CurveIntegral

